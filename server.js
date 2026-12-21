'use strict';
/* Ponto Eletrônico SS Capital Prime — Node puro, zero dependências.
   Registro de ponto imutável: batidas nunca são editadas nem apagadas.
   Correção = novo registro com justificativa + trilha de auditoria. */
const http = require('http');
const https = require('https');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const PORT = Number(process.env.PORT || 3210);
const DATA_DIR = process.env.PONTO_DATA_DIR || path.join(__dirname, 'data');
const PONTO_DATA_DIR_EXPLICIT = !!process.env.PONTO_DATA_DIR;
const DB_FILE = path.join(DATA_DIR, 'db.json');
const PHOTOS_DIR = path.join(DATA_DIR, 'photos');
const MAX_PHOTO_BYTES = 1024 * 1024; // foto reduzida no celular (máx. ~640px)
const PUBLIC_DIR = path.join(__dirname, 'public');
const SETUP_TOKEN = process.env.PONTO_SETUP_TOKEN || '';
const TZ = 'America/Belem';
const PUNCH_TYPES = ['entrada', 'saida_almoco', 'volta_almoco', 'saida'];
const PUNCH_LABELS = { entrada: 'Entrada', saida_almoco: 'Saída para o almoço', volta_almoco: 'Volta do almoço', saida: 'Saída' };
const TOLERANCE_MIN = 5; // tolerância de atraso na entrada (minutos)
const WEEKDAY_LABELS = ['domingo', 'segunda-feira', 'terça-feira', 'quarta-feira', 'quinta-feira', 'sexta-feira', 'sábado'];
const DEFAULT_REST_DAYS = [0, 6]; // escala 5x2: sábado e domingo de folga
// Horário padrão da SS (decisão do gestor em 2026-12-20): segunda a sexta,
// 08:00–18:00 com almoço FLEXÍVEL de 2h (plantão de vendas, sem turma fixa):
// num dia o vendedor almoça 11:00–13:00, em outro 13:00–15:00, conforme o
// movimento, sempre respeitando as 2h de intervalo = 8h/dia, 40h/semana,
// sábado e domingo de folga. O início do almoço variar NÃO é atraso nem
// inconsistência; intervalo menor que 2h aparece no relatório para
// conferência, sem bloquear a batida.
const DEFAULT_SCHEDULE = { start: '08:00', end: '18:00', lunchMinutes: 120 };
// Jornada máxima semanal da escala 5x2 informada para esta atualização:
// 42h até 15/12/2027; 40h a partir de 16/12/2027.
function weeklyLimitMinutes(dateStr) { return dateStr <= '2027-12-15' ? 42 * 60 : 40 * 60; }
function normalizeRestDays(value) {
  if (!Array.isArray(value)) return null;
  const days = [...new Set(value.map(Number))];
  if (days.length !== 2 || days.some(d => !Number.isInteger(d) || d < 0 || d > 6)) return null;
  return days.sort((a, b) => a - b);
}
function restDaysOf(user) {
  const saved = normalizeRestDays(user.restDays);
  if (saved) return saved;
  if (Array.isArray(user.workdays)) {
    const rest = [0,1,2,3,4,5,6].filter(d => !user.workdays.includes(d));
    const normalized = normalizeRestDays(rest);
    if (normalized) return normalized;
  }
  return [...DEFAULT_REST_DAYS];
}
function workdaysOf(user) { const rest = restDaysOf(user); return [0,1,2,3,4,5,6].filter(d => !rest.includes(d)); }

/* ---- geolocalização: batida nunca é bloqueada por localização (Portaria 671);
   fora do raio/sem GPS/sem configuração vira inconsistência para o gestor tratar ---- */
const INCONSISTENCY_LABELS = {
  FORA_DA_EMPRESA: 'Fora da empresa',
  SEM_LOCALIZACAO: 'Sem localização (GPS negado ou inválido)',
  LOCALIZACAO_NAO_CONFIGURADA: 'Localização da empresa não configurada',
};
const DEFAULT_RADIUS_METERS = 150;
function validLatitude(v) { return typeof v === 'number' && Number.isFinite(v) && v >= -90 && v <= 90; }
function validLongitude(v) { return typeof v === 'number' && Number.isFinite(v) && v >= -180 && v <= 180; }
function normalizeCompanyLocation(body) {
  const latitude = Number(body && body.latitude), longitude = Number(body && body.longitude);
  if (!validLatitude(latitude) || !validLongitude(longitude))
    return { error: 'Informe latitude e longitude válidas da empresa (ou use a localização atual do aparelho).' };
  const radiusMeters = body.radiusMeters === undefined || body.radiusMeters === '' || body.radiusMeters === null
    ? DEFAULT_RADIUS_METERS : Number(body.radiusMeters);
  if (!Number.isFinite(radiusMeters) || radiusMeters < 20 || radiusMeters > 5000)
    return { error: 'O raio permitido precisa ficar entre 20 e 5000 metros (padrão: 150 m).' };
  return { latitude, longitude, radiusMeters: Math.round(radiusMeters) };
}
function companyLocation() {
  const loc = db.settings && db.settings.companyLocation;
  if (!loc || !validLatitude(Number(loc.latitude)) || !validLongitude(Number(loc.longitude))) return null;
  const radiusMeters = Number(loc.radiusMeters);
  return { latitude: Number(loc.latitude), longitude: Number(loc.longitude),
    radiusMeters: Number.isFinite(radiusMeters) && radiusMeters >= 20 ? Math.round(radiusMeters) : DEFAULT_RADIUS_METERS,
    updatedAt: loc.updatedAt || null, updatedBy: loc.updatedBy || null };
}
function distanceMeters(a, b) { // haversine
  const rad = deg => deg * Math.PI / 180;
  const dLat = rad(b.latitude - a.latitude), dLng = rad(b.longitude - a.longitude);
  const h = Math.sin(dLat / 2) ** 2 + Math.cos(rad(a.latitude)) * Math.cos(rad(b.latitude)) * Math.sin(dLng / 2) ** 2;
  return 6371000 * 2 * Math.atan2(Math.sqrt(h), Math.sqrt(1 - h));
}
function parsePunchLocation(value) {
  if (!value || typeof value !== 'object') return null;
  const latitude = Number(value.latitude), longitude = Number(value.longitude);
  if (!validLatitude(latitude) || !validLongitude(longitude)) return null;
  const accuracy = value.accuracy === undefined || value.accuracy === null ? null : Number(value.accuracy);
  return { latitude, longitude, accuracy: Number.isFinite(accuracy) && accuracy >= 0 ? Math.round(accuracy) : null };
}
/* Avalia a localização sem nunca bloquear o registro: devolve a localização
   guardada na batida, com inconsistency = código ou null. */
function assessPunchLocation(company, rawLocation) {
  const location = parsePunchLocation(rawLocation);
  if (!company)
    return { latitude: location ? location.latitude : null, longitude: location ? location.longitude : null,
      accuracy: location ? location.accuracy : null, distanceMeters: null, radiusMeters: null,
      inconsistency: 'LOCALIZACAO_NAO_CONFIGURADA' };
  if (!location)
    return { latitude: null, longitude: null, accuracy: null, distanceMeters: null,
      radiusMeters: company.radiusMeters, inconsistency: 'SEM_LOCALIZACAO' };
  const distance = Math.round(distanceMeters(company, location));
  return { ...location, distanceMeters: distance, radiusMeters: company.radiusMeters,
    inconsistency: distance > company.radiusMeters ? 'FORA_DA_EMPRESA' : null };
}

/* Logo embutida em base64: o push pelo conector não sobe binário.
   Para trocar a logo, regenere este bloco a partir de public/logo.png. */
const LOGO_PNG_BASE64 =
  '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';
const LOGO_PNG = Buffer.from(LOGO_PNG_BASE64, 'base64');

/* ---- PWA: instalar na tela inicial ----
   Manifest, ícones e service worker embutidos no server.js (o push pelo
   conector só sobe texto UTF-8, igual à logo). Ícones: símbolo SS da logo
   sobre o azul-marinho, com faixa branca "PONTO" + relógio embaixo
   (diferenciado do CRM, que usa faixa dourada "CRM" + gráfico, porque
   os dois ficaram iguais na tela inicial — Flavio, 2026-12-19). Para trocar
   os ícones, regenere os blocos base64 abaixo e suba a PWA_VERSION: a versão
   nova descarta o cache antigo no aparelho, sem prender versão velha. */
const PWA_VERSION = 'v2';
const PWA_THEME_COLOR = '#060f1e';
const PWA_ICONS = {
  '/icons/icon-192.png': Buffer.from(
    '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' +
    '5ErkJggg==', 'base64'),
  '/icons/icon-512.png': Buffer.from(
    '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', 'base64'),
  '/icons/icon-maskable-512.png': Buffer.from(
    'iVBORw0KGgoAAAANSUhEUgAAAgAAAAIACAIAAAB7GkOtAAEAAElEQVR42uz9d7yn11neC1/3vdZ6yq/sOn1GZVQtS7IkF8m9YzDGMSZxKKEkIZ' +
    'ACISeEvOFATjjhTQ7Jm5PwnoQSCAk9hASwwTZgG/ciy7LV64w0mtH02X3/ytPWuu/zx/P89owophkj2ev7kT4j7dn12Xuva637vtd1UW/X8xCJ' +
    'RCKRLz84PoJIJBKJAhCJRCKRKACRSCQSiQIQiUQikSgAkUgkEokCEIlEIpEoAJFIJBKJAhCJRCKRKACRSCQSiQIQiUQikSgAkUgkEokCEIlEIp' +
    'EoAJFIJBKJAhCJRCKRKACRSCQSiQIQiUQikSgAkUgkEokCEIlEIpEoAJFIJBKJAhCJRCKRKACRSCQSiQIQiUQikSgAkUgkEokCEIlEIlEAIpFI' +
    'JBIFIBKJRCJRACKRSCQSBSASiUQiUQAikUgkEgUgEolEIlEAIpFIJBIFIBKJRCJRACKRSCQSBSASiUQiUQAikUgkEgUgEolEIlEAIpFIJBIFIB' +
    'KJRCJRACKRSCQSBSASiUQiUQAikUgkEgUgEolEIlEAIpFIJBIFIBKJRCJRACKRSCQSBSASiUQiUQAikUgkCkAkEolEogBEIpFIJApAJBKJRKIA' +
    'RCKRSCQKQCQSiUSiAEQikUgkCkAkEolEogBEIpFIJApAJBKJRKIARCKRSCQKQCQSiUSiAEQikUgkCkAkEolEogBEIpFIJApAJBKJRKIARCKRSC' +
    'QKQCQSiUSiAEQikUgkCkAkEolEogBEIpFIJApAJBKJRKIARCKRSCQKQCQSiUSiAEQikUgUgEgkEolEAYhEIpFIFIBIJBKJRAGIRCKRSBSASCQS' +
    'iUQBiEQikUgUgEgkEolEAYhEIpFIFIBIJBKJRAGIRCKRSBSASCQSiUQBiEQikUgUgEgkEolEAYhEIpFIFIBIJBKJRAGIRCKRSBSASCQSiUQBiE' +
    'QikUgUgEgkEolEAYhEIpFIFIBIJBKJRAGIRCKRSBSASCQSiQIQiUQikSgAkUgkEokCEIlEIpEoAJFIJBKJAhCJRCKRKACRSCQSiQIQiUQikSgA' +
    'kUgkEokCEIlEIpEoAJFIJBKJAhCJRCKRKACRSCQSiQIQiUQikSgAkUgkEokCEIlEIpEoAJFIJBKJAhCJRCKRKACRSCQSiQIQiUQikSgAkUgkEo' +
    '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' +
    '8DxvFWGd5t0vMAAAAASUVORK5CYII=', 'base64'),
  '/apple-touch-icon.png': Buffer.from(
    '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' +
    'T3zqomuuupZZVjbrMMbCMPI8H+J4bCd6TViWZZqGUlSvu9J1Tzr1xF/89DtdHa01N9yVOBvnrFqtX/mHa5M4QbaDo6A45/l8dtLE8XNmz+hqb0' +
    '5n5OXfvE3IRbF69PGlSx58bPnKNQODw0EQappoKhamT5u88IB9Dj1kYXMx64Wxkmr7OSUiXePPr1x766136aZBihAxiuOuro73vueUKHnhhI70' +
    'yptvv3fF86t0ywCAyA8WHbpw4f7zpaI//eWWLVt6dONVnJCIDCM/mL/PXkcfcXAYyVQYSClTWqxet+n+JY8uffrZzd291VodALIZZ8K4rn3mzz' +
    't80YGzZ06RBJ4X8N2qzcXOmWFbxqrV608/69xnn34219qCDN26m3h+sa11n733mD51smWZQRitW79x+co1I30D3DIzmQxk7JtvvP3wVev+cOUl' +
    '+87fo+7+jUETEee8Uqme/4WvkesBFzs4PhEBGGO63tnRdsxRh17w6Y/vMXvaS5hHRIjoWPq1N9xx8Q9+9vjSZxLPB8aA87ETN5QCKUGIadMmf/' +
    'Sc95337x80TcMPQr6VH0opTehPLn32os99DowiJDI9UwUYmzZl0sEHzne9KL1jeuUVv7vmuquvBKMJECAY+a+vffPQg/ajRP3vT375xAP3gZGF' +
    'ZJcPSdQ4BCMf+Nh5JxxzqB/EjHEpZdYxV6/b/N/f+dENN99RGhpJ3xJIR5s+C0C+uenkE4666POfmjtras3dnfwQO1HYui5GRkunnvah1SvXFN' +
    'pakkTWR8ozZs/4+EfOPun4o2bOmPzCawSwfsOW2+6492e/+O3zzy53CvlCa/PadRtOfc+HHrjnunGdbUEY/02hxxhrbWnybJtzljrJjHG2nRSR' +
    'Skoph4ZHf/Or31933a2/uuz773zbsTVvbGmJiCFyjp/4zy9fcsnlIISTsR3HZowliZRSMsaEEEAkldzU3fv5C75y4y13XvnrH40f1+kH4fbDMw' +
    'xd2C3ZYl5KmQqtymj5Wxf/5MY//uolWiiXzQirJdtUQITqMNq2lf59c3PRLLZnsxm53QmaUm1viBAi4/yF88qF4NURkc9lt2nGrGP+5ca/fvTf' +
    'PzvcP2jlc7nmImdcESVJkl7PkEklozj+/ZV/vPnWu37242+f8e6TdiM/XnHBEJEhfOjcz65esbrQ0hRFcb1aO/ffz3nkvhs+88kPzZox+ReX/2' +
    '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' +
    '/2X9vGMZjgKVAAAAAElFTkSuQmCC', 'base64'),
};
const PWA_MANIFEST = {
  id: '/',
  name: 'Ponto — SS Capital Prime',
  short_name: 'Ponto SS',
  description: 'Ponto eletrônico da SS Capital Prime Empreendimentos',
  lang: 'pt-BR',
  start_url: '/',
  scope: '/',
  display: 'standalone',
  theme_color: PWA_THEME_COLOR,
  background_color: PWA_THEME_COLOR,
  icons: [
    { src: `/icons/icon-192.png?${PWA_VERSION}`, sizes: '192x192', type: 'image/png', purpose: 'any' },
    { src: `/icons/icon-512.png?${PWA_VERSION}`, sizes: '512x512', type: 'image/png', purpose: 'any' },
    { src: `/icons/icon-maskable-512.png?${PWA_VERSION}`, sizes: '512x512', type: 'image/png', purpose: 'maskable' },
  ],
};
/* Service worker seguro: cache-first SÓ nos estáticos versionados abaixo;
   navegação sempre network-first (página nunca vem do cache) e API, batidas
   e fotos nunca são cacheadas. POST vai direto para a rede — bater ponto
   exige online, com foto e localização; o SW não enfileira batida, não
   atrasa e não finge registro offline. */
const SERVICE_WORKER_JS = `'use strict';
const CACHE_NAME = 'ponto-ss-static-${PWA_VERSION}';
const STATIC_ASSETS = [
  '/logo.png',
  '/icons/icon-192.png?${PWA_VERSION}',
  '/icons/icon-512.png?${PWA_VERSION}',
  '/icons/icon-maskable-512.png?${PWA_VERSION}',
  '/apple-touch-icon.png?${PWA_VERSION}',
];
self.addEventListener('install', (event) => {
  event.waitUntil(
    caches.open(CACHE_NAME)
      .then((cache) => cache.addAll(STATIC_ASSETS))
      .then(() => self.skipWaiting())
  );
});
self.addEventListener('activate', (event) => {
  event.waitUntil(
    caches.keys()
      .then((keys) => Promise.all(keys.filter((k) => k !== CACHE_NAME).map((k) => caches.delete(k))))
      .then(() => self.clients.claim())
  );
});
self.addEventListener('fetch', (event) => {
  const request = event.request;
  if (request.method !== 'GET') return;
  const url = new URL(request.url);
  if (url.origin !== self.location.origin) return;
  if (url.pathname.startsWith('/api/')) return;
  if (request.mode === 'navigate') {
    event.respondWith(fetch(request));
    return;
  }
  if (!STATIC_ASSETS.includes(url.pathname + url.search)) return;
  event.respondWith(
    caches.match(request).then((cached) => cached || fetch(request).then((response) => {
      if (response.ok) {
        const copy = response.clone();
        caches.open(CACHE_NAME).then((cache) => cache.put(request, copy));
      }
      return response;
    }))
  );
});
`;
/* Manifest/ícones/SW ficam fora da trava ACCESS_CODE (são só a casca de
   instalação, sem dado nenhum); API e telas continuam travadas. */
const PWA_PUBLIC_PATHS = new Set(['/manifest.webmanifest', '/sw.js', ...Object.keys(PWA_ICONS)]);

fs.mkdirSync(PHOTOS_DIR, { recursive: true, mode: 0o700 });

function emptyDb() { return { users: [], punches: [], corrections: [], sessions: [], audit: [], crmDeliveries: [], settings: { companyLocation: null } }; }
let db;
try { db = JSON.parse(fs.readFileSync(DB_FILE, 'utf8')); } catch { db = emptyDb(); }
for (const k of ['users', 'punches', 'corrections', 'sessions', 'audit', 'crmDeliveries']) if (!Array.isArray(db[k])) db[k] = [];
if (!db.settings || typeof db.settings !== 'object') db.settings = { companyLocation: null };

let saveTimer = null;
function save() {
  clearTimeout(saveTimer);
  saveTimer = setTimeout(() => {
    const tmp = DB_FILE + '.tmp';
    fs.writeFileSync(tmp, JSON.stringify(db, null, 2), { mode: 0o600 });
    fs.renameSync(tmp, DB_FILE);
  }, 30);
}
function saveNow() {
  clearTimeout(saveTimer);
  const tmp = DB_FILE + '.tmp';
  fs.writeFileSync(tmp, JSON.stringify(db, null, 2), { mode: 0o600 });
  fs.renameSync(tmp, DB_FILE);
}

const id = () => crypto.randomUUID();
const nowIso = () => new Date().toISOString();

function hashPassword(password) {
  const salt = crypto.randomBytes(16).toString('hex');
  const hash = crypto.scryptSync(password, salt, 64).toString('hex');
  return `scrypt$${salt}$${hash}`;
}
function verifyPassword(password, stored) {
  const parts = String(stored || '').split('$');
  if (parts.length !== 3 || parts[0] !== 'scrypt') return false;
  const hash = crypto.scryptSync(password, parts[1], 64);
  const expected = Buffer.from(parts[2], 'hex');
  return hash.length === expected.length && crypto.timingSafeEqual(hash, expected);
}

function audit(actorId, action, detail) {
  db.audit.push({ id: id(), at: nowIso(), actorId: actorId || null, action, detail: String(detail || '').slice(0, 500) });
}

function publicUser(u) {
  const restDays = restDaysOf(u);
  return { id: u.id, name: u.name, email: u.email, role: u.role, active: u.active !== false,
    scheduleStart: u.scheduleStart || DEFAULT_SCHEDULE.start, scheduleEnd: u.scheduleEnd || DEFAULT_SCHEDULE.end,
    lunchMinutes: LUNCH_MINUTES,
    restDays, restDayLabels: restDays.map(d => WEEKDAY_LABELS[d]), workdays: workdaysOf(u) };
}

/* ---- datas no fuso da empresa ---- */
function partsInTz(date) {
  const fmt = new Intl.DateTimeFormat('en-CA', { timeZone: TZ, year: 'numeric', month: '2-digit', day: '2-digit',
    hour: '2-digit', minute: '2-digit', second: '2-digit', hour12: false, weekday: 'short' });
  const p = {};
  for (const part of fmt.formatToParts(date)) p[part.type] = part.value;
  const weekdays = { Sun: 0, Mon: 1, Tue: 2, Wed: 3, Thu: 4, Fri: 5, Sat: 6 };
  return { date: `${p.year}-${p.month}-${p.day}`, time: `${p.hour}:${p.minute}:${p.second}`,
    minutes: Number(p.hour) * 60 + Number(p.minute), weekday: weekdays[p.weekday] };
}
function minutesOf(hhmm) { const [h, m] = String(hhmm || '08:00').split(':').map(Number); return h * 60 + (m || 0); }
function fmtMinutes(total) {
  const sign = total < 0 ? '-' : ''; const abs = Math.abs(Math.round(total));
  return `${sign}${Math.floor(abs / 60)}h${String(abs % 60).padStart(2, '0')}`;
}
function fmtSignedMinutes(total) { return (total > 0 ? '+' : '') + fmtMinutes(total); }

/* ---- saldo de compensação (decisão do gestor: compensar, não pagar hora extra) ----
   Dia de folga trabalhado soma as horas trabalhadas como saldo a compensar;
   dia de trabalho encerrado soma (trabalhado − jornada esperada), então sair
   mais cedo ou entrar mais tarde abate o saldo. Falta (dia de trabalho sem
   batida) NÃO entra no saldo. Só conta dia ENCERRADO: com saída registrada
   (inclui o encerramento curto da folga, entrada → saída) ou, no registro
   antigo de folga curta, entrada → saída para o almoço em dia já passado.
   Dia em andamento ou incompleto (ex.: voltou do almoço e não bateu a saída)
   fica fora até encerrar/corrigir, para não distorcer o saldo. */
const LUNCH_MINUTES = DEFAULT_SCHEDULE.lunchMinutes; // intervalo de almoço combinado: 2h, início flexível
function expectedWorkMinutes(user) {
  return Math.max(0, minutesOf(user.scheduleEnd || DEFAULT_SCHEDULE.end)
    - minutesOf(user.scheduleStart || DEFAULT_SCHEDULE.start) - LUNCH_MINUTES);
}
/* Intervalo de almoço do dia: o que importa é a DURAÇÃO (2h), não a hora em
   que começou. Menor que o combinado (além da tolerância) fica marcado para
   conferência no relatório/CSV, sem bloquear batida nenhuma. */
function lunchAssessment(saidaAlmocoAt, voltaAlmocoAt) {
  if (!saidaAlmocoAt || !voltaAlmocoAt) return { minutes: null, shortMinutes: 0, alert: false };
  const minutes = Math.round((new Date(voltaAlmocoAt) - new Date(saidaAlmocoAt)) / 60000);
  const shortMinutes = Math.max(0, LUNCH_MINUTES - minutes);
  return { minutes, shortMinutes, alert: shortMinutes > TOLERANCE_MIN };
}
function compensationForDay({ isRestDay, workedMinutes, expectedMinutes, punchTypes, date, today }) {
  const types = new Set(punchTypes || []);
  const notCounted = { counted: false, minutes: 0 };
  if (!types.size || date > today) return notCounted; // falta/folga sem batida e dia futuro não mexem no saldo
  const closedWithSaida = types.has('entrada') && types.has('saida');
  const shortRestDayPast = isRestDay && date < today && types.has('entrada') && types.has('saida_almoco')
    && !types.has('volta_almoco') && !types.has('saida');
  if (!closedWithSaida && !shortRestDayPast) return notCounted; // em andamento/incompleto
  const worked = Math.max(0, Math.round(workedMinutes || 0));
  return { counted: true, minutes: isRestDay ? worked : worked - Math.max(0, expectedMinutes || 0) };
}
function compensationTotals(days, month, today) {
  let creditMinutes = 0, offsetMinutes = 0;
  for (const day of days || []) {
    if (!day.compensationCounted) continue;
    if (day.compensationMinutes > 0) creditMinutes += day.compensationMinutes;
    else offsetMinutes += -day.compensationMinutes;
  }
  const balanceMinutes = creditMinutes - offsetMinutes;
  const pendingMinutes = Math.max(0, balanceMinutes);
  const monthClosed = month < today.slice(0, 7);
  const alert = monthClosed && balanceMinutes > 0;
  return { compensationCreditMinutes: creditMinutes, compensationCredit: fmtMinutes(creditMinutes),
    compensationOffsetMinutes: offsetMinutes, compensationOffset: fmtMinutes(offsetMinutes),
    compensationBalanceMinutes: balanceMinutes, compensationBalance: fmtSignedMinutes(balanceMinutes),
    compensationPendingMinutes: pendingMinutes, compensationPending: fmtMinutes(pendingMinutes),
    compensationMonthClosed: monthClosed, compensationAlert: alert,
    compensationAlertLabel: alert
      ? 'SALDO A COMPENSAR NÃO COMPENSADO NO MÊS — conferir com o contador (sem compensação, pode virar hora extra)'
      : null };
}

/* horário efetivo da batida (correção mais recente, se houver) */
function effectivePunch(punch) {
  const corrections = db.corrections.filter(c => c.punchId === punch.id);
  if (!corrections.length) return { ...punch, corrected: false };
  const last = corrections[corrections.length - 1];
  return { ...punch, at: last.correctedAt, corrected: true, originalAt: punch.at };
}
function punchesOf(userId, dateStr) {
  return db.punches.filter(p => p.userId === userId && partsInTz(new Date(p.at)).date === dateStr)
    .map(effectivePunch).sort((a, b) => new Date(a.at) - new Date(b.at));
}
function nextPunchType(userId, dateStr) {
  const done = punchesOf(userId, dateStr).map(p => p.type);
  if (done.includes('saida')) return null; // dia encerrado (inclusive folga curta sem almoço)
  return PUNCH_TYPES.find(t => !done.includes(t)) || null;
}
/* Folga curta (ex.: sábado 9h–10h30 fechando venda): na 2ª batida de um dia
   de folga, o funcionário pode encerrar o dia como saída, sem passar pelo
   almoço. Em dia de trabalho o fluxo de 4 batidas continua igual. */
function canCloseDay(user, dateStr) {
  if (!restDaysOf(user).includes(weekdayOf(dateStr))) return false;
  const done = punchesOf(user.id, dateStr).map(p => p.type);
  return done.length === 1 && done[0] === 'entrada';
}

function daySummary(user, dateStr, includeLocation = false) {
  const punches = punchesOf(user.id, dateStr);
  const byType = {};
  for (const p of punches) byType[p.type] = p;
  let worked = 0;
  if (byType.entrada && byType.saida_almoco) worked += (new Date(byType.saida_almoco.at) - new Date(byType.entrada.at)) / 60000;
  if (byType.volta_almoco && byType.saida) worked += (new Date(byType.saida.at) - new Date(byType.volta_almoco.at)) / 60000;
  if (!byType.saida_almoco && byType.entrada && byType.saida) worked = (new Date(byType.saida.at) - new Date(byType.entrada.at)) / 60000;
  let late = 0, earlyLeave = 0;
  const isRest = restDaysOf(user).includes(weekdayOf(dateStr));
  if (byType.entrada && !isRest) {
    const diff = partsInTz(new Date(byType.entrada.at)).minutes - minutesOf(user.scheduleStart || DEFAULT_SCHEDULE.start);
    if (diff > TOLERANCE_MIN) late = diff;
  }
  if (byType.saida && !isRest) {
    const diff = minutesOf(user.scheduleEnd || DEFAULT_SCHEDULE.end) - partsInTz(new Date(byType.saida.at)).minutes;
    if (diff > TOLERANCE_MIN) earlyLeave = diff;
  }
  const lunch = isRest ? { minutes: null, shortMinutes: 0, alert: false }
    : lunchAssessment(byType.saida_almoco && byType.saida_almoco.at, byType.volta_almoco && byType.volta_almoco.at);
  const isRestDay = restDaysOf(user).includes(weekdayOf(dateStr));
  const expectedMinutes = isRestDay ? 0 : expectedWorkMinutes(user);
  const compensation = compensationForDay({ isRestDay, workedMinutes: worked, expectedMinutes,
    punchTypes: punches.map(p => p.type), date: dateStr, today: partsInTz(new Date()).date });
  return { date: dateStr, expectedMinutes, expected: fmtMinutes(expectedMinutes),
    compensationCounted: compensation.counted, compensationMinutes: compensation.minutes,
    compensation: compensation.counted ? fmtSignedMinutes(compensation.minutes) : null,
    punches: punches.map(p => ({ id: p.id, type: p.type, label: PUNCH_LABELS[p.type],
      time: partsInTz(new Date(p.at)).time.slice(0, 5), at: p.at, corrected: !!p.corrected,
      hasPhoto: !!p.photo, photoUrl: p.photo ? `/api/punch-photo?id=${p.id}` : null,
      inconsistency: p.location ? (p.location.inconsistency || null) : null,
      inconsistencyLabel: p.location && p.location.inconsistency ? INCONSISTENCY_LABELS[p.location.inconsistency] : null,
      location: includeLocation && p.location ? p.location : null })),
    inconsistencies: punches.filter(p => p.location && p.location.inconsistency)
      .map(p => p.location.inconsistency),
    workedMinutes: Math.round(worked), worked: fmtMinutes(worked), lateMinutes: late,
    earlyLeaveMinutes: earlyLeave, lunchMinutes: lunch.minutes,
    lunchShortMinutes: lunch.shortMinutes, lunchAlert: lunch.alert };
}

function addDays(dateStr, amount) {
  const [y, m, d] = dateStr.split('-').map(Number);
  const date = new Date(Date.UTC(y, m - 1, d + amount));
  return date.toISOString().slice(0, 10);
}
function weekdayOf(dateStr) {
  const [y, m, d] = dateStr.split('-').map(Number);
  return new Date(Date.UTC(y, m - 1, d)).getUTCDay();
}
function weekStartOf(dateStr) { // semana de segunda a domingo
  const weekday = weekdayOf(dateStr);
  return addDays(dateStr, weekday === 0 ? -6 : 1 - weekday);
}
function weeklySummary(user, anyDateInWeek) {
  const start = weekStartOf(anyDateInWeek);
  const end = addDays(start, 6);
  let workedMinutes = 0;
  for (let i = 0; i < 7; i++) workedMinutes += daySummary(user, addDays(start, i)).workedMinutes;
  // Numa semana que cruza a virada, vale o limite vigente no domingo (o mais restritivo).
  const limitMinutes = weeklyLimitMinutes(end);
  const overtimeMinutes = Math.max(0, workedMinutes - limitMinutes);
  return { start, end, workedMinutes, worked: fmtMinutes(workedMinutes),
    limitMinutes, limit: fmtMinutes(limitMinutes), overtimeMinutes,
    overtime: fmtMinutes(overtimeMinutes), overLimit: overtimeMinutes > 0 };
}

function monthReport(user, month, includeLocation = false) { // month = 'YYYY-MM'
  const [y, m] = month.split('-').map(Number);
  const daysInMonth = new Date(Date.UTC(y, m, 0)).getUTCDate();
  const today = partsInTz(new Date()).date;
  const restDays = restDaysOf(user);
  const days = []; let totalWorked = 0, totalLate = 0, absences = 0, presentDays = 0, inconsistencyCount = 0, lunchShortTotal = 0, lunchShortDays = 0;
  let restDayCount = 0, scheduledWorkDays = 0;
  for (let d = 1; d <= daysInMonth; d++) {
    const dateStr = `${month}-${String(d).padStart(2, '0')}`;
    const weekday = weekdayOf(dateStr);
    const isRestDay = restDays.includes(weekday);
    const isWorkday = !isRestDay;
    const summary = daySummary(user, dateStr, includeLocation);
    const hasPunch = summary.punches.length > 0;
    const absent = isWorkday && !hasPunch && dateStr < today;
    if (hasPunch) presentDays++;
    if (isRestDay) restDayCount++; else scheduledWorkDays++;
    if (absent) absences++;
    totalWorked += summary.workedMinutes; totalLate += summary.lateMinutes; inconsistencyCount += summary.inconsistencies.length;
    if (summary.lunchAlert) { lunchShortTotal += summary.lunchShortMinutes; lunchShortDays++; }
    days.push({ ...summary, weekday, weekdayLabel: WEEKDAY_LABELS[weekday], isWorkday, isRestDay, absent });
  }
  const weekStarts = [...new Set(days.map(day => weekStartOf(day.date)))];
  const weeks = weekStarts.map(start => weeklySummary(user, start));
  const overtimeMinutes = weeks.reduce((sum, week) => sum + week.overtimeMinutes, 0);
  const weeksOverLimit = weeks.filter(week => week.overLimit).length;
  return { user: publicUser(user), month, days, weeks,
    totals: { workedMinutes: totalWorked, worked: fmtMinutes(totalWorked),
      lateMinutes: totalLate, lunchShortMinutes: lunchShortTotal, lunchShortDays, absences, presentDays, workedDays: presentDays,
      restDays: restDayCount, scheduledWorkDays, overtimeMinutes,
      overtime: fmtMinutes(overtimeMinutes), weeksOverLimit, inconsistencies: inconsistencyCount,
      expectedDailyMinutes: expectedWorkMinutes(user), expectedDaily: fmtMinutes(expectedWorkMinutes(user)),
      ...compensationTotals(days, month, today) } };
}

/* ---- integração ponto -> CRM: relatório de fim de ciclo ----
   Protocolo fixo: POST CRM_REPORT_URL com header x-ss-integration-secret
   (chave resolvida por resolveSsIntegrationSecret, abaixo).
   O CRM responde 201 criado / 200 {duplicate:true} / 503 não configurado /
   401 segredo errado. O envio nunca trava nem derruba o ponto. */
const DEFAULT_CRM_REPORT_URL = 'http://127.0.0.1:3000/api/integracao/ponto-relatorio';
const CRM_NOT_CONFIGURED_MSG = 'Integração com o CRM não configurada no servidor (SS_INTEGRATION_SECRET).';
const cycleDeliveriesInFlight = new Set();
/* Chave da integração ponto → CRM, resolvida nesta ordem:
   1) SS_INTEGRATION_SECRET definida no ambiente (mesmo vazia ou curta)
      manda: vazia/curta = integração desligada, como sempre. É o
      caminho de servidores separados: mesmo valor nos dois ambientes.
   2) Variável AUSENTE e PONTO_DATA_DIR explícito (oficial: ponto e CRM
      no mesmo servidor, dados em pastas irmãs): a chave vive no arquivo
      compartilhado irmão das pastas de dados
      (dirname(PONTO_DATA_DIR)/ss-integration-secret), criado sozinho na
      primeira chamada com segredo aleatório forte e permissão 0600; o
      outro serviço lê o mesmo arquivo. Sem passo manual.
      SS_INTEGRATION_SECRET_FILE, se definida, troca o caminho.
   Falha ao criar/ler o arquivo = integração não configurada (ciclo fica
   pendente), sem derrubar o ponto. O valor nunca é logado nem exposto. */
let ssIntegrationSecretCache = null;
function ssIntegrationSecretFile() {
  const override = typeof process.env.SS_INTEGRATION_SECRET_FILE === 'string'
    ? process.env.SS_INTEGRATION_SECRET_FILE.trim() : '';
  if (override) return path.resolve(override);
  if (!PONTO_DATA_DIR_EXPLICIT) return null;
  return path.join(path.dirname(path.resolve(DATA_DIR)), 'ss-integration-secret');
}
function readSsIntegrationSecretFile(file) {
  /* Retry curto: o outro serviço pode ter acabado de criar o arquivo
     (existe, mas a escrita ainda não terminou). Arquivo inválido de
     verdade nunca é sobrescrito — integração fica desligada. */
  for (let attempt = 0; attempt < 10; attempt++) {
    let value = '';
    try { value = fs.readFileSync(file, 'utf8').trim(); } catch { return ''; }
    if (value.length >= 32 && !/\s/.test(value)) return value;
    if (attempt < 9) Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 20);
  }
  return '';
}
function resolveSsIntegrationSecret() {
  if (typeof process.env.SS_INTEGRATION_SECRET === 'string') {
    return process.env.SS_INTEGRATION_SECRET.trim();
  }
  const file = ssIntegrationSecretFile();
  if (!file) return '';
  if (ssIntegrationSecretCache && ssIntegrationSecretCache.file === file) {
    return ssIntegrationSecretCache.value;
  }
  let value = readSsIntegrationSecretFile(file);
  if (!value) {
    let fd = null;
    try {
      fs.mkdirSync(path.dirname(file), { recursive: true, mode: 0o700 });
      fd = fs.openSync(file, 'wx', 0o600);
      value = crypto.randomBytes(32).toString('hex');
      fs.writeFileSync(fd, `${value}\n`);
      fs.fsyncSync(fd);
    } catch (err) {
      const createdHere = fd !== null;
      value = '';
      if (err && err.code === 'EEXIST') value = readSsIntegrationSecretFile(file);
      else if (createdHere) { try { fs.unlinkSync(file); } catch { /* fica p/ correção manual */ } }
    } finally {
      if (fd !== null) { try { fs.closeSync(fd); } catch { /* já fechado */ } }
    }
  }
  if (value) ssIntegrationSecretCache = { file, value };
  return value;
}
function integrationConfigured(secret) {
  const value = secret !== undefined ? secret : resolveSsIntegrationSecret();
  return typeof value === 'string' && value.length >= 16;
}
/* CSV mensal idêntico ao de /api/export.csv (mesmas linhas/colunas/BOM,
   incluindo as colunas de saldo de compensação da raiz).
   `reports` é reuso interno opcional para não recalcular o mês. */
function buildMonthCsv(month, reports) {
  const csvCell = value => {
    const text = String(value ?? '');
    return /[;"\r\n]/.test(text) ? `"${text.replace(/"/g, '""')}"` : text;
  };
  const csvRow = values => values.map(csvCell).join(';');
  const monthReports = reports || db.users.map(user => monthReport(user, month, true));
  const lines = ['RELATÓRIO MENSAL DO PONTO — SS CAPITAL PRIME', `mes;${month}`, '',
    'BATIDAS DO MÊS',
    'funcionario;email;data;dia_semana;tipo_dia;entrada;saida_almoco;volta_almoco;saida;horas_trabalhadas;atraso_min;falta;batida_corrigida;distancia_maxima_empresa_m;inconsistencias;saldo_compensacao_min;saldo_compensacao;intervalo_almoco_min;alerta_intervalo_almoco'];
  for (const report of monthReports) {
    const user = report.user;
    for (const day of report.days) {
      const t = type => { const p = day.punches.find(x => x.type === type); return p ? p.time : ''; };
      lines.push(csvRow([user.name, user.email, day.date, day.weekdayLabel,
        day.isRestDay ? 'FOLGA' : 'TRABALHO', t('entrada'), t('saida_almoco'), t('volta_almoco'), t('saida'),
        day.worked, day.lateMinutes, day.absent ? 'SIM' : '',
        day.punches.some(p => p.corrected) ? 'SIM' : '',
        day.punches.reduce((max, p) => Math.max(max, p.location && p.location.distanceMeters ? p.location.distanceMeters : 0), 0) || '',
        [...new Set(day.inconsistencies)].join(' + '),
        day.compensationCounted ? day.compensationMinutes : '',
        day.compensationCounted ? day.compensation : '',
        day.lunchMinutes === null ? '' : day.lunchMinutes,
        day.lunchAlert ? `INTERVALO DE ALMOÇO MENOR QUE 2H — CONFERIR (${day.lunchShortMinutes} min a menos)` : '']));
    }
  }
  lines.push('', 'RESUMO DO MÊS PARA O CONTADOR',
    'funcionario;email;mes;folgas_definidas;dias_previstos;dias_trabalhados;folgas_no_mes;faltas;atraso_min;horas_no_mes;horas_extras_semana;semanas_acima_do_limite;inconsistencias_no_mes;saldo_gerado_compensacao_min;saldo_gerado_compensacao;compensado_no_mes_min;compensado_no_mes;saldo_a_compensar_min;saldo_a_compensar;alerta_saldo_compensacao;dias_intervalo_almoco_menor_2h;intervalo_almoco_faltante_min');
  for (const report of monthReports) {
    const t = report.totals;
    lines.push(csvRow([report.user.name, report.user.email, month,
      report.user.restDayLabels.join(' e '), t.scheduledWorkDays, t.workedDays, t.restDays,
      t.absences, t.lateMinutes, t.worked, t.overtime, t.weeksOverLimit, t.inconsistencies,
      t.compensationCreditMinutes, t.compensationCredit, t.compensationOffsetMinutes, t.compensationOffset,
      t.compensationPendingMinutes, t.compensationPending,
      t.compensationAlert ? 'SALDO POSITIVO NÃO COMPENSADO — CONFERIR COM O CONTADOR (PODE VIRAR HORA EXTRA)' : '',
      t.lunchShortDays, t.lunchShortMinutes]));
  }
  lines.push('', 'HORAS POR SEMANA (segunda a domingo)',
    'funcionario;email;semana_inicio;semana_fim;horas_na_semana;limite_semanal;horas_extras;alerta_limite');
  for (const report of monthReports) {
    for (const week of report.weeks) {
      lines.push(csvRow([report.user.name, report.user.email, week.start, week.end,
        week.worked, week.limit, week.overtime, week.overLimit ? 'ACIMA DO LIMITE' : '']));
    }
  }
  return '\uFEFF' + lines.join('\r\n');
}
function buildCycleReportPayload(month) { // month = 'YYYY-MM' (ciclo)
  const reports = db.users.map(user => monthReport(user, month, true));
  const employees = reports.map(report => {
    const t = report.totals;
    return { name: report.user.name, email: report.user.email,
      worked: t.worked, workedMinutes: t.workedMinutes, absences: t.absences,
      lateMinutes: t.lateMinutes, lunchShortMinutes: t.lunchShortMinutes, lunchShortDays: t.lunchShortDays,
      overtime: t.overtime, overtimeMinutes: t.overtimeMinutes,
      inconsistencies: t.inconsistencies, presentDays: t.presentDays,
      scheduledWorkDays: t.scheduledWorkDays, restDays: t.restDays };
  });
  const inconsistencyDetails = [];
  for (const report of reports) {
    for (const day of report.days) {
      for (const punch of day.punches) {
        if (!punch.inconsistency || inconsistencyDetails.length >= 200) continue;
        inconsistencyDetails.push({ employeeName: report.user.name, date: day.date,
          type: punch.inconsistency,
          label: INCONSISTENCY_LABELS[punch.inconsistency] || punch.inconsistency });
      }
    }
  }
  const sum = key => employees.reduce((total, e) => total + e[key], 0);
  const workedMinutes = sum('workedMinutes'), overtimeMinutes = sum('overtimeMinutes');
  return { cycle: month, generatedAt: nowIso(), source: 'ponto',
    summary: { employees: employees.length, workedMinutes, worked: fmtMinutes(workedMinutes),
      absences: sum('absences'), lateMinutes: sum('lateMinutes'),
      overtimeMinutes, overtime: fmtMinutes(overtimeMinutes),
      inconsistencies: sum('inconsistencies'), inconsistencyDetails },
    employees, fileName: `ponto-${month}.csv`, csv: buildMonthCsv(month, reports) };
}
function postJsonToCrm(urlString, secret, payload) {
  return new Promise((resolve, reject) => {
    let target;
    try { target = new URL(urlString); } catch {
      const err = new Error('URL inválida'); err.code = 'CRM_INVALID_URL'; return reject(err);
    }
    if (target.protocol !== 'http:' && target.protocol !== 'https:') {
      const err = new Error('URL inválida'); err.code = 'CRM_INVALID_URL'; return reject(err);
    }
    const body = JSON.stringify(payload);
    const lib = target.protocol === 'https:' ? https : http;
    const req = lib.request(target, { method: 'POST', timeout: 10000,
      headers: { 'Content-Type': 'application/json', 'x-ss-integration-secret': secret,
        'Content-Length': Buffer.byteLength(body) } }, res => {
      const chunks = []; let size = 0;
      res.on('data', chunk => { size += chunk.length; if (size <= 65536) chunks.push(chunk); });
      res.on('end', () => {
        let json = null;
        try { json = JSON.parse(Buffer.concat(chunks).toString('utf8')); } catch {}
        resolve({ status: res.statusCode, json });
      });
    });
    req.on('timeout', () => {
      const err = new Error('tempo esgotado'); err.code = 'CRM_TIMEOUT'; req.destroy(err);
    });
    req.on('error', reject);
    req.end(body);
  });
}
function safeSaveNow() {
  try { saveNow(); } catch { console.error('cycle-report: falha ao salvar o registro de entrega'); }
}
function failCycleDelivery(record, actorId, message, httpStatus) {
  record.status = 'erro'; record.lastError = message;
  audit(actorId, 'cycle-report.error',
    `Falha ao enviar o relatório do ciclo ${record.cycle} ao CRM: ${message}`);
  safeSaveNow();
  return { ok: false, status: 'erro', cycle: record.cycle, error: message,
    ...(httpStatus ? { httpStatus } : {}), delivery: record };
}
/* Gera e entrega o relatório do ciclo ao CRM. Nunca rejeita: o resultado
   volta como {ok, status, error?} e fica registrado em db.crmDeliveries
   (um registro por ciclo). Sem force, ciclo já 'enviado' é pulado. */
async function deliverCycleReport(month, { url, secret, actorId, force } = {}) {
  const cycle = month;
  const targetUrl = url || process.env.CRM_REPORT_URL || DEFAULT_CRM_REPORT_URL;
  const secretValue = secret !== undefined ? secret : resolveSsIntegrationSecret();
  let record = db.crmDeliveries.find(d => d.cycle === cycle) || null;
  if (record && record.status === 'enviado' && !force)
    return { ok: true, skipped: true, status: 'enviado', cycle, duplicate: !!record.duplicate, delivery: record };
  /* Repetição automática sem segredo: já está 'pendente' registrado; não
     gera de novo nem enche a auditoria a cada hora/boot. */
  if (!integrationConfigured(secretValue) && record && record.status === 'pendente'
      && record.lastError === CRM_NOT_CONFIGURED_MSG && !force)
    return { ok: false, notConfigured: true, status: 'pendente', cycle, error: CRM_NOT_CONFIGURED_MSG, delivery: record };
  if (cycleDeliveriesInFlight.has(cycle))
    return { ok: false, inProgress: true, status: record ? record.status : 'pendente', cycle,
      error: 'Já existe um envio deste ciclo em andamento. Aguarde alguns segundos e confira o status.', delivery: record };
  cycleDeliveriesInFlight.add(cycle);
  try {
    const payload = buildCycleReportPayload(cycle);
    if (!record) {
      record = { cycle, generatedAt: payload.generatedAt, sentAt: null, status: 'pendente',
        attempts: 0, lastError: null, duplicate: false };
      db.crmDeliveries.push(record);
    }
    record.generatedAt = payload.generatedAt;
    audit(actorId || null, 'cycle-report.generated',
      `Relatório do ciclo ${cycle} gerado para envio ao CRM (${payload.summary.employees} funcionário(s), ${payload.summary.inconsistencies} inconsistência(s))`);
    if (!integrationConfigured(secretValue)) {
      record.status = 'pendente'; record.lastError = CRM_NOT_CONFIGURED_MSG;
      audit(actorId || null, 'cycle-report.error',
        `Relatório do ciclo ${cycle} não enviado: ${CRM_NOT_CONFIGURED_MSG}`);
      safeSaveNow();
      return { ok: false, notConfigured: true, status: 'pendente', cycle, error: CRM_NOT_CONFIGURED_MSG, delivery: record };
    }
    record.attempts = (record.attempts || 0) + 1;
    let response;
    try { response = await postJsonToCrm(targetUrl, secretValue, payload); }
    catch (err) {
      const message = err && err.code === 'CRM_TIMEOUT'
        ? 'Tempo esgotado ao enviar o relatório ao CRM (10s). Tente de novo em alguns minutos.'
        : err && err.code === 'CRM_INVALID_URL'
        ? 'URL do CRM inválida no servidor (CRM_REPORT_URL).'
        : `Não foi possível falar com o CRM (${(err && err.code) || 'erro de rede'}). Tente de novo em alguns minutos.`;
      return failCycleDelivery(record, actorId || null, message);
    }
    if (response.status === 200 || response.status === 201) {
      record.status = 'enviado'; record.sentAt = nowIso(); record.lastError = null;
      record.duplicate = !!(response.json && response.json.duplicate);
      audit(actorId || null, 'cycle-report.sent',
        `Relatório do ciclo ${cycle} enviado ao CRM${record.duplicate ? ' (o CRM já tinha este ciclo; duplicado ignorado)' : ''}`);
      safeSaveNow();
      return { ok: true, status: 'enviado', cycle, duplicate: record.duplicate, delivery: record };
    }
    const message = response.status === 401
      ? 'O CRM recusou o envio: segredo de integração incorreto (401).'
      : response.status === 503
      ? 'O CRM ainda não está com a integração configurada (503).'
      : `O CRM respondeu com erro ao receber o relatório (HTTP ${response.status}).`;
    return failCycleDelivery(record, actorId || null, message, response.status);
  } catch (err) {
    console.error('cycle-report:', err && err.message);
    if (record) return failCycleDelivery(record, actorId || null,
      'Erro interno ao gerar/enviar o relatório do ciclo ao CRM.');
    return { ok: false, status: 'erro', cycle, error: 'Erro interno ao gerar/enviar o relatório do ciclo ao CRM.' };
  } finally { cycleDeliveriesInFlight.delete(cycle); }
}
function previousCycleMonth(now = new Date()) { // mês anterior ao atual, fuso da empresa
  const [y, m] = partsInTz(now).date.slice(0, 7).split('-').map(Number);
  return new Date(Date.UTC(y, m - 2, 1)).toISOString().slice(0, 7);
}
/* Gatilho automático: fecha o mês anterior (nunca o corrente) se ainda não
   foi entregue. Falha fica registrada e tenta de novo na próxima hora/boot. */
async function checkPreviousCycleDelivery() {
  try {
    if (!db.users.length) return null; // sistema ainda sem equipe: nada a fechar
    const cycle = previousCycleMonth();
    /* Ciclo sem nenhuma batida (ex.: mês anterior à implantação) não
       gera relatório sozinho; se precisar, o gestor usa o botão manual. */
    if (!db.punches.some(p => partsInTz(new Date(p.at)).date.slice(0, 7) === cycle)) return null;
    const record = db.crmDeliveries.find(d => d.cycle === cycle);
    if (record && record.status === 'enviado') return null;
    return await deliverCycleReport(cycle, { actorId: null });
  } catch (err) {
    console.error('cycle-report automático:', err && err.message);
    return null;
  }
}

/* ---- sessões ---- */
function createSession(userId) {
  const token = crypto.randomBytes(32).toString('hex');
  const tokenHash = crypto.createHash('sha256').update(token).digest('hex');
  db.sessions = db.sessions.filter(s => new Date(s.expiresAt) > new Date());
  db.sessions.push({ tokenHash, userId, createdAt: nowIso(), expiresAt: new Date(Date.now() + 12 * 3600 * 1000).toISOString() });
  save();
  return token;
}
function sessionUser(req) {
  const cookie = req.headers.cookie || '';
  const match = cookie.match(/(?:^|;\s*)ponto_session=([a-f0-9]+)/);
  if (!match) return null;
  const tokenHash = crypto.createHash('sha256').update(match[1]).digest('hex');
  const session = db.sessions.find(s => s.tokenHash === tokenHash && new Date(s.expiresAt) > new Date());
  if (!session) return null;
  const user = db.users.find(u => u.id === session.userId);
  return user && user.active !== false ? user : null;
}

/* ---- rate limit simples de login ---- */
const loginAttempts = new Map();
function loginBlocked(key) {
  const rec = loginAttempts.get(key);
  return rec && rec.count >= 8 && Date.now() - rec.firstAt < 10 * 60 * 1000;
}
function loginFailed(key) {
  const rec = loginAttempts.get(key);
  if (!rec || Date.now() - rec.firstAt > 10 * 60 * 1000) loginAttempts.set(key, { count: 1, firstAt: Date.now() });
  else rec.count++;
}


/* foto obrigatória da batida: valida magic bytes e tamanho, nunca confia no tipo declarado */
function parsePunchPhoto(value) {
  if (!value || typeof value !== 'string') return { error: 'Foto obrigatória: tire uma foto para bater o ponto.' };
  const match = value.match(/^data:image\/(jpeg|png);base64,([A-Za-z0-9+/=\s]+)$/);
  if (!match) return { error: 'Foto inválida: envie uma imagem JPEG ou PNG tirada na hora.' };
  let buf;
  try { buf = Buffer.from(match[2], 'base64'); } catch { return { error: 'Foto inválida: não foi possível ler a imagem.' }; }
  if (buf.length < 100) return { error: 'Foto inválida: imagem muito pequena ou vazia.' };
  if (buf.length > MAX_PHOTO_BYTES) return { error: 'Foto muito grande: tire a foto de novo (ela é reduzida automaticamente).' };
  const isJpeg = buf[0] === 0xff && buf[1] === 0xd8 && buf[2] === 0xff;
  const isPng = buf.subarray(0, 8).equals(Buffer.from([0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a]));
  if (!isJpeg && !isPng) return { error: 'Foto inválida: o arquivo não é uma imagem JPEG ou PNG de verdade.' };
  return { buffer: buf, mime: isJpeg ? 'image/jpeg' : 'image/png', ext: isJpeg ? 'jpg' : 'png' };
}

/* ---- trava de código de acesso único (ACCESS_CODE) ----
   Se ACCESS_CODE estiver definida no ambiente, nada abre sem o código:
   nem tela, nem API. Código correto grava cookie assinado HttpOnly de
   180 dias. Sem a variável, comportamento atual intacto. O código nunca
   fica no código-fonte: só no ambiente do servidor. */
const ACCESS_CODE = typeof process.env.ACCESS_CODE === 'string' ? process.env.ACCESS_CODE.trim() : '';
const ACCESS_COOKIE = 'ss_access';
const ACCESS_MAX_AGE = 180 * 86400;
const accessAttempts = new Map();
function accessKey() { return crypto.createHash('sha256').update('ss-access:' + ACCESS_CODE).digest(); }
function accessCookieValue() {
  const exp = Date.now() + ACCESS_MAX_AGE * 1000;
  const sig = crypto.createHmac('sha256', accessKey()).update(String(exp)).digest('base64url');
  return `${exp}.${sig}`;
}
function accessCookieOk(req) {
  if (!ACCESS_CODE) return true;
  const cookie = req.headers.cookie || '';
  let value = '';
  for (const part of cookie.split(';')) {
    const [name, ...rest] = part.trim().split('=');
    if (name === ACCESS_COOKIE) value = rest.join('=');
  }
  const [exp, sig] = value.split('.');
  if (!exp || !sig || !(Number(exp) > Date.now())) return false;
  const expected = crypto.createHmac('sha256', accessKey()).update(exp).digest('base64url');
  const a = Buffer.from(sig), b = Buffer.from(expected);
  return a.length === b.length && crypto.timingSafeEqual(a, b);
}
function accessCodeOk(candidate) {
  if (typeof candidate !== 'string' || !candidate) return false;
  const a = crypto.createHash('sha256').update(candidate).digest();
  const b = crypto.createHash('sha256').update(ACCESS_CODE).digest();
  return crypto.timingSafeEqual(a, b);
}
function accessGateHtml(error) {
  return `<!DOCTYPE html><html lang="pt-BR"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#060f1e">
<link rel="manifest" href="/manifest.webmanifest">
<meta name="mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">
<meta name="apple-mobile-web-app-title" content="Ponto SS">
<link rel="apple-touch-icon" sizes="180x180" href="/apple-touch-icon.png?v2">
<title>SS Capital Prime — Código de acesso</title>
<style>body{margin:0;min-height:100vh;display:flex;align-items:center;justify-content:center;background:#061426;color:#fff;font-family:system-ui,sans-serif;padding:20px;box-sizing:border-box}
.card{width:min(380px,100%);text-align:center;background:#0d2138;border:1px solid #2d5a78;border-radius:20px;padding:32px 26px}
.logo{width:min(240px,70vw);margin:0 auto 10px;display:block}
h1{font-size:22px;margin:8px 0 4px}p{color:#cbe1f5;font-size:15px}
input{width:100%;box-sizing:border-box;padding:14px;font-size:17px;border-radius:12px;border:1px solid #2d5a78;background:#061426;color:#fff;text-align:center;margin:14px 0}
button{width:100%;padding:14px;font-size:17px;font-weight:700;border:0;border-radius:12px;background:#d4af37;color:#061426;cursor:pointer}
.erro{color:#ff9c9c;font-weight:600}</style></head><body>
<form class="card" method="POST" action="/access-code">
<img class="logo" src="/logo.png" alt="SS Capital Prime Empreendimentos">
<h1>Código de acesso</h1><p>Digite o código da empresa para entrar.</p>
${error ? '<p class="erro">Código incorreto. Tente de novo.</p>' : ''}
<input name="code" type="password" autocomplete="off" autofocus required placeholder="Código de acesso">
<button type="submit">Entrar</button></form></body></html>`;
}
function readSmallBody(req) {
  return new Promise((resolve) => {
    let size = 0; const chunks = [];
    req.on('data', c => { size += c.length; if (size > 8192) { req.destroy(); resolve(''); } else chunks.push(c); });
    req.on('end', () => resolve(Buffer.concat(chunks).toString('utf8')));
    req.on('error', () => resolve(''));
  });
}
/* Retorna true se a requisição foi tratada pela trava. */
async function accessGate(req, res, pathname) {
  if (!ACCESS_CODE || accessCookieOk(req)) return false;
  if ((req.method === 'GET' || req.method === 'HEAD') && (pathname === '/logo.png' || PWA_PUBLIC_PATHS.has(pathname))) return false;
  const ip = (req.socket && req.socket.remoteAddress) || 'sem-ip';
  if (pathname === '/access-code' && req.method === 'POST') {
    const rec = accessAttempts.get(ip);
    if (rec && rec.count >= 8 && Date.now() - rec.firstAt < 10 * 60 * 1000) {
      res.writeHead(429, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
      res.end(accessGateHtml(true)); return true;
    }
    const raw = await readSmallBody(req);
    let candidate = '';
    try { candidate = JSON.parse(raw).code || ''; } catch { candidate = new URLSearchParams(raw).get('code') || ''; }
    if (accessCodeOk(candidate)) {
      accessAttempts.delete(ip);
      const proto = String(req.headers['x-forwarded-proto'] || '').split(',')[0].trim().toLowerCase();
      const secure = proto === 'https' ? '; Secure' : '';
      res.writeHead(303, { Location: '/', 'Cache-Control': 'no-store',
        'Set-Cookie': `${ACCESS_COOKIE}=${accessCookieValue()}; HttpOnly; Path=/; SameSite=Lax; Max-Age=${ACCESS_MAX_AGE}${secure}` });
      res.end(); return true;
    }
    if (!rec || Date.now() - rec.firstAt > 10 * 60 * 1000) accessAttempts.set(ip, { count: 1, firstAt: Date.now() });
    else rec.count++;
    res.writeHead(401, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
    res.end(accessGateHtml(true)); return true;
  }
  if (pathname.startsWith('/api/')) {
    res.writeHead(401, { 'Content-Type': 'application/json; charset=utf-8', 'Cache-Control': 'no-store' });
    res.end(JSON.stringify({ error: 'Digite o código de acesso da empresa para entrar.', accessCodeRequired: true }));
    return true;
  }
  res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
  res.end(accessGateHtml(false)); return true;
}

/* ---- HTTP ---- */
function send(res, status, body, type = 'application/json; charset=utf-8', extra = {}) {
  const data = type.startsWith('application/json') ? JSON.stringify(body) : body;
  res.writeHead(status, { 'Content-Type': type, 'X-Content-Type-Options': 'nosniff',
    'X-Frame-Options': 'DENY', 'Referrer-Policy': 'no-referrer', 'Cache-Control': 'no-store', ...extra });
  if (res.req && res.req.method === 'HEAD') return res.end(); // HEAD: só cabeçalhos
  res.end(data);
}
function readBody(req) {
  return new Promise((resolve, reject) => {
    let size = 0; const chunks = [];
    req.on('data', c => { size += c.length; if (size > 2 * 1024 * 1024) { reject(new Error('grande')); req.destroy(); } else chunks.push(c); });
    req.on('end', () => { try { resolve(chunks.length ? JSON.parse(Buffer.concat(chunks).toString('utf8')) : {}); } catch { resolve({}); } });
    req.on('error', reject);
  });
}
const cleanEmail = e => String(e || '').trim().toLowerCase();
const validEmail = e => /^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(e);

const MIME = { '.html': 'text/html; charset=utf-8', '.png': 'image/png', '.js': 'text/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8' };

const server = http.createServer(async (req, res) => {
  try {
    const url = new URL(req.url, 'http://localhost');
    const pathname = url.pathname;
    if (await accessGate(req, res, pathname)) return;

    if (pathname === '/logo.png' && (req.method === 'GET' || req.method === 'HEAD')) {
      return send(res, 200, LOGO_PNG, 'image/png', { 'Cache-Control': 'public, max-age=86400' });
    }
    if (pathname === '/manifest.webmanifest' && (req.method === 'GET' || req.method === 'HEAD')) {
      return send(res, 200, JSON.stringify(PWA_MANIFEST), 'application/manifest+json; charset=utf-8',
        { 'Cache-Control': 'public, max-age=3600' });
    }
    if (pathname === '/sw.js' && (req.method === 'GET' || req.method === 'HEAD')) {
      return send(res, 200, SERVICE_WORKER_JS, 'text/javascript; charset=utf-8',
        { 'Cache-Control': 'no-cache', 'Service-Worker-Allowed': '/' });
    }
    if ((req.method === 'GET' || req.method === 'HEAD') && PWA_ICONS[pathname]) {
      return send(res, 200, PWA_ICONS[pathname], 'image/png',
        { 'Cache-Control': 'public, max-age=31536000, immutable' });
    }
    if (!pathname.startsWith('/api/')) {
      const file = pathname === '/' ? 'index.html' : pathname.slice(1);
      const full = path.join(PUBLIC_DIR, file);
      if (!full.startsWith(PUBLIC_DIR) || !fs.existsSync(full) || fs.statSync(full).isDirectory()) return send(res, 404, 'Não encontrado', 'text/plain; charset=utf-8');
      return send(res, 200, fs.readFileSync(full), MIME[path.extname(full)] || 'application/octet-stream',
        { 'Cache-Control': file === 'index.html' ? 'no-store' : 'public, max-age=86400' });
    }

    if (req.method === 'POST' && req.headers['x-ponto'] !== '1') return send(res, 403, { error: 'Requisição inválida.' });
    const body = req.method === 'POST' ? await readBody(req) : {};
    const me = sessionUser(req);
    const requireAuth = () => { if (!me) { send(res, 401, { error: 'Faça login para continuar.' }); return false; } return true; };
    const requireManager = () => { if (!requireAuth()) return false;
      if (me.role !== 'manager') { send(res, 403, { error: 'Só o gestor pode fazer isso.' }); return false; } return true; };

    /* estado inicial / sessão */
    if (pathname === '/api/state' && req.method === 'GET') {
      const today = partsInTz(new Date());
      const out = { needsSetup: db.users.length === 0, setupTokenRequired: !!SETUP_TOKEN,
        serverNow: { date: today.date, time: today.time }, me: me ? publicUser(me) : null };
      const loc = companyLocation();
      out.companyLocationConfigured = !!loc;
      out.companyRadiusMeters = loc ? loc.radiusMeters : DEFAULT_RADIUS_METERS;
      out.companyLocation = me && me.role === 'manager' ? loc : null;
      if (me) {
        out.today = daySummary(me, today.date);
        out.nextPunch = nextPunchType(me.id, today.date);
        out.nextPunchLabel = out.nextPunch ? PUNCH_LABELS[out.nextPunch] : null;
        out.canCloseDay = canCloseDay(me, today.date);
      }
      return send(res, 200, out);
    }

    /* primeiro acesso: cria o gestor */
    if (pathname === '/api/setup' && req.method === 'POST') {
      if (db.users.length) return send(res, 409, { error: 'O sistema já foi configurado.' });
      if (SETUP_TOKEN && body.token !== SETUP_TOKEN) return send(res, 403, { error: 'Token de instalação inválido.' });
      const name = String(body.name || '').trim(), email = cleanEmail(body.email), password = String(body.password || '');
      if (!name || !validEmail(email)) return send(res, 400, { error: 'Informe nome e e-mail válidos.' });
      if (password.length < 12) return send(res, 400, { error: 'A senha precisa ter pelo menos 12 caracteres.' });
      const user = { id: id(), name, email, passwordHash: hashPassword(password), role: 'manager', active: true,
        scheduleStart: DEFAULT_SCHEDULE.start, scheduleEnd: DEFAULT_SCHEDULE.end,
        restDays: [...DEFAULT_REST_DAYS], workdays: [1, 2, 3, 4, 5], createdAt: nowIso() };
      db.users.push(user); audit(user.id, 'setup', `Gestor criado: ${email}`); saveNow();
      const token = createSession(user.id);
      return send(res, 201, { me: publicUser(user) }, 'application/json; charset=utf-8',
        { 'Set-Cookie': `ponto_session=${token}; HttpOnly; Path=/; SameSite=Lax; Max-Age=${12 * 3600}` });
    }

    if (pathname === '/api/login' && req.method === 'POST') {
      const email = cleanEmail(body.email), password = String(body.password || '');
      const key = `${req.socket.remoteAddress}:${email}`;
      if (loginBlocked(key)) return send(res, 429, { error: 'Muitas tentativas. Aguarde alguns minutos.' });
      const user = db.users.find(u => u.email === email && u.active !== false);
      if (!user || !verifyPassword(password, user.passwordHash)) {
        loginFailed(key); return send(res, 401, { error: 'E-mail ou senha incorretos.' });
      }
      loginAttempts.delete(key);
      audit(user.id, 'login', `Login: ${email}`); save();
      const token = createSession(user.id);
      return send(res, 200, { me: publicUser(user) }, 'application/json; charset=utf-8',
        { 'Set-Cookie': `ponto_session=${token}; HttpOnly; Path=/; SameSite=Lax; Max-Age=${12 * 3600}` });
    }

    if (pathname === '/api/logout' && req.method === 'POST') {
      if (me) {
        const cookie = req.headers.cookie || '';
        const match = cookie.match(/(?:^|;\s*)ponto_session=([a-f0-9]+)/);
        if (match) {
          const tokenHash = crypto.createHash('sha256').update(match[1]).digest('hex');
          db.sessions = db.sessions.filter(s => s.tokenHash !== tokenHash); save();
        }
      }
      return send(res, 200, { ok: true }, 'application/json; charset=utf-8',
        { 'Set-Cookie': 'ponto_session=; HttpOnly; Path=/; SameSite=Lax; Max-Age=0' });
    }

    /* bater ponto — hora do servidor, registro imutável */
    if (pathname === '/api/punch' && req.method === 'POST') {
      if (!requireAuth()) return;
      const now = new Date(); const today = partsInTz(now);
      let type = nextPunchType(me.id, today.date);
      if (!type) return send(res, 409, { error: 'Você já bateu os pontos de hoje.' });
      /* folga curta: 2ª batida pode encerrar o dia como saída (sem almoço) */
      const closeDay = body.closeDay === true;
      if (closeDay) {
        if (!canCloseDay(me, today.date))
          return send(res, 400, { error: 'Encerrar o dia sem almoço só vale na 2ª batida de um dia de folga (ex.: sábado curto).' });
        type = 'saida';
      }
      const photo = parsePunchPhoto(body.photo);
      if (photo.error) return send(res, 400, { error: photo.error });
      /* Portaria 671: o registro nunca é bloqueado por localização.
         Fora do raio, sem GPS ou sem configuração, registra e marca inconsistência. */
      const location = assessPunchLocation(companyLocation(), body.location);
      const punchId = id();
      const photoFile = `${punchId}.${photo.ext}`;
      fs.writeFileSync(path.join(PHOTOS_DIR, photoFile), photo.buffer, { mode: 0o600 });
      const punch = { id: punchId, userId: me.id, type, at: now.toISOString(), source: 'web',
        ...(closeDay ? { closedWithoutLunch: true } : {}),
        location,
        photo: { file: photoFile, mime: photo.mime, size: photo.buffer.length,
          sha256: crypto.createHash('sha256').update(photo.buffer).digest('hex') } };
      db.punches.push(punch);
      const where = location.distanceMeters !== null ? `a ${location.distanceMeters} m da empresa` : 'sem distância calculada';
      audit(me.id, 'punch', `${me.name} bateu ${PUNCH_LABELS[type]} às ${today.time} de ${today.date} (com foto, ${where})` +
        (closeDay ? ' — encerramento de folga curta, sem almoço' : '') +
        (location.inconsistency ? ` — INCONSISTÊNCIA: ${location.inconsistency}` : ''));
      saveNow();
      const warning = location.inconsistency === 'FORA_DA_EMPRESA'
        ? `Ponto registrado, mas marcado como fora da empresa (distância aproximada de ${location.distanceMeters} m, limite de ${location.radiusMeters} m). O gestor vai conferir.`
        : location.inconsistency === 'SEM_LOCALIZACAO'
        ? 'Ponto registrado, mas sem localização do celular. Ficou marcado para o gestor conferir; ative o GPS nas próximas batidas.'
        : location.inconsistency === 'LOCALIZACAO_NAO_CONFIGURADA'
        ? 'Ponto registrado. A localização da empresa ainda não foi configurada pelo gestor, então a batida ficou marcada para conferência.'
        : null;
      return send(res, 201, { punch: { type, label: PUNCH_LABELS[type], time: today.time.slice(0, 5), date: today.date,
          distanceMeters: location.distanceMeters, radiusMeters: location.radiusMeters,
          inconsistency: location.inconsistency }, warning,
        today: daySummary(me, today.date), nextPunch: nextPunchType(me.id, today.date),
        canCloseDay: canCloseDay(me, today.date) });
    }


    /* foto privada da batida: gestor vê todas; funcionário só as próprias */
    if (pathname === '/api/punch-photo' && req.method === 'GET') {
      if (!requireAuth()) return;
      const punch = db.punches.find(p => p.id === url.searchParams.get('id'));
      if (!punch || !punch.photo) return send(res, 404, { error: 'Foto não encontrada.' });
      if (me.role !== 'manager' && punch.userId !== me.id)
        return send(res, 403, { error: 'Você só pode ver as suas próprias fotos de ponto.' });
      const full = path.join(PHOTOS_DIR, path.basename(punch.photo.file));
      if (!fs.existsSync(full)) return send(res, 404, { error: 'Foto não encontrada.' });
      return send(res, 200, fs.readFileSync(full), punch.photo.mime, { 'Cache-Control': 'private, no-store' });
    }

    /* gestor: localização da empresa (raio de referência; fora dele vira inconsistência) */
    if (pathname === '/api/company-location' && req.method === 'GET') {
      if (!requireManager()) return;
      return send(res, 200, { companyLocation: companyLocation(), defaultRadiusMeters: DEFAULT_RADIUS_METERS });
    }
    if (pathname === '/api/company-location' && req.method === 'POST') {
      if (!requireManager()) return;
      const loc = normalizeCompanyLocation(body);
      if (loc.error) return send(res, 400, { error: loc.error });
      db.settings.companyLocation = { ...loc, updatedAt: nowIso(), updatedBy: me.id };
      audit(me.id, 'company-location', `${me.name} configurou a localização da empresa: ${loc.latitude}, ${loc.longitude}, raio de ${loc.radiusMeters} m`);
      saveNow();
      return send(res, 200, { companyLocation: companyLocation() });
    }

    /* gestor: funcionários */
    if (pathname === '/api/users' && req.method === 'GET') {
      if (!requireManager()) return;
      return send(res, 200, { users: db.users.map(publicUser) });
    }
    if (pathname === '/api/users' && req.method === 'POST') {
      if (!requireManager()) return;
      const name = String(body.name || '').trim(), email = cleanEmail(body.email), password = String(body.password || '');
      if (!name || !validEmail(email)) return send(res, 400, { error: 'Informe nome e e-mail válidos.' });
      if (password.length < 8) return send(res, 400, { error: 'A senha inicial precisa ter pelo menos 8 caracteres.' });
      if (db.users.some(u => u.email === email)) return send(res, 409, { error: 'Já existe funcionário com esse e-mail.' });
      const restDays = body.restDays === undefined ? [...DEFAULT_REST_DAYS] : normalizeRestDays(body.restDays);
      if (!restDays) return send(res, 400, { error: 'Na escala 5x2, defina exatamente 2 dias de folga diferentes.' });
      const workdays = [0,1,2,3,4,5,6].filter(d => !restDays.includes(d));
      const user = { id: id(), name, email, passwordHash: hashPassword(password),
        role: body.role === 'manager' ? 'manager' : 'employee', active: true,
        scheduleStart: /^\d{2}:\d{2}$/.test(body.scheduleStart || '') ? body.scheduleStart : DEFAULT_SCHEDULE.start,
        scheduleEnd: /^\d{2}:\d{2}$/.test(body.scheduleEnd || '') ? body.scheduleEnd : DEFAULT_SCHEDULE.end,
        restDays, workdays, createdAt: nowIso() };
      db.users.push(user); audit(me.id, 'user.create', `${me.name} cadastrou ${name} (${email}); horário ${user.scheduleStart}–${user.scheduleEnd} (almoço flexível de 2h), folgas: ${restDays.map(d => WEEKDAY_LABELS[d]).join(' e ')}`); saveNow();
      return send(res, 201, { user: publicUser(user) });
    }
    if (pathname === '/api/users/rest-days' && req.method === 'POST') {
      if (!requireManager()) return;
      const user = db.users.find(u => u.id === body.userId);
      if (!user) return send(res, 404, { error: 'Funcionário não encontrado.' });
      const restDays = normalizeRestDays(body.restDays);
      if (!restDays) return send(res, 400, { error: 'Na escala 5x2, defina exatamente 2 dias de folga diferentes.' });
      const before = restDaysOf(user).map(d => WEEKDAY_LABELS[d]).join(' e ');
      user.restDays = restDays;
      user.workdays = [0,1,2,3,4,5,6].filter(d => !restDays.includes(d));
      audit(me.id, 'user.rest-days', `${me.name} alterou as folgas de ${user.name}: ${before} -> ${restDays.map(d => WEEKDAY_LABELS[d]).join(' e ')}`);
      saveNow();
      return send(res, 200, { user: publicUser(user) });
    }
    if (pathname === '/api/users/toggle' && req.method === 'POST') {
      if (!requireManager()) return;
      const user = db.users.find(u => u.id === body.userId);
      if (!user) return send(res, 404, { error: 'Funcionário não encontrado.' });
      if (user.id === me.id) return send(res, 400, { error: 'Você não pode desativar a si mesmo.' });
      user.active = user.active === false ? true : false;
      audit(me.id, 'user.toggle', `${me.name} ${user.active ? 'ativou' : 'desativou'} ${user.name}`); saveNow();
      return send(res, 200, { user: publicUser(user) });
    }

    /* gestor: resumo do dia de toda a equipe */
    if (pathname === '/api/today' && req.method === 'GET') {
      if (!requireManager()) return;
      const today = partsInTz(new Date()).date;
      const rows = db.users.filter(u => u.active !== false).map(u => ({
        user: publicUser(u), ...daySummary(u, today, true), nextPunch: nextPunchType(u.id, today) }));
      return send(res, 200, { date: today, rows });
    }

    /* relatório mensal (gestor vê todos; funcionário vê o próprio) */
    if (pathname === '/api/report' && req.method === 'GET') {
      if (!requireAuth()) return;
      const month = /^\d{4}-\d{2}$/.test(url.searchParams.get('month') || '')
        ? url.searchParams.get('month') : partsInTz(new Date()).date.slice(0, 7);
      const targetId = url.searchParams.get('userId');
      let targets;
      if (me.role === 'manager') targets = targetId ? db.users.filter(u => u.id === targetId) : db.users;
      else targets = [me];
      if (!targets.length) return send(res, 404, { error: 'Funcionário não encontrado.' });
      return send(res, 200, { month, reports: targets.map(u => monthReport(u, month, me.role === 'manager')) });
    }

    /* exportação CSV (gestor) */
    if (pathname === '/api/export.csv' && req.method === 'GET') {
      if (!requireManager()) return;
      const month = /^\d{4}-\d{2}$/.test(url.searchParams.get('month') || '')
        ? url.searchParams.get('month') : partsInTz(new Date()).date.slice(0, 7);
      const csv = buildMonthCsv(month);
      audit(me.id, 'export.csv', `${me.name} exportou o CSV de ${month}`); save();
      return send(res, 200, csv, 'text/csv; charset=utf-8',
        { 'Content-Disposition': `attachment; filename="ponto-${month}.csv"` });
    }

    /* fechamento do ciclo no CRM (gestor): envio manual força o reenvio;
       o CRM é idempotente e protege ciclo já aprovado/enviado por lá */
    if (pathname === '/api/cycle-report/send' && req.method === 'POST') {
      if (!requireManager()) return;
      const month = String(body.month || '');
      if (!/^\d{4}-(0[1-9]|1[0-2])$/.test(month))
        return send(res, 400, { error: 'Informe o mês do ciclo no formato AAAA-MM.' });
      const result = await deliverCycleReport(month, { actorId: me.id, force: true });
      return send(res, 200, { ok: result.ok, status: result.status, cycle: result.cycle,
        duplicate: !!result.duplicate, notConfigured: !!result.notConfigured,
        error: result.error || null, delivery: result.delivery || null });
    }
    if (pathname === '/api/cycle-report/status' && req.method === 'GET') {
      if (!requireManager()) return;
      return send(res, 200, { configured: integrationConfigured(),
        deliveries: db.crmDeliveries.slice(-36).reverse() });
    }

    /* correção com justificativa — nunca apaga nem edita a batida original */
    if (pathname === '/api/corrections' && req.method === 'POST') {
      if (!requireManager()) return;
      const punch = db.punches.find(p => p.id === body.punchId);
      if (!punch) return send(res, 404, { error: 'Batida não encontrada.' });
      const justification = String(body.justification || '').trim();
      if (justification.length < 5) return send(res, 400, { error: 'A correção exige justificativa.' });
      const correctedAt = new Date(body.correctedAt || '');
      if (isNaN(correctedAt)) return send(res, 400, { error: 'Informe a data/hora corrigida válida.' });
      const owner = db.users.find(u => u.id === punch.userId);
      const correction = { id: id(), punchId: punch.id, userId: punch.userId, correctedAt: correctedAt.toISOString(),
        justification, byId: me.id, byName: me.name, createdAt: nowIso() };
      db.corrections.push(correction);
      audit(me.id, 'correction',
        `${me.name} corrigiu ${PUNCH_LABELS[punch.type]} de ${owner ? owner.name : '?'}: ${punch.at} -> ${correction.correctedAt}. Motivo: ${justification}`);
      saveNow();
      return send(res, 201, { correction });
    }
    if (pathname === '/api/audit' && req.method === 'GET') {
      if (!requireManager()) return;
      return send(res, 200, { audit: db.audit.slice(-200).reverse(), corrections: db.corrections.slice(-100).reverse() });
    }

    /* imutabilidade: não existe editar/apagar batida */
    if (pathname.startsWith('/api/punches') || pathname.startsWith('/api/punch/')) {
      return send(res, 405, { error: 'Batida de ponto não pode ser editada nem apagada. Use correção com justificativa.' });
    }
    return send(res, 404, { error: 'Rota não encontrada.' });
  } catch (err) {
    console.error(err);
    return send(res, 500, { error: 'Erro interno. Tente de novo.' });
  }
});

if (require.main === module) {
  server.listen(PORT, () => console.log(`Ponto SS Capital Prime rodando em http://localhost:${PORT}`));
  /* fecha o ciclo do mês anterior ao subir e confere de hora em hora,
     sem travar o servidor (falha tenta de novo na próxima conferência) */
  checkPreviousCycleDelivery();
  setInterval(checkPreviousCycleDelivery, 60 * 60 * 1000).unref();
}
module.exports = { server, PUNCH_TYPES, PUNCH_LABELS, WEEKDAY_LABELS, fmtMinutes, fmtSignedMinutes, partsInTz, weeklyLimitMinutes, normalizeRestDays, parsePunchPhoto, MAX_PHOTO_BYTES, distanceMeters, normalizeCompanyLocation, parsePunchLocation, assessPunchLocation, INCONSISTENCY_LABELS, DEFAULT_RADIUS_METERS, DEFAULT_SCHEDULE, LUNCH_MINUTES, lunchAssessment, expectedWorkMinutes, compensationForDay, compensationTotals, buildMonthCsv, buildCycleReportPayload, deliverCycleReport, getDb: () => db };

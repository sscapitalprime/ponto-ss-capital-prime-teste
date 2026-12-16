'use strict';
/* Ponto Eletrônico SS Capital Prime — Node puro, zero dependências.
   Registro de ponto imutável: batidas nunca são editadas nem apagadas.
   Correção = novo registro com justificativa + trilha de auditoria. */
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const PORT = Number(process.env.PORT || 3210);
const DATA_DIR = process.env.PONTO_DATA_DIR || path.join(__dirname, 'data');
const DB_FILE = path.join(DATA_DIR, 'db.json');
const PUBLIC_DIR = path.join(__dirname, 'public');
const SETUP_TOKEN = process.env.PONTO_SETUP_TOKEN || '';
const TZ = 'America/Belem';
const PUNCH_TYPES = ['entrada', 'saida_almoco', 'volta_almoco', 'saida'];
const PUNCH_LABELS = { entrada: 'Entrada', saida_almoco: 'Saída para o almoço', volta_almoco: 'Volta do almoço', saida: 'Saída' };
const TOLERANCE_MIN = 5; // tolerância de atraso na entrada (minutos)

fs.mkdirSync(DATA_DIR, { recursive: true });

function emptyDb() { return { users: [], punches: [], corrections: [], sessions: [], audit: [] }; }
let db;
try { db = JSON.parse(fs.readFileSync(DB_FILE, 'utf8')); } catch { db = emptyDb(); }
for (const k of Object.keys(emptyDb())) if (!Array.isArray(db[k])) db[k] = [];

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
  return { id: u.id, name: u.name, email: u.email, role: u.role, active: u.active !== false,
    scheduleStart: u.scheduleStart || '08:00', scheduleEnd: u.scheduleEnd || '18:00',
    workdays: u.workdays || [1, 2, 3, 4, 5] };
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
  return PUNCH_TYPES.find(t => !done.includes(t)) || null;
}

function daySummary(user, dateStr) {
  const punches = punchesOf(user.id, dateStr);
  const byType = {};
  for (const p of punches) byType[p.type] = p;
  let worked = 0;
  if (byType.entrada && byType.saida_almoco) worked += (new Date(byType.saida_almoco.at) - new Date(byType.entrada.at)) / 60000;
  if (byType.volta_almoco && byType.saida) worked += (new Date(byType.saida.at) - new Date(byType.volta_almoco.at)) / 60000;
  if (!byType.saida_almoco && byType.entrada && byType.saida) worked = (new Date(byType.saida.at) - new Date(byType.entrada.at)) / 60000;
  let late = 0;
  if (byType.entrada) {
    const diff = partsInTz(new Date(byType.entrada.at)).minutes - minutesOf(user.scheduleStart);
    if (diff > TOLERANCE_MIN) late = diff;
  }
  return { date: dateStr, punches: punches.map(p => ({ id: p.id, type: p.type, label: PUNCH_LABELS[p.type],
      time: partsInTz(new Date(p.at)).time.slice(0, 5), at: p.at, corrected: !!p.corrected })),
    workedMinutes: Math.round(worked), worked: fmtMinutes(worked), lateMinutes: late };
}

function monthReport(user, month) { // month = 'YYYY-MM'
  const [y, m] = month.split('-').map(Number);
  const daysInMonth = new Date(Date.UTC(y, m, 0)).getUTCDate();
  const today = partsInTz(new Date()).date;
  const days = []; let totalWorked = 0, totalLate = 0, absences = 0, presentDays = 0;
  for (let d = 1; d <= daysInMonth; d++) {
    const dateStr = `${month}-${String(d).padStart(2, '0')}`;
    const weekday = new Date(Date.UTC(y, m - 1, d)).getUTCDay();
    const isWorkday = (user.workdays || [1, 2, 3, 4, 5]).includes(weekday);
    const summary = daySummary(user, dateStr);
    const hasPunch = summary.punches.length > 0;
    const absent = isWorkday && !hasPunch && dateStr < today;
    if (hasPunch) presentDays++;
    if (absent) absences++;
    totalWorked += summary.workedMinutes; totalLate += summary.lateMinutes;
    days.push({ ...summary, weekday, isWorkday, absent });
  }
  return { user: publicUser(user), month, days, totals: { workedMinutes: totalWorked, worked: fmtMinutes(totalWorked),
    lateMinutes: totalLate, absences, presentDays } };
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

/* ---- HTTP ---- */
function send(res, status, body, type = 'application/json; charset=utf-8', extra = {}) {
  const data = type.startsWith('application/json') ? JSON.stringify(body) : body;
  res.writeHead(status, { 'Content-Type': type, 'X-Content-Type-Options': 'nosniff',
    'X-Frame-Options': 'DENY', 'Referrer-Policy': 'no-referrer', 'Cache-Control': 'no-store', ...extra });
  res.end(data);
}
function readBody(req) {
  return new Promise((resolve, reject) => {
    let size = 0; const chunks = [];
    req.on('data', c => { size += c.length; if (size > 64 * 1024) { reject(new Error('grande')); req.destroy(); } else chunks.push(c); });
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
      if (me) {
        out.today = daySummary(me, today.date);
        out.nextPunch = nextPunchType(me.id, today.date);
        out.nextPunchLabel = out.nextPunch ? PUNCH_LABELS[out.nextPunch] : null;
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
        scheduleStart: '08:00', scheduleEnd: '18:00', workdays: [1, 2, 3, 4, 5], createdAt: nowIso() };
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
      const type = nextPunchType(me.id, today.date);
      if (!type) return send(res, 409, { error: 'Você já bateu os 4 pontos de hoje.' });
      const punch = { id: id(), userId: me.id, type, at: now.toISOString(), source: 'web' };
      db.punches.push(punch);
      audit(me.id, 'punch', `${me.name} bateu ${PUNCH_LABELS[type]} às ${today.time} de ${today.date}`);
      saveNow();
      return send(res, 201, { punch: { type, label: PUNCH_LABELS[type], time: today.time.slice(0, 5), date: today.date },
        today: daySummary(me, today.date), nextPunch: nextPunchType(me.id, today.date) });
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
      const workdays = Array.isArray(body.workdays) ? body.workdays.filter(d => d >= 0 && d <= 6) : [1, 2, 3, 4, 5];
      const user = { id: id(), name, email, passwordHash: hashPassword(password),
        role: body.role === 'manager' ? 'manager' : 'employee', active: true,
        scheduleStart: /^\d{2}:\d{2}$/.test(body.scheduleStart || '') ? body.scheduleStart : '08:00',
        scheduleEnd: /^\d{2}:\d{2}$/.test(body.scheduleEnd || '') ? body.scheduleEnd : '18:00',
        workdays: workdays.length ? workdays : [1, 2, 3, 4, 5], createdAt: nowIso() };
      db.users.push(user); audit(me.id, 'user.create', `${me.name} cadastrou ${name} (${email})`); saveNow();
      return send(res, 201, { user: publicUser(user) });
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
        user: publicUser(u), ...daySummary(u, today), nextPunch: nextPunchType(u.id, today) }));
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
      return send(res, 200, { month, reports: targets.map(u => monthReport(u, month)) });
    }

    /* exportação CSV (gestor) */
    if (pathname === '/api/export.csv' && req.method === 'GET') {
      if (!requireManager()) return;
      const month = /^\d{4}-\d{2}$/.test(url.searchParams.get('month') || '')
        ? url.searchParams.get('month') : partsInTz(new Date()).date.slice(0, 7);
      const lines = ['funcionario;email;data;entrada;saida_almoco;volta_almoco;saida;horas_trabalhadas;atraso_min;falta'];
      for (const user of db.users) {
        const report = monthReport(user, month);
        for (const day of report.days) {
          if (!day.isWorkday && !day.punches.length) continue;
          const t = type => { const p = day.punches.find(x => x.type === type); return p ? p.time : ''; };
          lines.push([user.name, user.email, day.date, t('entrada'), t('saida_almoco'), t('volta_almoco'), t('saida'),
            day.worked, day.lateMinutes, day.absent ? 'SIM' : ''].join(';'));
        }
      }
      audit(me.id, 'export.csv', `${me.name} exportou o CSV de ${month}`); save();
      return send(res, 200, '\uFEFF' + lines.join('\r\n'), 'text/csv; charset=utf-8',
        { 'Content-Disposition': `attachment; filename="ponto-${month}.csv"` });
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
}
module.exports = { server, PUNCH_TYPES, PUNCH_LABELS, fmtMinutes, partsInTz };

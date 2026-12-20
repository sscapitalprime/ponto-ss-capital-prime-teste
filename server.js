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
const PHOTOS_DIR = path.join(DATA_DIR, 'photos');
const MAX_PHOTO_BYTES = 1024 * 1024; // foto reduzida no celular (máx. ~640px)
const PUBLIC_DIR = path.join(__dirname, 'public');
const SETUP_TOKEN = process.env.PONTO_SETUP_TOKEN || '';
const TZ = 'America/Belem';
const PUNCH_TYPES = ['entrada', 'saida_almoco', 'volta_almoco', 'saida'];
const PUNCH_LABELS = { entrada: 'Entrada', saida_almoco: 'Saída para o almoço', volta_almoco: 'Volta do almoço', saida: 'Saída' };
const TOLERANCE_MIN = 5; // tolerância de atraso na entrada (minutos)
const WEEKDAY_LABELS = ['domingo', 'segunda-feira', 'terça-feira', 'quarta-feira', 'quinta-feira', 'sexta-feira', 'sábado'];
const DEFAULT_REST_DAYS = [0, 6]; // escala 5x2: dois dias de repouso por semana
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
   conector só sobe texto UTF-8, igual à logo). Ícones gerados do símbolo SS
   de public/logo.png sobre o azul-marinho --bg (#060f1e) do CSS. Para trocar
   os ícones, regenere os blocos base64 abaixo e suba a PWA_VERSION: a versão
   nova descarta o cache antigo no aparelho, sem prender versão velha. */
const PWA_VERSION = 'v1';
const PWA_THEME_COLOR = '#060f1e';
const PWA_ICONS = {
  '/icons/icon-192.png': Buffer.from(
    'iVBORw0KGgoAAAANSUhEUgAAAMAAAADACAMAAABlApw1AAADAFBMVEX+/db//cj//73++rf69cj079D687H677P/+qf/9aH98qH5' +
    '8K398Jz67aX27aj97JL755L75Yz84pv45prx4qf85ob744T84n/84H3434D723n62W/51W3702Px2Jbi1rH213P10m33z2f4zFr3' +
    'x1v3xVD1wlP1wUzyvUz0uEfoyIrrwGbut1HvtkPay6TUw5Tat3PCt5vusUborEzsrDvqqDXnpDfooy/jnTLlnSnWr2nVplvhnDPU' +
    'nk+3qY7DqHC1n3TgmTDflivXlTfXkC7YjibQjDHPiCrOgyLBl1TCj0ewl2yxj1vIhCzGgSi9hkGwhUfHfyLEfibDeiC+eii9dyOy' +
    'f0CxeTa8dB+4cyO6cRyycCWzbBmtayCuZRObkn+ZiGuef1GIf2uec0GebDaFclJzcm2jZSGYZjGfXxiWXSSGZTyGXjdzYk5jYmKa' +
    'WRWWWRmUWBmUVhaTVRWRVBaTUQ+GVyyJUx6NUBOIThVyVjlzUDBaU0qISw+CSxWGRw17SBZ4RBJtSStzQxd1QhJ0QhR0QhJ1QhFy' +
    'QhZ2QRByQRNwQBNwPRBoOBFcQStdNxpaMxRIRkZEPDhLNSc3NDdZLRBPLhNLLRhMLBJKKhNGLBtFKRU4LCgpLDVFJRM9JBQ5JRg3' +
    'IRczIxwyIBcxHRYrIyIuHxgtHhcpHRkpHBkmHBklGxknFhggHiQhGhohGRkgGRkfGRogGBkfGBsfGBkeGBogFxkeFxweFxoeFxkg' +
    'FBkaIC4XGCAcFxoYFxwbFhoVFh0YFRoWFRsTFRwQFR8WFBsUFBwUFBsTFBwTFBsSFB0SFBwSFBsOFCAWExsSExwRExwQEx0PEx0P' +
    'Eh8PEh0OEh0PEhwMEyANEx0MEh0LEh0KEyEKEiAJEiEJEiAJEh8IEiIWEBsNER0KER4LER0KEB4JER8JER4JEB4IESMIESAIER8I' +
    'ER4IEB8IEB4HECEHEB8GEB8HEB4PDxwHDx8HDx4HDx0GDyIGDx4GDx0ZDRkTDRoPDhsMDhwKDh0IDhyYK7vyAAAWg0lEQVR42u2a' +
    'CTzV+d7HLRMmEmOZ7LIvKXEyxpotazK2QhGOLUKcjH2baqY4xKFpsSTbhE4qylVIKnSmLJdCy71R6eF2ruf0nPv8rD3f/9Gdq4am' +
    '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', 'base64'),
  '/icons/icon-512.png': Buffer.from(
    'iVBORw0KGgoAAAANSUhEUgAAAgAAAAIACAMAAADDpiTIAAADAFBMVEX+/ff+/eD//cf8+Mr29Of69dD89sH6873+963687D98rH6' +
    '8rH68q/58rT78qv68az17tDu6dn576z36qz775v765r755b35Zz76Iz85Y/65Y765Y355Y765Yr65Iv744H544rt3a353oL63nT5' +
    '2nH31nXyz37Zzrnly4v512v41Wz31Wr41Gr40WH10GT1yFj0w1P1wk/1wU/1wU3zwEzxu0rvtUXuskPurzzmvG/rs0rsrj/Ru43P' +
    'sHfqqTjmojTXplnfnjrinDHhnDLhmzLhmzHhmjHemjXknS3gmC7flCfYkzDZjSXUiyrShyPIoGGzn33DkEiqj2jJhCnGgSevhU3H' +
    'gCfFgCjFgCfIgCPGfiPDfifBeiOqe0S8dSC4cyK7cBe4cBy3cSO2bx+qcTC0ahWuah6jaCmmZhylYhidYSCeXRmcWRaWXiSUVxiT' +
    'VheWVReTVRiTVRaTVRWMZ0BxaF2RVxx3WDmSVBaQVBaRUheSUhKOURV7UiqMThOJShKDSxaCRhF6SRp5RRR2QxN6Qw90RBZ0QhR0' +
    'QhJ0QhB0QRJyQxhfRzN1PxNtPhNxOBJpOBJlOBNZOR9fMhJUMRZaKxJPLRNOLhNOLRNOLRJOLRFOKhJMLRNNLRFLKBM+Mi0/KBdA' +
    'JRU8JRU3JRo8IhY1IRYxIBcrIR04HhYwHhYvHxgvHxYvHhYuHhcnHRoxGBYmGRkiGhoiFxkgGhsgGRsgGRkgFhkfGRkfGBofGBkf' +
    'FhobGyEcGBseFxweFxoeFxkbFxseFhodFhwdFhoeFhkaFhsWFh0ZFRsVFRwTFRsSFR0YFBsUFBwUFBsTFB4TFBwTFBsSFB4SFBwS' +
    'FBsPFB8YExsUEx0UExsREx4SExwOEx4OEx0NEx0PExwLEx4XERsSEh0QER0PEh0PER4MEh4NEh0MEh0LEh0MER4MER0JEiAJER8K' +
    'ER0IER8JEB4IEB4HESAHEB8HEB4UDxwLDx4IDx4HDx8HDx4HDx0GDx8GDx4GDx0aDRkQDhsLDhwIDh24zgLPAAB45ElEQVR42u29' +
    'CUDO+fY/rlAMxbQaRAtJ02YQUXlkmEnyeEqX0SZS0jZDlmhV7pik0mJ+vvxLJGZMm5kQSXTbteimfVI92rfbNt35qPzPeX+ejNnu' +
    'ncHMxbxftEj1ofM66/u8zxnDUPylMYb+CCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgB' +
    'KCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgB' +
    'KCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgB' +
    'KCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKCgBKAHoj4ASgIISgIISgIISgIISgIIS' +
    'gIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIIS' +
    'gIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIIS' +
    'gIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgIISgOK1JsDgYE9P' +
    'Z9vP0NnZ81IfMzDQD89pb//ZYzr/RQnwP0JPTzdIvrP21/6+o6oN/76n54WfA9+mtIo/+NO/eExet/b318KDOts7u3t6KQH+FKVn' +
    'vuspbWsXSOHRzZs3o6IC9/6AwMCoqKibN7NGHgu+AFT1+VjQw69oa2PfHSnFx/zoOaMPKnzy5OlXdLbV9lAC/KHoLi3MasV3Wm6i' +
    'ODbMmzfv7benjhcSEhIeKzJ27FgRMbGxolOnwoc3bDDZuzfqZj/5sv6K2t/Hgs6Kwop+5vGTVhA8PEYXvuHUqVPHCr8l+tYEcVmE' +
    '5CQFAHxcF58EZCgcIV9ZCoRr76YE+COsPph0ZuDxCBEJCASkLjRWZIKUrNxsRaX5GgB19QWLFmgt1NLUUFVUfEdWQVIBxQPSeTgC' +
    'atr1G21BD+r9kyd9FwPJY8YDJohKvaM4X11z8eLF+vorVhgCjE03bzTdxONw9PRUVAgXdAkRskdYW9DW2UMJ8HLQ29vW2dHFunsQ' +
    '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' +
    '/td7X91sJtvPr2r/UUj7+N///jfyYnjk8eOBkWG8Qfyo9H5FVWlpVn5uTl5VM4Qvra3EuPT2DjKUAM+PBiBA/f28guLM29ewvw/7' +
    '/ePIOW/sueiTp06d+vxEUIC/3xFfrwMfOzk5Ojq5H/Dw9TsSFH7m//v885OR5y7EXo6NS0q6lnYjLS3/QUF+eXldcwNElSD9ht+6' +
    'hoTdHTnYCxgcHOx9eozfWYuVzs62zub2dpB9RX1dXeW9nLqKhuZ25s3C/9ACNDc11VTmFReUZ6fdvp2Rgn7gWlIiNnoAAc4gA06G' +
    'nQgKCgg4esTHy8Pbx+/IEf+A4DDwDSdPnoo+Fwvyj/3qSsZt7AfJLy4vLs5t6OloqKhoaG/vfWn9mMiIVnAnrQPfNT9iOpnubkqA' +
    'l4aOpupKcgO8IDMd4wCMAq7FowmIORcdeQqPfT8PjwgjO/iOfnYU97CdCB/tCroQd/lyfHzilbSU67euZ2SUF+dWNNQ2NTU1Q+j/' +
    'pgnpDSXAYFNT1f1iwY3/zKTk62nAgpSkr74C3b4QTSgAqn7mZBjagaATGJuFf37m5Bn4q3MX8J7A5aS06xA6pHz99XUkQAmgvoYK' +
    '/7VxAU011TWV7OCP8uJ00P+kNHQDSXFfkGsA586dJd3Ap86c+RwbQ8+cwt+kJTAmFjsBEpPIHUHsDE/OKC+/V1BXV1zXREX62liA' +
    '3kdVzU337+fmluTdK05Puk0afAHJcZe/usxS4Ny5aDADpwjQI5yMjI65cOECJgrxKclp7KVhcALJ6eXFRfdKKouoBXidYoDOqqam' +
    '0rq6oqKinPLU5GspGSxSriVexkgQgDdCIs8IGICuPwZtPxiIr+JIM2hKCrksmnK7uCA3N6+kJLeiZoDK9LUhAAUlAAUlAAUlAAUl' +
    'AAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUl' +
    'AAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlAAUlACUA/RFQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQ' +
    'AlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQ' +
    'AlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQ' +
    'AlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQAlBQ' +
    'AlBQAlAC0B8BJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAF' +
    'JQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQAFJQDFq4r/H9bvQT0dV87tAAAAAElFTkSuQmCC', 'base64'),
  '/icons/icon-maskable-512.png': Buffer.from(
    'iVBORw0KGgoAAAANSUhEUgAAAgAAAAIACAMAAADDpiTIAAADAFBMVEX+/vD+/df//cP9+Mj28+b69cz79Lz+96v787D88rH68rD6' +
    '8q/58rL68qz58a778KT37sT67qb4563s5Mj77Zj76ZX65pP34ZT86Ir+5Yn65Y765Y365Yv45Yr65Ir74ob74Hj44YH62nr52G/5' +
    '12v41Wz402z40mP3zFz2xVHv2Z3i2L3dy6Py0nLwyW3wxF71wk/zwVLyv1P0wEryvUnwuEfus0PusD7ou2TssEPqqz7sqjbbunrZ' +
    'rmLFuJvBrIXnpDbinTPRolvan0Pjni/hmzHgmjDgmC3ekyfUlTnXkC7XjCbRiivPhiXNgR7Dm17BjEapmoGmiWHHginGgSfHgCXF' +
    'gCjFgCfFgCargk7FfybDfifCeiK6eSyce1G8dB64cyG3cSK5bxi1cSOzbRutbyqgcT2waBWpZxydZS2hYx2iXhWZXRyYWBaPaT6O' +
    'Wy1zZVeUVxeTVhaBVy6TVReTVRaTVRWGVSSSVBaRUhOOURZ4Ui+MThGFTBeESBB7SBh6RRN4QxN0RBdzQhV1QhJ0QhJzQhJ0QhF0' +
    'QRJ0PhJoRylpPxxsOxJjOhllNhFkMRFbMxVaLRJIPjhGMiVLLhhOLRJLLRRNLBJCLBxNKBNDJxY9JhY5JRk9IhU1IhY/HBQ0HRYv' +
    'JSIxIBYuIBgwHxYuHxcwHhYuHhcuGRcmISMnHBklGxkiGhoiGRkgGRsgGRkfGRkhGBkfGBsfGBkhFxkkExgaGyMdGBseFxweFxoe' +
    'FxkdFxoZFxweFhweFhodFhoeFhkaFhsVFh0YFRsTFRwRFR0XFBsUFBwUFBsTFB4TFBwTFBsSFB4SFBwSFBsPFB8YExsUExsTExwS' +
    'Ex4RExwQEx0PEx8OEx0NEyANEx0PExwLEx8XERsSEh0PEh0PER4NEh0OEhwOER4LEh8MEh0LEh0LER4JEiAJER8KER4KER0IER8I' +
    'ER4JEB4IEB8IEB4HER8HEB8HEB4GEB8PDxwIDx4HDx8HDx4HDx0GDx8GDx4GDx0ZDRkPDhsLDhwIDh0ygbT1AABMv0lEQVR42u29' +
    'CTzVefv/H+q0WSJqhsaaNUwzJS1HQlGWzrFMfS0hSSRri30rdUfIUlOplBZJijIyJ03mRBKZUqfwL/KVLOOWL3fGfX9yjv/1/hw1' +
    '09zNTGbu39x139drMJI+PM71fF/Le7neYyjUf7XG4EuAAKAQABQCgEIAUAgACgFAIQAoBACFAKAQABQCgEIAUAgACgFAIQAoBACF' +
    'AKAQABQCgEIAUAgACgFAIQAoBACFAKAQABQCgEIAUAgACgFAIQAoBACFAKAQABQCgEIAUAgACgFAIQAoBACFAKAQABQCgEIAUAgA' +
    'CgFAIQAoBACFAKAQABQCgEIAUAgACgFAIQAoBACFAKAQABQCgEIAUAgACgFAIQAoBACFAKAQABQCgEIAUAgACgFAIQAoBACFAKAQ' +
    'ABQCgEIAUAgACgFAIQAoBACFAKAQABQCgEIAUAgAAoAvAQKAQgBQCAAKAUAhACgEAIUAoBAAFAKAQgBQCAAKAUAhACgEAIUAoBAA' +
    'FAKAQgBQCAAKAUAhACgEAIUAoBAAFAKAQgBQCAAKAUAhACgEAIUAoBAAFAKAQgBQCAAKAUAhACgEAIUAoBAAFAKAQgBQCAAKAUAh' +
    'ACgEAIUAoBAAFAKAQgBQCAAKAUAhACgEAIUAoBAAFAKAQgBQCAAKAUAhACgEAIUAoBAAFAKAQgBQCAAKAUAhACgEAIUAoBAAFAKA' +
    'QgBQCAAKAUAhACgEAIUAoBAAFAKAQgBQCAAKAUAhAAgAvgQIAAoBQCEAKAQAhQCgEAAUAoBCAFAIAAoBQCEAKAQAhQCgEAAUAvA+' +
    'qa+vuwPU3dlBDb7+Ynef8MvdfaN92vPOjoaGp31U/xtf7u7opH/I875BBOB9Ehjm9ecdly9fPksE/2+gqJcvR77c0f2uT3va8JqX' +
    'fzSMPIx+3vDAyx8R6ejo60MA3gfbNzwR0HbPTg+0tV28ePGsEenq6i5ebGxrGxiYfvYO/b0D3d2/4QvgaS8AmuHLZ9MD6afpztLV' +
    'Aenq0k9bbEseF5ieffnvI1h1d/chAP9Gv99BXv6mbDDW4llTxomJMcZLyX70kbKa2kxNrdnaWtpaGhp6qmA/AAHsdpkM4P/r7uj7' +
    'pafBh5eX08nDpoqJiY6X+lh5pqa29jzDRUstLCwtrVesMDM1NWIymeR5dsDVAPlnvSQmIAB/qgYHBga7Gu48gU/PBtrOmioiIsqY' +
    'KPXRR7JSsrLTp6uoqOrp6amra2obLlm6fPlyK6svrM3M5uvp6gIG2QNvfeJfW263/p1qSB95mtQ0FRUVZSXyJP1PDQw+/3zhwhVW' +
    'Lm5ubh4biDzXsBfM1wOubMEb3Ce+her5GwLwZ2lA0N56/84tPr8pPXAxMddESWlp6YnjpXWYLEdHn4AQogAvR5bp/E8/W2gOY9fK' +
    '5gs3FxcXazOmLm20lp8/suH6Xf7X6bazxoqIMSZIAEayUuRpbC/h0wJ8vBzZpmZm1m6e69zc3d3cXVzcVtrYWC74VElGhzzw7OWu' +
    'fgTgz5Kg6datOv4QWH/sGDGGhLSEpOQExhRdW6/EQ0ePHc/7tvLu3bvf5uXmZqbF+DiaGplZ2ljb21uvWuXg4ubhYb/CSIeVT73h' +
    's7sbBvjE+mNEGNLSkpKS48dL67K8YvYeOpabe7H8btnFvOPHjqXFBHixWWznDZ7ua53hedYWy5ZZLF1iOFtDVY4xK6PjLVGgv7d3' +
    'sL93cLC3v7+3n+qFaDGIAPzx8d965/rj3AxifRGGpLTkpEmSE0RljP2TD+XebYe8/affejf3WHIIm2UGLsB+9erVqxzs7Z1cPFaE' +
    'N/2kVKT67giG022njoHBLy45mTxtFitg76Hcuh/e/MF1xcf2Rvk4stes9XRfZW9laWG+zHzhPIPZc+YaqDFzqfY3vrmnp6vrWX1b' +
    'fVtbV1tjS31jfVtXV3t7V/sgAvBHVX+VW5y4eOqYMcT6k8H8kqIytpv3Hv+mlYw5okEQ/Ul/D2SIZ5K3eLHMbFwcVhM52TtYmiX/' +
    '1Awd1Mt0W3AlYmLjGOITJCVEZVghabn3nz8nI1j4OBjJvbSH77l2LC3ClbXCxcnGctmyZSYLDefNmT179qcEgC46Oemk4Fv7qa6W' +
    'NlBjW1s9QFDfCGojHJAvtnUhAH9A/U0lxfts6cEvMXnSZBiwExnGAduPQALf3vNPwwtMBx9PEucNRgMEnFZZ25ivOUbcsVCdd6jL' +
    '8LhxDAYBQEKSwTD22XHm/8DW/5wsEp6oh8f3xjiaWlpZWZDxv2Au2P8zfQJAG8Gvl1i4HQzd8oDH4z14wGupr2+ur39APq+n1djS' +
    '1dPY39/1bBAB+D26XTcUOGvMOLAVMf/kyRKisxxDMhqoH036cwZ6+6jhgwHrHc2+cLZfbWNtZWnmc+31dz9qfQmPExMXExMHAhiS' +
    '8LSogx2/9jSKupUZF+JottzCfMm8efMIAJ/OVGUe72kD4zc2tjS21bc0N7bwamura6prq6tr4ZPampqbtdXN9S2t9Q/qH7a1NHd1' +
    'dbW1DVKDCMBo6/4GQfbiMSKSEhNp60+eLCmq6+WTTVG/moI/b6f4iRt92NZf2FtbWZibbRf0v3b/l23J4xjjGJMY4mISoro+UZdh' +
    'IP/a03raBRd2hG5mGS5dOG8emH+2loaGms6R7octjWSAP2x+WN/8ACxfUVFbceNm7c3aCvisFt5qawkV1bzm+raWxmdtLV1tjwYR' +
    'gFGp4fuXgVNFJkkLB//kCRMkRY3Xe12mOn/rH3a1U9mbAhxNbCwtly1ZkfaKl24qfdYY8CWTyehnTBYXXeyT2Ek9/605iNbW4X2h' +
    'ESxtQxIA5mipqWuoqWYOPiCRvhmszONV3wSL11TVVL2pioqaGiCg+jYPfEFLS8uz9zAdeK8BaBBctx3DkIW8n5h/0mRZOVHjNa4v' +
    'mtrfZcaYaokIcFyw3MTCbM3xAdrDP39IBY4Vg1QCAokEgyEB4399ItXe+w6FSDuVHxLlqmEAAGhrqAMAepmCWxDmH8AYr71RceN2' +
    'xU1i8Tp4ryH6CQU0AuAJeE2QKTS+JW9BAH5Jj6jsWSLTPpGbLCE1ecIkcQnZT2SZPq6CuvsD7/Kvwa6JIY4LLCwXbuLTwff57eHA' +
    'MQzam4iLAwKSDJ31iS8bOql3e1pzUJirKpQAmupAgDIAUFF7kwR8cPgVNRVVQrPXVHC55fBWWVlTQb5GQ1H7Xe3Nm0BBM8kVn/V2' +
    'vVeTA+8vAIMNVPpUxieK8vKycrKyctNk5RTldDZ73aGevOvr10clh7MWWCxMEkaAhmHbMZISI7kE8QIMx0Tq1rvO5/W28KN8XZW1' +
    'tYj/V56hkym4fgOSvboKetRXfFfOLeEWFpVwis6D8gsKgIPy8vKqmroa8g11Qj9ApgfqWxpbehGA31YH+OvxyjPkFRRmzJihCFL4' +
    'ZLxdyNm3lWu/GAaGk0NMF67IpHqgPuyg3rQ/pBMxl198/67P6rxXwo/x9VImw19ZRU7nYFtlbQXt4uE/GPRF5wsKCopGdKWoqOB8' +
    'QdH5ohJuVWWVMDeoAQJ4D5qbG6FufIoAvJP9JZSVFAAAeVoKih/phmRQ3aN5SKsgNYC5phg8QMt1KnCMpORr+0+aJDHF6xjV886P' +
    '6uJd576MiLL7SF1ZUV5RVidVUE7cOxi/qqSEU3CRw+GUlZVxOAUFQhDI50VFFwsK8zlV5ZU15HtJJlB9j0cQ6EIAfsP/36HSx8oq' +
    'q6jIz5CXBw+gpKysrP6RXdL9zlE+qDOZvWmgb5C6LggcIyX7yv6TxCXlxjP3vlM2ORIB2pqbbvRRAVuMZRWBRVnpZADgO25ROfc8' +
    'mP4Kp4hDj/uighFx4E8FVzi0ivK5UBCQQPBdNQkEzS0t9V2dvQjArw3dgeypUmpgdRWAQFlZTU1dXX2mashRQeso5xGp+5v2UH+l' +
    'Ov43eypDXmoCIWDShAnSsvJKUo7HW9/5af1djY2dT9ufVvoE6MgpKkA2su/F1ZqrBecvFgjHOj3sC36iV38Cv8ApOM8p4VYQL1Bx' +
    'AwAg9WN9W29/PwLwS2p/dHbWxJlgdjV4n6lOS1PNKKmyVTDamWTqay4kDX23F4vISklLSYP9pWXlIKeYNj3mbuu7j8JnbfVdze03' +
    'Hp/085ciIWD6Pt4FLvH6nDKhqenRX1RUWEgnAZzCIuIXwBHA5yDICLhcyAihMCA+gEcSga4uBOCX5t4eCYxF1Ei5paGhQWyvqaWt' +
    'PUeTfWgUMft1MKEGBa13IAGQlhVKSg7ySXkFWWbaD6N42rPGlubG5qqL9/ZFs6QUFeWk99Xlw8gv4witT7v6K/l5587kCXXuPG33' +
    'iyNegJDCKa2ERKAO6sOa6tbGxrZnbe0IwNtn3hqoQBFVDeHAnwnGJ/Ovs+fMdDxO/Q6v2U/13GoiAUCWFJPyUFOA+RVVPmJmjuJp' +
    'XS3Pnjyov11XdrEuOUZX7hM5mYym/LKCiyODv7DwHLH6mVMnck6cOJEDH3KAhMLCwtfx4ApBoIhTUwMMkFniB5AItNX3IwBvU1Nr' +
    '9lQ5TWJ9jVfWB/vP0/Iqpn7XK9Z5nW8r8omCHLj+GQpQVCgoKatpKBkdp945AvQ3Pmtt4vFq6sqvcb9OcB0vJy2dXJcPGX8R7frP' +
    '5Z3JAbPnnDpzhryfyDl9+hR8AfxAQeGrAFFWRBAoqRTOEtbUVtc3Njc2DiIA/6ynV/m2YrT9tT79jLb93LkG8+Yt1PYa+p0ANGdM' +
    'lVaSJxUlmB8qCkgpNVTfHYDermdtbbx7N2ohhnO+FRzZzhwvLpN8Lx/segnsmwcWzzl1+sSJU1lZWUfJ+9GsE6dOnc45RfuB81do' +
    'SorofJAUBDXCiaHaxvqWxsZeBODnGrhVly6iqqn5avCD7ecZwtuSuet/JwAdw3Yi00fMT0Y/ySq1tOZnvSMA/c/q2xpbaqtvVwAA' +
    '5eXlTan+kjIy4AFIsZd/jgz4U6dOncjKOjyizMzDh4EBIOIUOIIz5/IhRxgpCMqAgxKCQF1tLa+lvrGxvR8B+HkFeHXIWHTOq8Bv' +
    'MG/BAsNFixYtWWaxkJ37+wCg8mcxlOSI+eVnCCtKklTq74Py8B3M395GqrYH1bV1JIevLOHWZcUuZsgmNxEPkHeKDP4cGPhg9i8P' +
    'fPklvB/Yv//Al8BAFoEAEMjJKywikaCoiJ4qulZSXkl8QG0N7yGQ1fgMAXjTAdyvyxhHFl2E5p9naLjEZJnJMnMTixVmqb8LgDvD' +
    'iWJk9kZBXkkFgr8G+JbZs+cazIyg2n97VnmgrQ2s/4BXW0NmcrglnGucfG6CI0Mu8UU+pH5k6J/IOnz0cOYBsDuIWJ/+DBjIPAzx' +
    'ALwDBIL8fFIeFkApwLlWWnS+hEwM1pEpgfqWf/Os4HsHQOtlvp0YHfpnz11gaLhoiYn5smXLli6ztLFZEPK7nkhSQCVif0US/NWE' +
    'ocVgkSaL/9sAdEGq3sIDS5HsvbKkgMMp5BRw9/nqSu15nHcGxv/pE1lHjsLgJyYfEf0ZzcCBTAgFp+iE8AwQQKeMdMFYKswEakg5' +
    '8AjqwWcIwGs9uV6sKzsXbDQXYj94fjA/OaNjv9rBxYzd9Dse2FeZp8sgANDJn9D8c+ctWLRA70jfb53v6Wmrr2+prfgOzA8G4+aX' +
    'lRbkF3LysqJZosl3SeqXA8P/cCZt7P1paampaWkpKUlJqUIa4MtfHhYicCrnVD5dFBaRmYNLZQXc8pElogrek/rGLgTg9STAfUEG' +
    'Q2Ou9rx5C8gBLWJ+a3t7Z+fVTg7uaz5LpjpH/cTGFxni0ipK05TU1DTUNYV55YJ5ixYtV3L9zZWlZ231jfXVtRVg/vJSTgnkckUl' +
    'FzjnvtpjbZrIO0EyfzD/l0LzpyQk7E5ISti5e+fOvwADqWnCWJB59OjRE8QLQDJYeOXSyLwA51pBAZdeHoBAwGtBAH5SAwj8x38+' +
    'd64hiDh/c0sbp9UO9g4OLu7u3kaszu5RP/GWIEJ0moqiirK6hrqWsKyAyGJiYrFAJ/s3COglu7yra2urqso55yHlJ+t7nEuFhd/u' +
    '237sWN4JcP9HMw/QgT81KWHXzvjY2Pj4v0RHx+3etTMhKSkljcSBQ4eOghegk8FTZ/LOFQpjAD0zWMatoSeF6lu6OhCAHz0AS2oh' +
    'Sfwh+JuYW1qvXu3g7OIC5l+7znO9XgT1dPQA+It+okzX/lp0YknSSnPzZSZWesYvOwZ/rfzvamsBB3CzpqqmJL+AXvEpKsjPzztz' +
    'Gt7PkOQv85DQ+6ckgPWjIyPDI6Mjt4WGR0UDCrsSAIEDwnQQ6oHTZHIIisK8/CskFSTrxRdLAADgq7GlrRcBGNEPT/hGHy8C+5sI' +
    'vf/q1S4ua9euW+dN5Oc4P3vUBNwWOIqq0OGfTv5IXmlOygpLGxeZQOrRL6PYQjb719dW11bVlBeQ5V4AoDCfpP2nszIzs44eFqZ+' +
    '+2H479wVGxkeus3P19fPd4Ovn9+28PBI8AYJKSMlwSHhvMCJLPjXOXnn6WkBTtlFDtkmQgDAJPC1nrdfY2osXWJiAqm/5Yj513p6' +
    'btxEK5Jlmj/aNODOsON4OvwLE0s6r4S00sZplQt7Sjr1C0fH+59B/feA7OCoJrkaOO6CMrBa4bkcuu77EnK8L4XGhaRvV2z41lDf' +
    'DRs2eIBc6PPEflvCouN37kpJHakJSFUIOkwmh/IuccjccFkpt6auhiwNYg7wk7y7J9fo0+XLSPC3dnBwcl/rDoN/k9/W0NBt8B6+' +
    'g2WaR3WPaga9VeAoBebXopM/Q7qsMLeyIafG7D0IAQ1vJaALhj+9m/fGjbqqivIysrILEYAAcCrr6Jd0zZ+amgQ5/25w/uFb/cD4' +
    'bitXWllZLV+5cqWbxwbfoPDo2Pjd8B0AwUhdCEVB1hmoCEfmhUurhAC0/TuXBd83ANpbc+fPX25ibkGSPxewv6f3pi2hoVuJgkIj' +
    'oxNYRgcpajQh8xHfS0rztf3pqpI2/+rVzquAgEDq6ZO3/RrNrTyI/qCKmiouh0zhFkAdV5iXczrr6NFDxPVD4I+LBUWG+fn5eri5' +
    'rVy+fPnSpYvoBgWAgO9WyAii4+Bb4oCCVLooBA9wJicPMgAO2S1UBDXAdwBAc2MPAvA6BLTmGgEAllbWDqtc1np4eG8KElp/69bg' +
    '0MjYuNgEFjNxeDQ7Axv4XrLC7F9o/6UErdWrnaC4cLJ3Y0+1raIa3nD+Xc/amnk379XWfldVXllezi0v/Yps6yjjnIPU73TWkUwo' +
    '/OnIv2NHdHgQBP0NHm4uK2nzz9XW0pxjQBhY6QFOgGhbZGT0bjIzAPY/ejgr68TJC0VkEwmZEyyvI5NBvKa2rn9fs4H3rgroLDb9' +
    '1MoSfDS4fw9Pbz/h6A8Ni4yMit29Y/f22CRXpuM56t0zgSeCgI+1yXIynf3B+Cfnxlc7uK91Wu3sZO9iLzMr/eUgZAIDI6l/YzPv' +
    '3r26qroqsDznGlnFhwSwtKwoL+9klrDqJ94/JSkhISEuOjoafP9Kq+VLFhnOnas982MpcUm5j2fOMSSdSmxWrgQIouMS9qZlHss8' +
    'dOjQgczDh48cOZFHisHSsrKya9zv4AfduN/0PWA3iAAIAaCG2PNXWjtA+rfOHcb/FuHgD4uO27F7587d4FCjEkKYzMSX1Lt6gdbh' +
    'PXpacwzmkcLCZJmFlb0zmN/B2d2djgLWy630p9qepaj791vbe9taeLXV9Kx/ObcMhmkppzT/3LlzeSdPniRTfmBEYsi0lO0hAf6O' +
    'jo4slrExk6mrM11mkjiDwRg3dkTjxBiMidLSctNVmUxjY1s7V//AiMTEfUePH8+Ft9ycEydP5p3jcLml4F/IXGBLV3/bv6uRwHsH' +
    'QN+Aj/4X9s4u7uvc13pv3BRKmx9qqp3x8Tt37oyPiY6Kio521DFOBwLeCYHOH44YaRoupMc/1H72YH0HF3cXFxcIBE4OViYmyxfI' +
    'zAq89bKypKK5trKyHOxSBuPzq3PnLhbAoD9y5HDW8Zzc3NzjmamJEYGudnQnsSlTxoGVJ04cP15KVlaKSJwhJvIKgLEi48TEZaeR' +
    '5lXkPzVVPX19fSaTZWfnGhiRkXGEPC73YsEFEIdbV1PDAzU9GUQA6PRrMEbf2c0d0j8P741+wST3C4+O27VTqPiYmMiw8KDoKJaM' +
    'cfpLqq/7XXzKt2z9RfTEgnD4u0BuuXatu7sTcQDwxYWGSz6dOCswj8+HYX8x/+JXF/PPn8+DAZ91IuvoMRjz+xITA8Hus2ZNBdOK' +
    'iU6UUlAg64pqasrKKiqfqMhKTYDhzxD70QGMmyQlK69E/l5NTV2DbG2YM4csbJuBTE1NWY6u/hEZ2eV8/uNvz58vIYvDlZX3mroG' +
    '2hAAAIDar8/eAPHfw5PO/4K3hb82/86dsVHhoWGhoUHbon2YMsQL9HW+Q/rko7Fo0TJzE3NrSP+cXNatA/uvdaEDANSbS+YtmGdg' +
    'oCIyyy6j7BzZxXHixOHMTLK2cygtOcLV1ngxGF4Ehru03EeqauqaM2eCYT/+6CM5kCJpT6ah/+mn2gafayrLTiZ+QVpBVVN7LiSC' +
    'K0kOsMHT23udu7O9/YoVK0zMzS0sSK5osWSh2Qq2o39E4sHjxUP8SrKhsKiyquker/lJe88ojj79JwLQ/zzXyGiDm7uHm7efH9g/' +
    'PBrG/Sv7Q80dBvYP3uq3caPvGuaUxekCiuro+/WqsI/ao7+ANHiydnBycHAjkzUe7u4uDqud7M0tzZcYztPW1NAj7cY2P75w4viR' +
    'k+e/yj1+LBVMTyxPWpNIKaqSLUSaWpqaM5VVPiaN6ZhMUzbpHQQlgC8pA0gRsGiO5kwlFTWtuYsWLaXrAMgAo2MTUvampaXtP0S0' +
    'PzU1OXnP9pBNPutcnL9YCeFnBXt9AJ0c5OTlnT937kLRt6Wl5XVNL/68jULv346gBoHjdGIjT19SAITH/jj8QXFRJCiEBm3cuG6d' +
    'm5s1c+ri9GaKut30a4Omnzpu9ulyMrHk5AC5BW3/te5ODqvsrZYvXfj55/ONWF6b9xw6NsS/zv22eOjxWbpxJFgeTC+rQFYRwIlr' +
    '0MNe7hOmEcsxICQmCay6NyUpKWl3bGQ4FAJuMNyXLyKlgOFSMg3gAmWg5waoAaOTElLoyWCyNeDo0azjucV3v4UMAP5w6FDqntio' +
    'TeAg1vts33eS2/S4kltUVgq6W3X/ftt/LQBP/5Eoa7oByuhgUvrH/dT8O+Njw7cR+2/auA7SuFU2VmZ6DN3As4IXt9oHf/nQdR9/' +
    'k76FFb2sREKLkABnFydrkwXz55uyfWKSM09+/TWXJxB8lSG0/RgRURk5BXIeDaQ2E0w/bTqY3tU/Jo0eyofI5i9SDCbsjI0MDgvz' +
    '8/X1GJkIEs4CbfD1g8I1Mio6didZEIDq4egJskn01Om8CxfyQQVFRdxvv8otBuUeO5SalJyYmnbkwuOmJ53ft4N62nv+awGg2r+a' +
    'r0OmUUK3BoVFxr9h/+1RWwgWmzauh7C62t7SZOmSRapis2whH7x/9fovDZrvew6bmq0kCwtr3YX29/B0s1lhZkr6QoYkH8kr5wuG' +
    'ivNI01BiezGGNBhfUVFJUUFFTfmjj2SnQYDwD0k5dOz48WNkCYie1T9A5ndTk+LpycDo0NARN0CmgeF3J5NWsbt3J6SkkI0B9LYA' +
    'slOYTANfusLhQJVRVFjK5ZR8zSm4cD4v79vHfP613JNnT568yvtvTwIp6tFL//ErNmzwg1wv8g0HsDs+ikwLBG/y9lzn4gAR3HzZ' +
    'IsjfPpsmNtU2vXio7HrbL0SCJy8ijOydoPRf6+m5wRsSM3c2m+0VEJGYejCfSwZh9mvjT5JSUJohLz8N7K8iJwvhHmwfkXbo2LHc' +
    '46fOnMjKohf1TpGNACMTQqCkXWQt2I8kA75k+o8M/ui4nUkQ/V/tE/sSAgDZF5RXWFR2paCAwykpr6qrq6yprq26C3VnSXllWdnd' +
    'x01N95v/FwGgOq8xp8NrSWb/3ggA4G1H/P9aF6eRDN5gtraGhqqs2Fhd14N8wcOG1rcFgoF/nHE08lgH9Z+nr6/3GjD+5ojUoycv' +
    'fM0XCIoPBtotnkqMz5CUlJaWkpWTg7cZcrLjpXSYjhGpQi995mTWCXLqixwBOXX6NL0RTLgViKzzpCTt3g0IhPttC90WRlYAYuN3' +
    '70pK3S/cH5gJ4Z9eDT6dc+pcIT0NXFpWSfpG1NVUV/OaankPWtqb6+7V3bzZ9OevCr2PAPRR6bJGJASERe/+if13RQWRBNAP7O9u' +
    '7+QAeT2M/9mzNdQV5eWkJ44ZM9Uugy94fL114J8Z6KVSTdmenp7r1q9he/mH7Dl4/OuGHwT8obOk9zAx/jiGpITE5MmSMlJyn8jL' +
    'jp8wkRj/0DFICcsunDmddy7//LnzRVfKygqLzp87Qzb3kBMgR4SbQcHGaSm7d8XHx0ZBMIiNi43bmUBvBqF3hJHpBDA9rTN5+QVX' +
    '6L0gZfS2YHAA9U9aGulZ7d6B3p6enl4EgKhj2F+K7RsUHBb7IwC746LIrGDQRm9PqOGd7In9F4D9tdRVFKaLT2aIjRMZM3Zx4Bn+' +
    '41tP/7l/JMWPMl3lTPz+nkNHz12/y39JccH4tNufIg7Gl5g8adJkSQkpWanxEjpMu837coeG7pZcuFR29SIMWG4p3fzhGlnHLyzI' +
    'O32GxHNwBEePHj5A7wTfn5pEtgPu2rVzF5QGUCMIN4iTjeEnyFYg+sBoflHhyFHSsgKyJfRmNa++sbm55d/6Wr+XAPR3vmArefqF' +
    '/xSA2HA/4fj3dF/nvNrBYilU8Aaz52ipq8orSE+ezBgnJjYOGJjlmv2StBf5mf7WcW0NOyAkOfNY8VX4y8fZwpg/bqI0sb3Q+KRr' +
    'KENaz9Rrz6HioReP7lwtuca9e6u2HGxfSTaFltEHe8iugIsF587kCI+DZR0W7goky4NEKSmk6hfuASEHAyBekE1A5HQoDP2Ci+D/' +
    '4b2ISx8Pq66vb2xvG0QA3lK6F7OZWyLpSSBhHRAXThaFtmwi9gcHYLnUfKnhPNKzUU1xhvQEcTEixmRpcYbIVFITDDa8ueO7557g' +
    '4N7jJQ29AgH/Ot11fIyYuNx0pWlSk0CkZZg4Q1RUWp8dkpY79KL56iXuzaampjrejfqa2u9qauBDXQ33irARBNkZWFhw7lzeKbIt' +
    '/MThw19+eeD1qYDXG8IPZB4F70/OBJzKyy8soNuHXALvz+FwS7nlNXWQAtysbW5so/7NZ8Pe0w4hPT8UrzEiVfTINOCuuDAIAKGb' +
    'NnrD+Hewt1xmvox0bdTWUJsxQ1ZcQoyMfzEYyXKKKorjpywOvPryjaUiQdPjuzziFh5n0ENfbOL0T1SUFMm/hcAPQx/omW7ktf3o' +
    'Y8Hju9zm1rtffXOrdaC3jdf84Ob9ezV139V+V1VXXlREOgEVCfsAca5AKMjJOX0q68jh1+eCfhSJ/ZA30qeChAeEL3HI0bBrnHK6' +
    'oVxdRW31vaam5i48G/hLSwJD/kYxCcIycMeuuOgwyAD9NnmvgwJwNencv8iQ2H+misK0Ef8vNklSXFZRSU1TW2u62KzAs/TC0sjT' +
    'Hnz9zWMBdSNd2HJ+uqrGTDUV0nhqGrl6gCEmOlHH1Ce1mE8NtJR+9dU3DRQ1LIBctLufV3eP19xCmsFV093eysnmoLKyS2SD6CXi' +
    'BsDCZI8gmR2gd/0J9wrCZ5D3nzpDjobmcwCbSwX0ucAyDrcc0n8Q6RpXy3vS0k71oAd4u3opfoipf0rczu3x0VGRocL4773W3cXJ' +
    'wcqc2N+A9GxUVpgmOVmcjv/iEuLSCjPUNLS0DRYu0teZZZveQfW0t5N7odr5fL4w6o+TUdHQIkfP1VQUFBSVphPrj9djhxwoFgjK' +
    'S6633uJy+QKqLiPC1jYb6tHb12ubu57dr6irus2rJS1+aqpKCgquXBvpBlbEySedAQgC5FD44cPknYg+Fnqa3gReVDCyA5CYnwPJ' +
    'RB2Ue6RbWHNz47NH//7X+f3tE9hPDaeyXJNIgR0ZRuy/dZO3p4eLs5MNbX+SAKgry8+QnjSZDgAMsP8MeeWZWrPnLlhoYeVgNn2x' +
    'Y/bzW9dvD0AEINXemDEMHf3PtCFrAPOT9lMKcuKiogw9dkTWEP/ezVu3vr5QOUDxizP8WboyMkxdIOiF4O7Vp1QX72YFROtmXs13' +
    'dHeHq9zSgpE4UFDIKcinpwbIOWDgICcri54solO/M3kF9KFg4ang0iou91XLyFtNzW3PnjW29SIAvyLw38e9WCHE+Qdv3QL5n/fa' +
    'tcT/my8jS3jE/iQBnCTB+In91Yn9Fy1cYMZ2DEjad7mhSTB8NT2QrOzI6H0+Z+6cOVp0p9+Z6srTJouKyjEdE3P4/Mqvz1962DfA' +
    'Hyo+GMHSmSijy/La6OvLZk6FQAK5RENb801eC9Rrzbxq0u0NKKgshXp+pD1IISf/zCnSFwbKAgDhzKkzp0nZf+bcuQJhhxi6gWAZ' +
    't44+FE5vA25qbSVtg7veh5ax73Ov4ME+aiiC5RUdGbQ1KGjTxo2ebmudV9tYmID9F8whCYCSPCSAwgRgsriUojy4d3Kfixkp9/dl' +
    'X6CEV4yNHTNFZ/4CQ5IzzCbuX1NT9RNZKVlVU/99X/H55RfyL1zgDlOCnAg7pow0k+UVHhnmu87d2WXlCr0ps0gkaGhobarhPWxp' +
    '4VXTrYGrqirqyrkjXR8KCs5fKsqnJwnzyGoP3Rci79y58yN/XXSJ7C2DvF/YP7y6uvpBS9uzxp5e7BP4TmFAkOnF9okM27LFb6P7' +
    '2rVOqx2Wm0ABQK5tgARgxjTxyaQCHCcmPlli2ieqM2dqfmrEXh+SePAyRb2EsE8c/xS9BYsgYoy0+tfU1FORGv/RfMeYzCE+/5tL' +
    '17/+5u4Q+H1XYxnGLGP/mIToSN+NJNVcbb1s2XIT/SlQVf6dar9zva6+q7GJXAZRfVvYIba8oIhU9aS6J8eGSH84sm2YgHCOQ//F' +
    'SHMozkVuVTndKpRO/R40tnV1vT/tot//O4OGUh0BAT/vdWvdnVfbW5qbm9AzgJrqavIK0hMmkQRAjCEprfjRR8p6Ruw1PokZYH2K' +
    'WJ84fn2wPm3+ebO158ydra/6kSzUe8nnXlLNly598803L4aHsiJYuowpi+0ikvYmRW8LCiYr9C5O9ubkhiDDuXoTxy1ObxJwL1S2' +
    'ddHXgtwDN0DMWVPOKS0io3tkdugKmeKnYSgTdgekU79LpEmksFtwDblQpLa5reXZ+/Tyvu8ADPZTA8WJjuz13p5rVzk4kBWgkQRQ' +
    'XQmyOGECKC4xQUpWhwljf8/BPMjibwvrPZ35S5YvX7rE0HAR2N9g7uefqoyXUmFtPljMF3R2P+Reut4jGDribywjNss2cM/elIS/' +
    'RIWHBUGuse5/HFaD/SHRMPgMqNEcP0438Cyfe725CWzf1FRNN/6GTOA7bgmntIS2Nd0FSpgTXHzdM5pTVnTlUomwJRDdK7qa9Al+' +
    '1taDAIwyF6SGElmmK9xcnG0sIAEkFzeB/VVm0BXguHFiIqIMHYjdAXuOXH75kp+XbjsLHD/TzGT5cqgXlhguAgIWzdNXkpXTd4w4' +
    'AsV+8/XKhw9v8QX8k4FMGZnFrolpaSm7Y+N2bI8K3kLPNa2mx7/hAhI1tNQ1tNSkRCAfFPCuV9TwGpub7t2rJRcF0FEdHEHJefqw' +
    'Nyn2iwro1nGkDUQpp/AalP1VI+avgNqvlhw3bet9v17eD+HiSECAeAEjMxsr82UL50EA+Ex9poq8vPQEyABFRERkmKz1AXsyLghe' +
    'JX0yTDMbGwtzcsLUZMmiRUsWfqYqN53plfzV8PCLW9cf0f1G+Rn+xro6xv7JaWl7E3bs2LF7R2xU6NZQP2/Pdc5OI+N/tvB+EDU1' +
    'TYKAXbag/db9e7ymttbm+mbejdqqCsgG4QO3pKiUc5FDOgGS1qH0ZOHFovNkxpdAUgFVJAEGgn9LS1d7FwLwuxDgAwKmpmYWC0kC' +
    'qK+mLK8oLSkhKiIy1Zi1ZlNi9mXB8FB2oC0kfbOYK76wsrK0tCSHwC2WL1+or6Ksz/LfV0we9Og+veR+B2KEjq5dRIpwY19c/M6d' +
    'MeHbgrduJWtNLqsdoNIU2l+L3A9C+lXPVJYSIQdIWq/fanpCj+TG+8Spf0dOd1VVVlVWcsgqb9k1yApKS0s5JRwufWEI3R6aviqC' +
    '3CTYhpdG/W4EujoFxfv8jfQ/M4BiXl3tE0W5iaJis4wdfWKSs68PU8N00jdWx2jFFyttrC3NrS3MzS2WW5h9qiSnx4o4Mfzyxe2H' +
    'IzvIB6mvA4x17ZIz0/YmkeO98fE7d8eFBwWRtQZ6qpEsNQNn2tqkaNRQU1ZSUlFRU9fUmEZmmIcf3GntfUamcZqbm+7X3iQzuyMX' +
    'B5SWlHK5VZXlr66RII2FSOi/d//+w0ZyWcj7eIXkB3V9vGDo0GbWfA1NTXWlj8YzZIwdA2L2nb3zUjAktL6uqbObi4uDvTVxAMut' +
    'rFbMV5InE338YYp6eKvpx0bj7blpW9f7JKYAAEkJO+N3xZPJptBtW8jwd3awtli2lNh/jtZMdQ2w/wx5YX8xdc05quOmBl6m+h42' +
    'NzaSm0Jbmnm8m+RyoLoqQkGV8N6o1zdGkavjvqvl8ZqamutbGuu7+t/H66Y/JAD6qYYfHh+NcDRSkZLWMXbcvGd/9lUB9XdhwafL' +
    'WuXh4eJsv2r1KmtrKxsrs/kqSnqsxBMvKaq1tWdw4M3tgv/IT/VhO0ICkBS7Y3dsZHBw6LZgSP9dVq92sjQhK81zZ3+mOZMe/goK' +
    'M+RfdRiZY6AK6eDw8PU7jW2NLYO9XS0tPB59R2ANWeCtE94MQ18OQZr/VPPq64XXxza29XThzaF/XD2Qvj05vtfH1BGSPhj7wyPl' +
    'Poz9DW5u7hC+V9k7uKy0N9NXgpQ/MW/4peBRd2/nwyft/1RcUvzMEDbbPzElKXprUGioH2T/60Z2GtETzbM11TRmKivJCzvMKmuo' +
    'a5AOM/MWLlQVWZw+3HuL19472N4CkaCRV8u7detWRW1NBWkmQO6LrKipqxXO+TS2QOgnyV/P+/qSflgA0Fe5Pn+Rd2Df2Qbw67T1' +
    'xzFN/8djg/sad3e3tc7OLm5uK+arqjJdE3OIy79/9xbZFgDf+7O2Iv3k/r4ze9azHX3CI8OCgjZ5e7pB9mdjsXTZonnCiUba+yvQ' +
    '9lcCGIQtJuYtXG6mM9b27MvbrZSAnONqa6sHAz+sf1jPqxbeGwuqILfEVbfUk3viWuq7Bp+9v/dHf2gAgFofV5IVe6H1dVnOHp7O' +
    'Lu5rXdzd3cGGK+arqBpBys8XPC4ua330RPCSEmQHGgcUk+PkP2MAIsG55PVsFtvHb+M6D3cnB1Jmmi8i5T+p/lQVheZXUFBUVqc7' +
    'DIL9DUllYTRlauBL6pGARJdn9JXhZKQ/IDfF1tYKLw+uJs2gwfc/63pfb43+YAHoeMinqMvCrI/tuWGDGzns6e7usWHDGrb+x0pG' +
    'XhkvKKrpm7JvLn3Dp16eTHQ1ZhrbGZlGPKaetv6sHRCZk2k6uJltymKvc3NZRdYZhTuNtaD4UyHeX/6VA1DXmq09l/SuNCEN5myY' +
    '4ASojrYXVG/XXzv7B0lZ2EZ7+/r61sZGcoV8I10qvm/TPh88AN0NrS+py+lQ74/VZXmH+Xl7uHt6uLmv9dywjs1U/NjIax/pJtvd' +
    'xv3mLp8/dDCQOV3H2HVPWlqKP9M0kf/Do5/n4f39A1R7XrKXKcvU2mY5mTYi7l9LXV1NSV6B3FaoMNJjWJP0GJlnuIQ0mLOwtHZh' +
    'y0wNBHpeh/au3l6o8shlUG10fUCK/jaqa5BCAP516uuAeM4nM70iunY+YWHb/DZB6ubtucHXm82crmrqnzEkGH5yq6Gj4ymfLPAt' +
    'lpExDkxOS0tKiItL2e6oxz78ts4yZC/+iyPbHZn6C5ZakPRfG8K/srz8DEV5KSnpaTNeOYDZpMUc6TFjZeO02t7NgyliV0c1/KSx' +
    'x+CzNvD3z1q6ntXTn3T1fwgv6ocDQDfZ1AmBf8wYXbuASJK4bdmyxS94m58320jjU9bmTD4leHz3cdk3T15SQxmuTBkyz3sobW/S' +
    'jvidu3eEB0cHGOmHPKYa/nlQ9j+nKEFuqpeR3qcGBnNI+FeG2m+atIT4JHECgMpM4gAgABD7kx5zTqsdVjl7sBnMbOp2D/zj7wde' +
    'ZxXgCyC0DI6sYSAA/7rB30kCv+3YMVONvaKjI4OCyCaR4LDITV6menrskCMk5X9Y+fj+Exj7ia660jq2m/cKZ/p2xu/aFRcVHOq3' +
    'LcpR3zTj5dv2YQ8SBIYyA0ynT1fT1FAj11VKy4iTC+vJRQPgALTpJmNLwf4mltb29DFz9w3rdXTSqY6BQWpwkPpgNeZDGfwvhYHf' +
    'MSiSWH9LaNC2yOhwRyP9+ezNB2HsP+no7H5yi6zx2OkwdGwj0mjrJyUkJcSD+cODSaG/0debOd1/mOp6+ywTMHA8xlRHVkVFUXGa' +
    'jCR9xegEOUV5FXW6ybTBvEXEAVhY26xeTcqOteu8NzIZiVTDAPUh670H4G99HR101j9mzCzWxrCwUGL90ODI6Ch/1vz5wrH/pOkJ' +
    'HYuHs12Z4rq2ETD2U1JGzu3uTIgNDwomLSW8Pd1dPEyns679Qn+xQUgGhnN3sJUmSk+bNmkCbX8JSAVHMkDDhSZ083IHJwe6y8w6' +
    'b++NW5jjIyAPQAD+n+n7nkc9lIAe/IvZG3x9N0HgDwoj1ofKzivxyBDxD98PkgOlf4VyX0do/SSh9ZN2x8fvio0KDSYtRbzXebq4' +
    'rLJ3sdYxPkJ1/NIsUx/ZgcRWEmWIS9B3DEMEUKUDAFQAUCOaWNiQLlOkxxSM/40+m6JZ44kPGEAA/uUzfgNUf1fr9bsjJf8sU/cN' +
    'nhs2Bm0KCgqLjg5wZLG8ko/xyazAczr+DlIP/HV17RIPjYx94v3JobJdceF+wfSJwnVrXf7HwdnB0tJaj5lB/eKlwWTB5nEyICAm' +
    'LkFvNFaaSQIA6TJqIqwAHJzXrYW6k3QwhjwkmiUFecAHlPR9KAC0Nzc9vlpCznOQoo/tuWGtu+fGIL/QyOgQ2vq55OjO85+0hek8' +
    'st3bJyI1jTZ/QkLSbnKudBe4f4gXmzauJzvKnZxsLJYtW2qip5M+fPsXB+3gX1sF/H2OCoCAtLwCvdNce848YQVAri9wETaw3rhp' +
    'U3Do1uCgaOZ04b0TCMC/TGCb9qbyr78aKksnaT9zhYsH6RrouyU8Mgis75p4nIz9f+oP13MkxJ7tvycN8v7d8cT+u3ZHh0H0J+s8' +
    'a92dyfBfttR8yRLDhUo6GfyHv+J9nkI+uM9RUZQhP0NFQ1N7zhxwAHQCYOWw2hncv5vnRr9XDazDolSYt6g+DAH/UvffevPqV8f2' +
    'kcRPxshmpZObO2kaFhnuxTJiBWQOkcHb+08jmEy6XkhcY+oYkZIUvwMCAEn+ST8hCP+kK6CztflSc3OTBfMMDQym6WRTv5a6DbY3' +
    '8fkHHZXGS+tpfjp79lxDw5EpIGcHus3URr9XDazDouNDptlR3QjAv1A9TZevFyeTrZ06BvCir3Jf5+bh6+fDgrRvD3H9v9RZuR8Y' +
    'uJ7INnPcnJQQGxMdFhocSrI/ssvb3snJEobwErJDfLb2bG3G4spft9ngk1uCl/tYH0npkXtrDZcsgwSQ3F9C7A/+348+rBgaFBoT' +
    'H5PkpZT44RLwHgLQc7VsKNsV8v7pBkstLKzdweNu8HU0YrIjjg1Rv95Xu/+vFMXL8DJlBURHBgdvDfLzow95ODk521supTd6zjOY' +
    'Q3b6aYjaCW7/eu4+2PWIGko0lZf/fNE8sgSwDCoAB9LBesPGEQcQGRkVQ86vpxgZ3e7rRwD+RbpzS5AfOHWMiAqYH3L2VS4eG9ZA' +
    'xe+V/C385W9d9EcNwlBsBQTIcaKgTaT2Jz1B7a0twP0vmbeAmF9bU11NTV4skX/rtx729BH1OMboY/1FFsss6AuMoAB0g1okmLZ/' +
    'WGRs3A4CQMJmVf8P1gW8bwB0P6T+P0j8p+jPJa+6teVKD082U9U05DDJ+3rfJdMmCLQnrzFjb/ID7w/Z/yrI/kxo928wlzY/Wer7' +
    'hKGb/7TvN58Hyd2Z9XqqS5bTd1c6ua+F/C84dGT8R+8SdjGNS2HNv9zfhwD8cT1voARg/nHzly5famJpaWFjZWk0XZG151uq50n7' +
    'uy+tAwKXEx2N2N4e7i7OMPzJOj99nmD27M801DXUZsjPUJQVDXzbwtBbcBLsMVU1XWljs9rBhb7BRjj8wyOjY0e6WMYnhahGUB0I' +
    'wB9VP7yG6YvHTDGysbEEWa20mK8jpeKYOvSSetQ6usk2QOBqBMuU7bbK3saSnA9ZSO/zond6KCsoKE6TlmDonO18l1Hb00ed9NI3' +
    'Wulk7+JO5v+FV9hs+0kP+51xe1msWzgP8EfV0U9l24qJGbl7uDu7OKxcaTV/oqieVya/7npL76jX20ggyPYxNbNZbrHM3GShodD8' +
    'Gmoa4P4Vp8lKi08WF/UXvJvVOqjWECMjZxeIJyNXWGzdFvnK/Lvjd0MauHl+xgeaBbw3APT1UZcDZUSNvX0hb/Pw2GCtLytntPno' +
    '0OMLle0Dv2d0QVCujmDNN6FPeSwg11FrqaurK8srKMpJk5VecTFm8Tt25nz+nEpkG61Z675uo98m0q3yxybmu5OSkuJ3JiWbBiAA' +
    'f2juh3h/3fFMyN39Nnpu2GDPlFJiJxcPXSy5ev93L7Z1PacOspkLly4U1n7klJ+K/IxpspPplT4JsWkZf3/Ha0gH+6gMtqmnh7ev' +
    'MAPYFrU9fiT8J6UAAHEpjmtaMQT8gdwf/LWxFNOL7PMJigxzZMrN9zo09KKkpOxu0x/YUd/fTx3xYc6dN2c2fcpLTXkGRH9JcXql' +
    'f7IEQ3YUo7abynBkefsGCQEIj33Vv5ycLYIokOLFzv4wVwPeBwD6OqiGwOmfuCZFhwX5RUZ7MT82Sizmc7/itvU0Xb//h5Za/0rl' +
    'BTC15mhrQfBXmSGvIC89+bXEZde8eHejdVP7HNl+wkusQmNfN7BNiCcQxKVEsDN+x9X2CMDI8E9nytvtSdkZszUy2p/JZCcPDddd' +
    '+rq0qbNb8PLJHztT00rlBzBnklMeivIK06RfDX8wv6ScLLtsFH06/4/a47g+Mmjrtq2hb95ishOiQFIiOxEB+J3JPwx/BWZEWlJs' +
    'XFKcF8vIK1Pw8np5RXlZyS0o5/0zBv7YDMtzKttfRU1DVUFeUXrSpNfmnyw9TVGWfWYUl9D2U9cjHIPCtoaH/qSH+W4oAXaRFeg9' +
    'axI/zCXBfzcA3d0w/FW96GP6Sf4sU5+sYaqv8UZd5Tf5Q0PZdlNloh63/1EHc9BRTpls83w9+idISssqKKjMMDs2mluIu6kjXo7R' +
    'wVFRP3EAu3bThcCupD1rNmMS+LuGPxUoPz8xDZLptAgWK4Ds8ukdbOWVf12cm7h4rIgxyyv3+R8LAoLn7THM8Z9Mk5jwevhLTJsx' +
    'Q0VVU8V0VABQfU3bWSGRUVHRsTt2vnmV0e6/7PEKQAB+j/3PGis77t2blJQW4coOOT7Ufp8E0vbrj4sTF48RYXpH+rAO/cF+2oO9' +
    'VLaXjIzkiP0niU+WlVdQUp6ppa3GOjaqZxNf4hUdGhkdu/Pn+kuMVwQCMGrn3Eel682PIOZPtGNtziWX+wgg6e/spA7agvndw8KC' +
    'otkBj//otvvWnu1MhuSI95eWkpuhqKqmqTXbQIs9Og8wSN0PcYwli0A/t/+OhBCvRARg1MP/H4Gq7L0p8Xv3uLJ8jg2PrPYNPKQE' +
    'gWPHMF02+G0JCovezE77oz+oncp2ZAh3+YpLKYyYf+68JZ975Y7Ou/RTe9ghkdEx8Tt37doZ/wYAm732fJhTgWP+jfa/bPxpSFpC' +
    'Soo/2+fQEDUyGNvvv8xYLKKzYoNf0JatwZGRSY5rzj//o/l1T4gOuIAJEyD3U1IG82vPMTBcZGEQUDY6ADqpVNOAyNDo6MiomLhd' +
    'O14tBsbvjvvL5oB9VC8CMIrB9Aiyf9OkvSkpmx190vhU94gl2p+8DBSZwiY37wUHB2+Lik1INIoaeNvYGhTq3YL3dn2GpLi0nLyi' +
    'CuknD8N/kYnJctPEx6ObveukMoy8yEWR24K2hUMquEtYCe7eGRPnFXAQARiN/fuoQD2vtL2p273Wpw5Rrwdiz0OBnQjTNyxoSxCM' +
    '/ujY2Li4FFfTg2/xrl31jY2k91oXOZPb9esdOB4JkvUZUrJgfuUR8y8xMbe0Nk0e5fx9N5Ux3yuS3F24NRS8U3R0HCg2NiYqKsY1' +
    'MR+ngkczO/MPV/2AQ3tTA9bvGfrJNr/+jmE7Ecfo0KDgsPCov5BIu3N33A5Tdt0bkyy9PV3P2sH6bc9IU4bGtsbmxq6u3sFfHoCt' +
    'L/bpySrOeDX6Fy5ZZm5p72LPPvTD6H5tCAGfeoVtGdkRvHXbttDQ8PDwbfDb+rimfo9J4ChGUo/d53syD0SsCcl9Y5dnJ+Uq4hUd' +
    'FBQc/uNsS3xsgL7XPzp+nA7qaiGDv5lXy6Pf4J3HIzS0/OKGwYeCDFU5FQj+xPxLlpADns6rXNhex0fptTupPRo+kZuCtr1CIHgr' +
    'xKmtW4MiXf0P/vZ+RQTg9et4m2Wacmh/gM++4TdO1HRTieMdo4PAu/442bYrLjzaSy+RekRRpETs733W0tLY/IBXW3Oz5mZtTW3t' +
    'TdKYh/egubnx6bNfSOlu8DPkVDTp1H8RMb+9i4u7iydr+yhTgMFOykdj07aN5Fp7cof1a08QHGS35yzVjwD8pv4htP9ZU3ZaWozP' +
    'np8Ef2GdfZtplAD2D4rdFf/6uuBwcgDv04PUU2qgtaervr6x6f6DWtKc8XVvxoqKCro3V0tj21t7Mfbf4idO1NPWnm0A5l9maU8O' +
    'd3tuWON6bJQLje1PeGb6ft7e5FyYH2lOQR8O2LolKNLLP/lDPSL85wPQQWUbrTmWsj4g9+fbfDupRKWAsK2hYVGva+y4qOCgrVu2' +
    'RDLnZ79sotqeNDY2k8aMFaQNL339Gt2Qt+YeudqvmlzD97Z2rO1X+a6in801MFxCH+92cffc4OsXbhdR/LfR/fYtLw6qGvm6ubuv' +
    'Xe+9EbSJnFUNCg3yC3Ld84HWAP+GENAJ9vc5vmf9Hv4/HfHopvz1Y8liS/zIclt8THjw1tDgoE2+66cb5Qrq2x7VV5M7W2oqy7ml' +
    'nNLS0pJLpeXl5dzychqHmxAJICX8eSAYbL05ZCxlSI73WlgT83v7bQuN9HE9Ntplpod8r4lsD9Iagj4eSiDYtHFj0KYtjhFpTwbR' +
    'A7xj/pc93+dYkM8R6m0xc71pbHj8rlerrTtiwoO20D083T3XTDfKphqaaurA0nXlHM61a+QKVvJGbmItunSJSzpzV1fzHrbUt7w5' +
    'GNtvtmYw9CH3s7R2cCb7uslDox0Th34YHQC9T0+q6rjZO4PWAgTryBHhjcCB73rX1LwPNAX80wHopi4zfdK8Q5p+3rlT+JchZrHR' +
    'cTt/Yn/SwJ2c7Vz1xYppQMDVyrq6yvKyUvoSTvq6HuHFTBxOwfmi8poqSAmrm+sb37iTp6fp6ktXURPzZZYw+j3A/KFbwoKi/f1z' +
    'R5UBDg4MPKK8RE2/WLXawcHBxZnkETQDnt6edokZf+ukEIB3qv8vswL2eu+j3hoxe6nDK8Jf3Re9K5Yc7gX7b1zn7uzgZL3cRI55' +
    'kJ9ferOsqBBMXgrmv1JQcL6wiPxPSAGXdGyuuUGuZXl9I/f3/U8qmw9K6llZ2Di7eHr7+m0KCt4a+ZfNdplNoxv+zVdfZsjpWJlD' +
    'DulEGHBydnd3cV+3bu0Gln/inQ/1ZOCfDED/89t2PkkBJ3+xm4IgwDFBWAHuig4Npi8L3UjOdjuRu4IWyOkl8i9c4hZwSq9wzpML' +
    'us6cPkNuZacv6Sgq5FwsqSS38n5XC+VAV1s/+SHtTZWVV/nGDGsbexdyqn9rUFhoeFRsjF1ixejKtqaSyjPzGWYWy5ZCGfE/Tk6r' +
    'QS7kpIAnOzDmQy0B/3QAuv/h6BUdc/8Xl836qWIvnxSIAfE7YsltscT+692dV5Oj3SYLDQ3kpPyHeBc458/Rd/bm5Jw6c+pUzomc' +
    'vPxCTuHFooLSi0Xc0vKae1VQD9Q/a2l/2t58s6L0XLGriKmbs9ta76DQrcHh0bEx8TF2EXmjs1kP9+tiU9H5FhBJlplYWNnYEwIc' +
    'nJ3XeLJdY7I/1Argzwagg/L3it4z/Csv19+oXCAgPjYqMjJyK+3/Pde6O6y2gled3BWsPX280cGhvBNncnLI/YxZWVmHs8gN7afP' +
    'nMsvLIB08ArnWlkpFwrD2uZnze1tvDpuSf4xLxFdD6j7N20JDdoaHb87JmG7XcTo1oF7Bh7eKjYV0YFKYok53SzS0oa4AAd7F1PX' +
    'kINUJ4UAvFMCmO6YtO/Xm+mAD/D3iokODSMOAMosz3XuTk42YH/Sw1dLXVNFVMc/N+eI8Ipmcld3Zia5qfl0zum880WcwgJySW9R' +
    'SVVNBY807a3g5l9LY4+d6rLWcyM9/CHBiE2JsIvIGdUv3nrvek+uqcis2bPnLTJcQrpFknaBDk6rnF1M7UIyPuD2IH8qAGB/9vaT' +
    'v7V1tp8aimD7kFagpP7b4OG+erWN5bKl5K5IbXUNZSV5UVHj5GMH9h+g30AH9h/KzDyalXXiTN65c4VXyL2NV0q5N2/wHjx99OBC' +
    'XpLRmKk2wp4uYWGxu+L+sjfCNbG4vWWgv/vVzORvJS6tlRf4R4xEZbRna5NuYYuWER+wzNLSeqU1Pf77KQTgHdRHnWWFfPPbo6Wf' +
    '4u8jt8VGkis83dY6O9hbmgvv8NBUV1NSmC7DEJFxTAUE9qelpO5NSUkFBPYfyDwKXiDnVF4elAhFZRxudU1NRV3l1eJYnTE6Nm4e' +
    '3n5bwiKjY3fEJe31d91XR7W/aKCRfIfyr73p6/yhRB0RaS1yYwjpF7jIZBm5kM7CwozltfnyB+3//0wAOv7hGPL4XaZLBsk9kY4s' +
    'r41+pLuLs73lMnJZ7OzZWmrqKvIzpCdISIqJ6DimHkqJjY6OjY8Dm4IvOECcQNYJSAgLCi6VcUq45eUlF+7mbp46hmnj7uHhFxoa' +
    'HRcfl7A3ws4/swGseusHQTbE9o7u3xq+LVe/5h93HTdWeqaGptZs+s6AefPInKLFClOWY+L/fbATQH82AN3U5gDBO3rLfkpQDAiw' +
    '13m6OdlbmywzX2Q4d/ZsDQ1leUU5srdfQpwhqsMKjw7z9d22LTI2IWlvGjBw6BC4gZwzBUWXSovKvr5wvrg43XbslAUrXTw8N5Lw' +
    'H5eQkuhoGnDyH4DYQwHXVsY48BsC5kirybfV/vW3G1oFxYG6Y8bJKZFLQ0jLYEIAJAILjYxM7dKH2/spBODdZoDS/d+9l+JgT+ff' +
    'hw76s4zMrMn5/kWG9CUeEADk6c39kySmyTJExJkrVq5c6eEbFBUbG5eUBulAZhZ4gMILFy7k5xcPFScajxXRt1rpDAlA0Nag8KS9' +
    'YH52Yhv5Jbqp7MUimmrSurbp9GxwX3d3X9/Ppyy6u2+X84fPBi4eIyI5Q1GetIzV1KYJgIJUn2nECmygWgcoBODddNa/9d2zpcFB' +
    'kivycxNdTY0MyOXvc+Zo00f7pYX2l5WXlZIUFRk7ZbqeoZXHBr+wyNik/V/u/xIIyDt/5TG5LSJw8dhxTBMbG2ePtRuDguAbAhzZ' +
    'XolfD7b3kMNIGbqMz2EYG6jqLLYNzB6ZE+zrIOru6+5ouHOn8X8FlOAcfTkFQ5q+PEZJTUONdI2eo62vbwTPuky1dVIUAvBu6sy+' +
    'PcpsuYt3vYkPDHiZ6pNt3FqaakqKsnQLfym5aQoS4pMlxcaCxsnoGa1w84tOSIMQcCwXlJ0eaLt4qpjMfAsbK2t7Fzfv4MioAEeW' +
    'qc9BAfXkMW3swClysw0Ml5hbWNmY6evM0rUNTM++85Of/XJYwDubTl9DLCYuLSEuNUNBXl5eSV1TU0tbQ4lp6hVxsPzlvYcUhQC8' +
    'cwrYPtpqqbmurur6dd7QUG6qP4s5XVZWVkpWQhIkp6ioKAdugDFuLC0RMbGps3QXG7Ns7WxtjRfrzprCkNabv2S5lZWlvYvHBt9N' +
    'G9eYmbE3ZzZRfbdu1j9pbc+2FVMzNFywcKm5ibmljcvKFUZMnVmzZi1ebGsbKJSt7eJZU8eOGSMybor45EmTJk+arqiopDTj44/l' +
    'ZjBZXnsO5rcK7j8ZoBCAUVWBo1RXM+/BjSpuyfXyu0PFx1I32zF1dBiioqLjZeXkFeQkpCeLiQntz5CcJCUrBZooISMnp6SqZbB0' +
    'OQhGt7X1CjP2gs81TP0zLjwuL+U9b29+0tr6jStTX0tTa8484gGsrKxtvnBzcXFZYTZfX2m6tJwMYyJDTAx+DoMB/x/HEJeUlgbq' +
    'pKQmTJTQYdpF7Dte/GKw50nbDxSFAPw/Vu+z5nu8mnvlkNVd5fOHcg8lB3ixYLROl5oAJIiIiAgBGCc+WU5RSQ1ydE1tA4O5cwzm' +
    'GRosWLDQzMzU1IzNXuMVkXGdogYqbtKtRgZ72tuLjyVHBHixzcwMFpgtWLjC2sbe/n++WL7cavmSRfPmzdHSUlVRmSYtLSExcZyI' +
    'iKgooYEhA7mCf+LB3CHB3zs6up73UP85eq8vjOhqvldTUVF+jVPIyb+Qfybn+PFjx9JSdoD1TJn602VkpowbN47BEJ8oKyc3Te5j' +
    'eSVVPZD+fCMjFttrc2JyWubx4ruCYWrg6V9/Un8MPG//O/X3oaHjh5ITI7y8HNnsFaYgg88hzVBVVZGTHT+eeBpwAVOmyOjqLra1' +
    'C0zMOFZczBfwK67fbv6e+s/S+wxAf1tj84PaOm5R0UVOUdG5EyeyTmQdOfzll4f2JsVF+nqsXL7E0HApePo1631AAQERiaDkjIPH' +
    'c4uLhwTDgrrKci63/PrTf+orL/yCAL4FCobispNHDmZkpCcmRmwm8veHDxEREenp6RkHc+BJ/JcU9f2N63e6n9Y3CgYoBOBPE9kA' +
    'zrsJABRc4RQUgQc4fep0VuaB/ftTd8RFhYf5+m7wgCRvW1h0fMohUgOA4XO/vXv3LvcupA4VD29UcrmV9+69tVYf7O/v7fwrNXIZ' +
    '3ZsFwDD5SBPyQtDedAtM39H31/YeYXlKIQB/ntpa2h7UVlRxLxaVcQoKis6dzjl1hgBwYH9q0q7dcbGRoaHh4VFRsbuTUvfv3//l' +
    '4awTJ07kX7jEKeKSu9xbu3i8ppb29t+acRgc7O99/ryvu7v7x3S1j+ro6Lhz52nzE96NlrauXuo/V+93DtD2gJiyvKzsSkFRUSH4' +
    'gFNZhzO/JIuAqXuT4uNjY+N2/mUXmP/AgQOHDp84fTovD4IFp7Ssrub2g7Znjc+6/kiyPkj9N+j9zgHaeDVVZMc393wRp6ygMC/n' +
    'xKkTh2kEDhxIS01JSkkFweeZhw9nnQL/UMApLbpyoYRTWVPNq+W1/XeY8D8XgJ76xsabNTUVN2sgChSQfX/5p3POnMgCBIABGPUH' +
    '6A8HDh3NOnriVE7e+aKCAhIuii4BMzze/TY07wceAjobnz28f6O6tqakgFPGIbt98vNOnM6BYuDoSCQAAiD25+TAV88UFhbQ+8SL' +
    'Csurvquura1tRPN+4ACgEAAUAoBCAFAIAAoBQCEAKAQAhQCgEAAUAoBCAFAIAAoBQCEAKAQAhQCgEAAUAoBCAFAIAAoBQCEAKAQA' +
    'hQCgEAAUAoBCAFAIAAoBQCEAKAQAhQCgEAAEAF8CBACFAKAQABQCgEIAUAgACgFAIQAoBACFAKAQABQCgEIAUAgACgFAIQAoBACF' +
    'AKAQABQCgEIAUAgACgFAIQAoBACFAKAQABQCgEIAUAgACgFAIQAoBACFAKAQABQCgEIAUAgACgFAIQAoBACFAKAQABQCgEIAUAgA' +
    'CgFAIQAoBACFAKAQABQCgEIAUAgACgFAIQAoBACFAKAQABQCgEIAUAgACgFAIQAoBACFAKAQABQCgEIAUAgACgFAIQAoBACFAKAQ' +
    'ABQCgEIAUAgACgFAIQAoBACFAKAQABQCgEIAEAB8CRAAFAKAQgBQCAAKAUAhACgEAIUAoBAAFAKAQgBQCAAKAUAhACgEAIUAoBAA' +
    'FAKAQgBQCAAKAUAhACgEAIUAoBAAFAKAQgBQCAAKAUAhACgEAIUAoBAAFAKAQgBQCAAKAUAhACgEAIUAoBAAFAKAQgBQCAAKAUAh' +
    'ACgEAIUAoBAAFAKAQgBQCAAKAUAhACgEAIUAoBAAFAKAQgBQCAAKAUAhACgEAIUAoBAAFAKAQgBQCABq9Pr/AdsCSy3GgOyZAAAA' +
    'AElFTkSuQmCC', 'base64'),
  '/apple-touch-icon.png': Buffer.from(
    'iVBORw0KGgoAAAANSUhEUgAAALQAAAC0CAMAAAAKE/YAAAADAFBMVEX+/dX+/Mb//rr/+rb289X58bn687H57rD/+aT+85758Kz+' +
    '8Zn676f67KT76pr+64f655T65JDw47H25ZH85Yb64oL54IL833f43Hz31n7k1qrs1Y362W/51mv60mT10Wb4zWP4zFn1xlr4xVD1' +
    'wE3yvkvzu0/zt0fqy4PqwnbruFfvtkPWx5/UvorauHrGuZzssUnurz3oqkTrqDXnozjnojDknjPinDHQrnTbrVjYo0/emzq/r4ay' +
    'pYnCnmKsnn7gmC/flCbXlTnWkjPXjyrSjTDQiSnRhBzBllTDjkaulWmvjlrKhS3Jgie8hkGshk7HfyPDfinDfCPBeCC9eSe8dSKu' +
    'fUCudjS8cRm4cR+0cCCrcC6zaxmoaCGqZRmpXw6ZjnaSg2mSfV+edUGebTaNck57cWGbZy6fYh+eXxmZXx+MZzyKXzV5ZEllYl+Y' +
    'WhiVVhaSWRyTVhaUVRWRVBaRURCEWC6KUhmJThRzVzpxTzFbV1BWTkaFSxKERg16RxV3RBJsRyhyQxd1QhJ0QhR0QhJrQh51QRFy' +
    'QRNuPxVvOxBnOhNmNRBWRzZXPShaNBVTMhlDRUg/PD1FNSozMzZYLhJPLRNLLRZMLBJKKxNHKhU/LCMzLCsmLDhGJhM/JBY5Ixc5' +
    'HxU0JB00IRcyIBYyHhYqIyMuHxctHhcoHRspHBglGxkoGBgmExchICYiGhkfGh0hGRkgGRkfGRsgGBkfGBsfGBkeGBofFxkeFxoe' +
    'FxkgExkXHisZGB8dFxoYFx0cFhoZFhsVFh4YFRoWFRsTFRwQFR8WFBwUFBwUFBsTFBwTFBsSFB0SFBwSFBsPFB8WExsSEx0RExwP' +
    'Ex8QEx0PEh0QExwNEyENEx0OEh0MEx8MEh0LEh0KEyAJEiEJEiAJEh8IEyITERsMER4KER4KEB4JESEJER8JER4JEB4IESAIER8I' +
    'ER4IEB8IEB4HER8HECAHEB8HEB4GEB4ODxwIDx4HDx8HDx4HDx0GDyAGDx4GDx0UDRoPDRsLDhwHDh0qkMCbAAAUg0lEQVR42u2a' +
    'CzyUafvHHUpSEnLKOeTMytmWKMlZU8ghcj5EmYRQTlttyCFEhRA5RCEVO2+yjhWatiwbkdrSyWz2P/Pmnd07xv96RttuNe1upf3/' +
    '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' +
    'lgAAAABJRU5ErkJggg==', 'base64'),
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

function emptyDb() { return { users: [], punches: [], corrections: [], sessions: [], audit: [], settings: { companyLocation: null } }; }
let db;
try { db = JSON.parse(fs.readFileSync(DB_FILE, 'utf8')); } catch { db = emptyDb(); }
for (const k of ['users', 'punches', 'corrections', 'sessions', 'audit']) if (!Array.isArray(db[k])) db[k] = [];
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
    scheduleStart: u.scheduleStart || '08:00', scheduleEnd: u.scheduleEnd || '18:00',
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

function daySummary(user, dateStr, includeLocation = false) {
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
      time: partsInTz(new Date(p.at)).time.slice(0, 5), at: p.at, corrected: !!p.corrected,
      hasPhoto: !!p.photo, photoUrl: p.photo ? `/api/punch-photo?id=${p.id}` : null,
      inconsistency: p.location ? (p.location.inconsistency || null) : null,
      inconsistencyLabel: p.location && p.location.inconsistency ? INCONSISTENCY_LABELS[p.location.inconsistency] : null,
      location: includeLocation && p.location ? p.location : null })),
    inconsistencies: punches.filter(p => p.location && p.location.inconsistency)
      .map(p => p.location.inconsistency),
    workedMinutes: Math.round(worked), worked: fmtMinutes(worked), lateMinutes: late };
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
  const days = []; let totalWorked = 0, totalLate = 0, absences = 0, presentDays = 0, inconsistencyCount = 0;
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
    days.push({ ...summary, weekday, weekdayLabel: WEEKDAY_LABELS[weekday], isWorkday, isRestDay, absent });
  }
  const weekStarts = [...new Set(days.map(day => weekStartOf(day.date)))];
  const weeks = weekStarts.map(start => weeklySummary(user, start));
  const overtimeMinutes = weeks.reduce((sum, week) => sum + week.overtimeMinutes, 0);
  const weeksOverLimit = weeks.filter(week => week.overLimit).length;
  return { user: publicUser(user), month, days, weeks,
    totals: { workedMinutes: totalWorked, worked: fmtMinutes(totalWorked),
      lateMinutes: totalLate, absences, presentDays, workedDays: presentDays,
      restDays: restDayCount, scheduledWorkDays, overtimeMinutes,
      overtime: fmtMinutes(overtimeMinutes), weeksOverLimit, inconsistencies: inconsistencyCount } };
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
<link rel="apple-touch-icon" sizes="180x180" href="/apple-touch-icon.png?v1">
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
        scheduleStart: '08:00', scheduleEnd: '18:00', restDays: [...DEFAULT_REST_DAYS], workdays: [1, 2, 3, 4, 5], createdAt: nowIso() };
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
      const photo = parsePunchPhoto(body.photo);
      if (photo.error) return send(res, 400, { error: photo.error });
      /* Portaria 671: o registro nunca é bloqueado por localização.
         Fora do raio, sem GPS ou sem configuração, registra e marca inconsistência. */
      const location = assessPunchLocation(companyLocation(), body.location);
      const punchId = id();
      const photoFile = `${punchId}.${photo.ext}`;
      fs.writeFileSync(path.join(PHOTOS_DIR, photoFile), photo.buffer, { mode: 0o600 });
      const punch = { id: punchId, userId: me.id, type, at: now.toISOString(), source: 'web',
        location,
        photo: { file: photoFile, mime: photo.mime, size: photo.buffer.length,
          sha256: crypto.createHash('sha256').update(photo.buffer).digest('hex') } };
      db.punches.push(punch);
      const where = location.distanceMeters !== null ? `a ${location.distanceMeters} m da empresa` : 'sem distância calculada';
      audit(me.id, 'punch', `${me.name} bateu ${PUNCH_LABELS[type]} às ${today.time} de ${today.date} (com foto, ${where})` +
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
        today: daySummary(me, today.date), nextPunch: nextPunchType(me.id, today.date) });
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
        scheduleStart: /^\d{2}:\d{2}$/.test(body.scheduleStart || '') ? body.scheduleStart : '08:00',
        scheduleEnd: /^\d{2}:\d{2}$/.test(body.scheduleEnd || '') ? body.scheduleEnd : '18:00',
        restDays, workdays, createdAt: nowIso() };
      db.users.push(user); audit(me.id, 'user.create', `${me.name} cadastrou ${name} (${email}); folgas: ${restDays.map(d => WEEKDAY_LABELS[d]).join(' e ')}`); saveNow();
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
      const csvCell = value => {
        const text = String(value ?? '');
        return /[;"\r\n]/.test(text) ? `"${text.replace(/"/g, '""')}"` : text;
      };
      const csvRow = values => values.map(csvCell).join(';');
      const reports = db.users.map(user => monthReport(user, month, true));
      const lines = ['RELATÓRIO MENSAL DO PONTO — SS CAPITAL PRIME', `mes;${month}`, '',
        'BATIDAS DO MÊS',
        'funcionario;email;data;dia_semana;tipo_dia;entrada;saida_almoco;volta_almoco;saida;horas_trabalhadas;atraso_min;falta;batida_corrigida;distancia_maxima_empresa_m;inconsistencias'];
      for (const report of reports) {
        const user = report.user;
        for (const day of report.days) {
          const t = type => { const p = day.punches.find(x => x.type === type); return p ? p.time : ''; };
          lines.push(csvRow([user.name, user.email, day.date, day.weekdayLabel,
            day.isRestDay ? 'FOLGA' : 'TRABALHO', t('entrada'), t('saida_almoco'), t('volta_almoco'), t('saida'),
            day.worked, day.lateMinutes, day.absent ? 'SIM' : '',
            day.punches.some(p => p.corrected) ? 'SIM' : '',
            day.punches.reduce((max, p) => Math.max(max, p.location && p.location.distanceMeters ? p.location.distanceMeters : 0), 0) || '',
            [...new Set(day.inconsistencies)].join(' + ')]));
        }
      }
      lines.push('', 'RESUMO DO MÊS PARA O CONTADOR',
        'funcionario;email;mes;folgas_definidas;dias_previstos;dias_trabalhados;folgas_no_mes;faltas;atraso_min;horas_no_mes;horas_extras_semana;semanas_acima_do_limite;inconsistencias_no_mes');
      for (const report of reports) {
        const t = report.totals;
        lines.push(csvRow([report.user.name, report.user.email, month,
          report.user.restDayLabels.join(' e '), t.scheduledWorkDays, t.workedDays, t.restDays,
          t.absences, t.lateMinutes, t.worked, t.overtime, t.weeksOverLimit, t.inconsistencies]));
      }
      lines.push('', 'HORAS POR SEMANA (segunda a domingo)',
        'funcionario;email;semana_inicio;semana_fim;horas_na_semana;limite_semanal;horas_extras;alerta_limite');
      for (const report of reports) {
        for (const week of report.weeks) {
          lines.push(csvRow([report.user.name, report.user.email, week.start, week.end,
            week.worked, week.limit, week.overtime, week.overLimit ? 'ACIMA DO LIMITE' : '']));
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
module.exports = { server, PUNCH_TYPES, PUNCH_LABELS, WEEKDAY_LABELS, fmtMinutes, partsInTz, weeklyLimitMinutes, normalizeRestDays, parsePunchPhoto, MAX_PHOTO_BYTES, distanceMeters, normalizeCompanyLocation, parsePunchLocation, assessPunchLocation, INCONSISTENCY_LABELS, DEFAULT_RADIUS_METERS };

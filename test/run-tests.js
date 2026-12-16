'use strict';
/* Testes automatizados do Ponto SS — sobe o servidor numa porta temporária
   com banco descartável e exercita o fluxo completo pela API. */
const { spawn } = require('child_process');
const fs = require('fs');
const os = require('os');
const path = require('path');

const PORT = 3399;
const BASE = `http://127.0.0.1:${PORT}`;
const dataDir = fs.mkdtempSync(path.join(os.tmpdir(), 'ponto-ss-test-'));
process.env.PONTO_DATA_DIR = dataDir;
const { weeklyLimitMinutes, normalizeRestDays } = require('../server.js');
let passed = 0, failed = 0;

function check(name, cond, extra = '') {
  if (cond) { passed++; console.log(`  ok - ${name}`); }
  else { failed++; console.log(`  FALHOU - ${name} ${extra}`); }
}
async function req(method, pathname, { body, cookie } = {}) {
  const res = await fetch(BASE + pathname, {
    method,
    headers: { 'Content-Type': 'application/json', 'X-Ponto': '1', ...(cookie ? { Cookie: cookie } : {}) },
    body: body ? JSON.stringify(body) : undefined,
  });
  const text = await res.text();
  let json = null; try { json = JSON.parse(text); } catch {}
  const setCookie = res.headers.get('set-cookie') || '';
  return { status: res.status, json, text, cookie: setCookie.split(';')[0] };
}
const sleep = ms => new Promise(r => setTimeout(r, ms));

(async () => {
  const server = spawn(process.execPath, [path.join(__dirname, '..', 'server.js')], {
    env: { ...process.env, PORT: String(PORT), PONTO_DATA_DIR: dataDir },
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  let serverLog = '';
  server.stdout.on('data', d => { serverLog += d; });
  server.stderr.on('data', d => { serverLog += d; });

  try {
    for (let i = 0; i < 50; i++) {
      try { const r = await fetch(BASE + '/api/state'); if (r.ok) break; } catch {}
      await sleep(100);
    }

    console.log('Ponto SS Capital Prime — testes');
    check('limite semanal é 42h até 15/12/2027', weeklyLimitMinutes('2027-12-15') === 42 * 60);
    check('limite semanal é 40h a partir de 16/12/2027', weeklyLimitMinutes('2027-12-16') === 40 * 60);
    check('escala 5x2 exige exatamente 2 folgas', normalizeRestDays([0, 6]).join() === '0,6' && normalizeRestDays([0]) === null && normalizeRestDays([1, 1]) === null);

    let r = await req('GET', '/api/state');
    check('estado inicial pede setup', r.json.needsSetup === true);
    check('sem login não bate ponto', (await req('POST', '/api/punch', { body: {} })).status === 401);

    r = await req('POST', '/api/setup', { body: { name: 'Gestor Teste', email: 'gestor@teste.com', password: 'curta' } });
    check('setup rejeita senha curta', r.status === 400);

    r = await req('POST', '/api/setup', { body: { name: 'Gestor Teste', email: 'gestor@teste.com', password: 'senha-do-gestor-123' } });
    check('setup cria gestor', r.status === 201 && r.json.me.role === 'manager');
    const managerCookie = r.cookie;
    check('setup entrega cookie de sessão', managerCookie.startsWith('ponto_session='));

    r = await req('POST', '/api/setup', { body: { name: 'Outro', email: 'outro@teste.com', password: 'senha-do-outro-123' } });
    check('segundo setup é bloqueado', r.status === 409);

    r = await req('POST', '/api/users', { cookie: managerCookie, body: { name: 'Vendedora Teste', email: 'vendedora@teste.com', password: 'senha-inicial-1', scheduleStart: '08:00', scheduleEnd: '18:00', restDays: [0, 6] } });
    check('gestor cadastra funcionário', r.status === 201 && r.json.user.role === 'employee');
    const employeeId = r.json.user.id;
    check('funcionário nasce na escala 5x2 com 2 folgas', JSON.stringify(r.json.user.restDays) === '[0,6]' && r.json.user.workdays.length === 5);
    r = await req('POST', '/api/users', { cookie: managerCookie, body: { name: 'Sem Folga', email: 'semfolga@teste.com', password: 'senha-inicial-1', restDays: [6] } });
    check('cadastro com 1 folga é bloqueado', r.status === 400);
    r = await req('POST', '/api/users/rest-days', { cookie: managerCookie, body: { userId: employeeId, restDays: [0, 1] } });
    check('gestor define os 2 dias de folga', r.status === 200 && JSON.stringify(r.json.user.restDays) === '[0,1]');
    r = await req('POST', '/api/users/rest-days', { cookie: managerCookie, body: { userId: employeeId, restDays: [2, 2] } });
    check('folgas repetidas são bloqueadas', r.status === 400);
    r = await req('POST', '/api/users/rest-days', { cookie: managerCookie, body: { userId: employeeId, restDays: [0, 6] } });
    check('gestor restaura folgas domingo e sábado', r.status === 200);

    r = await req('POST', '/api/users', { cookie: managerCookie, body: { name: 'Dup', email: 'vendedora@teste.com', password: 'senha-inicial-1' } });
    check('e-mail duplicado é bloqueado', r.status === 409);

    r = await req('POST', '/api/login', { body: { email: 'vendedora@teste.com', password: 'errada' } });
    check('login com senha errada falha', r.status === 401);

    r = await req('POST', '/api/login', { body: { email: 'vendedora@teste.com', password: 'senha-inicial-1' } });
    check('funcionário faz login', r.status === 200);
    const empCookie = r.cookie;

    r = await req('POST', '/api/users', { cookie: empCookie, body: { name: 'X', email: 'x@teste.com', password: 'senha-inicial-1' } });
    check('funcionário não cadastra funcionário', r.status === 403);
    r = await req('GET', '/api/today', { cookie: empCookie });
    check('funcionário não vê equipe', r.status === 403);

    const types = [];
    for (let i = 0; i < 4; i++) {
      r = await req('POST', '/api/punch', { cookie: empCookie, body: {} });
      types.push(r.json.punch && r.json.punch.type);
      check(`batida ${i + 1} registrada (${types[i]})`, r.status === 201);
    }
    check('sequência entrada→almoço→volta→saída',
      JSON.stringify(types) === JSON.stringify(['entrada', 'saida_almoco', 'volta_almoco', 'saida']));
    r = await req('POST', '/api/punch', { cookie: empCookie, body: {} });
    check('5ª batida no dia é bloqueada', r.status === 409);

    r = await req('DELETE', '/api/punches/qualquer', { cookie: managerCookie });
    check('apagar batida é proibido (405)', r.status === 405);
    r = await req('POST', '/api/punch/editar', { cookie: managerCookie, body: {} });
    check('editar batida é proibido (405)', r.status === 405);

    r = await req('GET', '/api/report', { cookie: empCookie });
    check('funcionário vê o próprio relatório', r.status === 200 && r.json.reports.length === 1);
    const today = r.json.reports[0].days.find(d => d.punches.length === 4);
    check('relatório mostra as 4 batidas de hoje', !!today);
    const entradaId = today.punches.find(p => p.type === 'entrada').id;

    r = await req('POST', '/api/corrections', { cookie: managerCookie, body: { punchId: entradaId, correctedAt: new Date().toISOString(), justification: '' } });
    check('correção sem justificativa é bloqueada', r.status === 400);
    r = await req('POST', '/api/corrections', { cookie: empCookie, body: { punchId: entradaId, correctedAt: new Date().toISOString(), justification: 'motivo válido aqui' } });
    check('funcionário não corrige batida', r.status === 403);
    r = await req('POST', '/api/corrections', { cookie: managerCookie, body: { punchId: entradaId, correctedAt: new Date(Date.now() - 3600e3).toISOString(), justification: 'Bateu com atraso por falha no celular' } });
    check('gestor corrige com justificativa', r.status === 201);

    r = await req('GET', '/api/report?userId=' + employeeId, { cookie: managerCookie });
    const corrected = r.json.reports[0].days.flatMap(d => d.punches).find(p => p.id === entradaId);
    check('relatório marca batida corrigida', corrected && corrected.corrected === true);

    r = await req('POST', '/api/corrections', { cookie: managerCookie, body: { punchId: entradaId, correctedAt: new Date(Date.now() - 50 * 3600e3).toISOString(), justification: 'Teste de alerta de jornada semanal' } });
    check('correção para teste de horas extras registrada', r.status === 201);
    r = await req('GET', '/api/report?userId=' + employeeId, { cookie: managerCookie });
    const rep = r.json.reports[0];
    check('relatório traz dias trabalhados e folgas', rep.totals.workedDays >= 1 && rep.totals.restDays >= 8 && rep.totals.scheduledWorkDays >= 20);
    check('relatório traz horas por semana', Array.isArray(rep.weeks) && rep.weeks.length >= 4 && rep.weeks.every(w => w.limitMinutes === 42 * 60 || w.limitMinutes === 40 * 60));
    check('semana acima do limite gera alerta e hora extra', rep.totals.weeksOverLimit >= 1 && rep.totals.overtimeMinutes > 0 && rep.weeks.some(w => w.overLimit));
    check('dias de folga marcados no relatório', rep.days.some(d => d.isRestDay) && rep.days.filter(d => d.isRestDay).every(d => !d.absent));

    r = await req('GET', '/api/audit', { cookie: managerCookie });
    check('auditoria registra a correção', r.json.audit.some(a => a.action === 'correction'));
    check('auditoria registra as batidas', r.json.audit.filter(a => a.action === 'punch').length === 4);

    r = await req('GET', '/api/export.csv', { cookie: managerCookie });
    check('CSV exporta com cabeçalho', r.status === 200 && r.text.includes('funcionario;email;data'));
    check('CSV contém a funcionária', r.text.includes('vendedora@teste.com'));
    check('CSV traz resumo para o contador', r.text.includes('RESUMO DO MÊS PARA O CONTADOR') && r.text.includes('dias_trabalhados') && r.text.includes('horas_extras_semana'));
    check('CSV traz horas por semana e alerta', r.text.includes('HORAS POR SEMANA') && r.text.includes('ACIMA DO LIMITE'));
    check('CSV marca folgas', r.text.includes('FOLGA') && r.text.includes('domingo e sábado'));
    r = await req('GET', '/api/export.csv', { cookie: empCookie });
    check('funcionário não exporta CSV', r.status === 403);

    r = await req('GET', '/api/today', { cookie: managerCookie });
    check('gestor vê resumo da equipe hoje', r.status === 200 && r.json.rows.length === 2);

    r = await req('POST', '/api/users/toggle', { cookie: managerCookie, body: { userId: employeeId } });
    check('gestor desativa funcionário', r.status === 200 && r.json.user.active === false);
    r = await req('POST', '/api/login', { body: { email: 'vendedora@teste.com', password: 'senha-inicial-1' } });
    check('funcionário desativado não entra', r.status === 401);

    const dbFile = JSON.parse(fs.readFileSync(path.join(dataDir, 'db.json'), 'utf8'));
    check('batidas originais continuam no banco (4)', dbFile.punches.length === 4);
    check('senha gravada com hash scrypt', dbFile.users.every(u => u.passwordHash.startsWith('scrypt$')));
    check('correções guardadas separadas da batida', dbFile.corrections.length === 2);

    r = await req('GET', '/');
    check('página inicial carrega', r.status === 200 && r.text.includes('PONTO ELETRÔNICO'));
    const logoRes = await fetch(BASE + '/logo.png');
    const logoBytes = Buffer.from(await logoRes.arrayBuffer());
    check('logo embutida responde como PNG', logoRes.status === 200 && logoRes.headers.get('content-type').includes('image/png') && logoBytes.subarray(0, 4).toString('hex') === '89504e47');
  } catch (err) {
    failed++;
    console.log('ERRO inesperado:', err.message);
    console.log(serverLog);
  } finally {
    server.kill();
    fs.rmSync(dataDir, { recursive: true, force: true });
  }

  console.log(`\n${passed} testes aprovados, ${failed} falhas`);
  process.exit(failed ? 1 : 0);
})();

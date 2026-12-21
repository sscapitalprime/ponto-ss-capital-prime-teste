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
const crypto = require('crypto');
/* integração com o CRM: teste nunca usa segredo/URL reais do ambiente —
   o servidor de teste sobe sem segredo (gatilho automático não chama nada)
   e as entregas são exercitadas contra um stub HTTP local */
delete process.env.SS_INTEGRATION_SECRET;
delete process.env.CRM_REPORT_URL;
const { weeklyLimitMinutes, normalizeRestDays, parsePunchPhoto, distanceMeters, normalizeCompanyLocation, parsePunchLocation, assessPunchLocation, DEFAULT_RADIUS_METERS, DEFAULT_SCHEDULE, LUNCH_MINUTES, lunchAssessment, expectedWorkMinutes, compensationForDay, compensationTotals, buildMonthCsv, buildCycleReportPayload, deliverCycleReport, getDb } = require('../server.js');
const PHOTO = 'data:image/jpeg;base64,' + Buffer.concat([Buffer.from([0xff,0xd8,0xff,0xe0]), Buffer.alloc(300, 7), Buffer.from([0xff,0xd9])]).toString('base64');
const COMPANY = { latitude: -3.8, longitude: -49.67 };
const NEAR = { latitude: -3.8005, longitude: -49.6705, accuracy: 12 }; // ~78 m
const FAR = { latitude: -3.81, longitude: -49.67, accuracy: 10 }; // ~1,1 km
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
    env: { ...process.env, PORT: String(PORT), PONTO_DATA_DIR: dataDir, SS_INTEGRATION_SECRET: '', CRM_REPORT_URL: '' },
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
    check('raio padrão da empresa é 150 m', DEFAULT_RADIUS_METERS === 150 && normalizeCompanyLocation(COMPANY).radiusMeters === 150);
    check('localização da empresa inválida é recusada', !!normalizeCompanyLocation({ latitude: 999, longitude: 0 }).error && !!normalizeCompanyLocation({ ...COMPANY, radiusMeters: 5 }).error);
    check('distância haversine: perto dentro, longe fora', distanceMeters(COMPANY, NEAR) < 150 && distanceMeters(COMPANY, FAR) > 1000);
    check('coordenada ausente/inválida vira null (não bloqueia)', parsePunchLocation(null) === null && parsePunchLocation({ latitude: 'x', longitude: 0 }) === null);
    check('assess: dentro do raio sem inconsistência', assessPunchLocation({ ...COMPANY, radiusMeters: 150 }, NEAR).inconsistency === null);
    check('assess: fora do raio marca FORA_DA_EMPRESA', assessPunchLocation({ ...COMPANY, radiusMeters: 150 }, FAR).inconsistency === 'FORA_DA_EMPRESA');
    check('assess: sem GPS marca SEM_LOCALIZACAO', assessPunchLocation({ ...COMPANY, radiusMeters: 150 }, null).inconsistency === 'SEM_LOCALIZACAO');
    check('assess: sem configuração marca LOCALIZACAO_NAO_CONFIGURADA', assessPunchLocation(null, NEAR).inconsistency === 'LOCALIZACAO_NAO_CONFIGURADA');

    /* saldo de compensação — exemplo do gestor: sábado (folga) 9h–10h30 = +1h30,
       compensado saindo 1h30 mais cedo OU entrando 1h30 mais tarde na semana.
       Jornada padrão 08:00–18:00, almoço flexível de 2h => esperadas
       8h (480 min) por dia, 40h na semana de segunda a sexta. */
    const comp = (over) => compensationForDay({ isRestDay: false, workedMinutes: 480, expectedMinutes: 480,
      punchTypes: ['entrada', 'saida_almoco', 'volta_almoco', 'saida'], date: '2026-11-09', today: '2026-11-30', ...over });
    const asDay = c => ({ compensationCounted: c.counted, compensationMinutes: c.minutes });
    check('horário padrão da casa: 08:00–18:00, almoço flexível de 2h, sem turma fixa',
      DEFAULT_SCHEDULE.start === '08:00' && DEFAULT_SCHEDULE.end === '18:00'
      && DEFAULT_SCHEDULE.lunchMinutes === 120 && LUNCH_MINUTES === 120);
    check('jornada esperada padrão = 8h/dia e 40h/semana (seg–sex)',
      expectedWorkMinutes({ scheduleStart: '08:00', scheduleEnd: '18:00' }) === 480
      && expectedWorkMinutes({}) * 5 === 40 * 60);
    check('almoço 11:00–13:00 num dia e 13:00–15:00 em outro: 2h nos dois, sem alerta',
      lunchAssessment('2026-11-09T14:00:00.000Z', '2026-11-09T16:00:00.000Z').minutes === 120
      && lunchAssessment('2026-11-09T14:00:00.000Z', '2026-11-09T16:00:00.000Z').alert === false
      && lunchAssessment('2026-11-10T16:00:00.000Z', '2026-11-10T18:00:00.000Z').minutes === 120
      && lunchAssessment('2026-11-10T16:00:00.000Z', '2026-11-10T18:00:00.000Z').alert === false);
    check('intervalo de almoço menor que 2h é marcado para conferência',
      lunchAssessment('2026-11-11T15:00:00.000Z', '2026-11-11T16:00:00.000Z').minutes === 60
      && lunchAssessment('2026-11-11T15:00:00.000Z', '2026-11-11T16:00:00.000Z').shortMinutes === 60
      && lunchAssessment('2026-11-11T15:00:00.000Z', '2026-11-11T16:00:00.000Z').alert === true
      && lunchAssessment(null, null).alert === false);
    check('jornada esperada nunca negativa', expectedWorkMinutes({ scheduleStart: '08:00', scheduleEnd: '08:30' }) === 0);
    const sabado = comp({ isRestDay: true, workedMinutes: 90, expectedMinutes: 0, punchTypes: ['entrada', 'saida'], date: '2026-11-07' });
    check('sábado 9h–10h30 gera saldo de +1h30', sabado.counted && sabado.minutes === 90);
    const sabadoAntigo = comp({ isRestDay: true, workedMinutes: 90, expectedMinutes: 0, punchTypes: ['entrada', 'saida_almoco'], date: '2026-11-07' });
    check('sábado curto antigo (2ª batida no almoço, dia passado) também gera +1h30', sabadoAntigo.counted && sabadoAntigo.minutes === 90);
    const saiuCedo = comp({ workedMinutes: 390 }); // 08–11 + 13–16:30 (almoço 11–13)
    check('sair 1h30 mais cedo abate 1h30 do saldo', saiuCedo.counted && saiuCedo.minutes === -90);
    check('sábado + sair mais cedo zera o saldo do mês',
      compensationTotals([asDay(sabado), asDay(saiuCedo)], '2026-11', '2026-11-30').compensationPendingMinutes === 0);
    const entrouTarde = comp({ workedMinutes: 390, date: '2026-11-10' }); // 09:30–13 + 15–18 (almoço 13–15)
    check('entrar 1h30 mais tarde também abate 1h30 e zera o saldo',
      entrouTarde.minutes === -90 && compensationTotals([asDay(sabado), asDay(entrouTarde)], '2026-11', '2026-11-30').compensationBalanceMinutes === 0);
    const falta = comp({ workedMinutes: 0, punchTypes: [] });
    check('falta não mexe no saldo', !falta.counted && falta.minutes === 0
      && compensationTotals([asDay(sabado), asDay(falta)], '2026-11', '2026-12-01').compensationPendingMinutes === 90);
    check('dia em andamento (só entrada, hoje) não distorce o saldo',
      !comp({ workedMinutes: 0, punchTypes: ['entrada'], date: '2026-11-30' }).counted);
    check('dia incompleto passado (voltou do almoço, sem saída) fica fora do saldo',
      !comp({ workedMinutes: 240, punchTypes: ['entrada', 'saida_almoco', 'volta_almoco'] }).counted);
    const mesFechado = compensationTotals([asDay(sabado)], '2026-11', '2026-12-01');
    check('mês fechando com saldo positivo gera alerta para o contador',
      mesFechado.compensationAlert === true && mesFechado.compensationPendingMinutes === 90
      && mesFechado.compensationPending === '1h30' && /contador/.test(mesFechado.compensationAlertLabel));
    const mesCorrente = compensationTotals([asDay(sabado)], '2026-11', '2026-11-30');
    check('mês corrente com saldo positivo mostra pendente sem alerta de fechamento',
      mesCorrente.compensationAlert === false && mesCorrente.compensationPendingMinutes === 90);
    check('totais do mês: gerado, compensado e saldo formatados',
      (() => { const t = compensationTotals([asDay(sabado), asDay(saiuCedo)], '2026-11', '2026-12-01');
        return t.compensationCreditMinutes === 90 && t.compensationCredit === '1h30'
          && t.compensationOffsetMinutes === 90 && t.compensationOffset === '1h30' && t.compensationAlert === false; })());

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
    check('funcionário nasce 08:00–18:00 com almoço flexível de 2h (sem turma fixa)',
      r.json.user.scheduleStart === '08:00' && r.json.user.scheduleEnd === '18:00'
      && r.json.user.lunchMinutes === 120 && !('lunchShift' in r.json.user));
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

    r = await req('POST', '/api/punch', { cookie: empCookie, body: {} });
    check('batida sem foto é recusada', r.status === 400 && /Foto obrigatória/.test(r.json.error));
    r = await req('POST', '/api/punch', { cookie: empCookie, body: { photo: 'data:image/jpeg;base64,' + Buffer.from('isto nao e imagem de verdade, so texto disfarcado de foto......').toString('base64') } });
    check('foto inválida (magic bytes) é recusada', r.status === 400 && /Foto inválida/.test(r.json.error));
    r = await req('POST', '/api/punch', { cookie: empCookie, body: { photo: 'foto-qualquer' } });
    check('foto fora do formato é recusada', r.status === 400);
    check('parsePunchPhoto aceita JPEG válido', !!parsePunchPhoto(PHOTO).buffer);
    check('parsePunchPhoto recusa foto gigante', !!parsePunchPhoto('data:image/jpeg;base64,' + Buffer.concat([Buffer.from([0xff,0xd8,0xff]), Buffer.alloc(1100000, 1)]).toString('base64')).error);

    r = await req('POST', '/api/punch', { cookie: empCookie, body: { photo: PHOTO, location: NEAR } });
    check('sem localização da empresa configurada, batida registra marcada', r.status === 201 && r.json.punch.type === 'entrada' && r.json.punch.inconsistency === 'LOCALIZACAO_NAO_CONFIGURADA' && !!r.json.warning);
    r = await req('POST', '/api/company-location', { cookie: empCookie, body: { ...COMPANY, radiusMeters: 150 } });
    check('funcionário não configura localização da empresa', r.status === 403);
    r = await req('POST', '/api/company-location', { cookie: managerCookie, body: { latitude: 999, longitude: 0 } });
    check('gestor não salva coordenada inválida', r.status === 400);
    r = await req('POST', '/api/company-location', { cookie: managerCookie, body: { ...COMPANY } });
    check('gestor configura empresa com raio padrão 150 m', r.status === 200 && r.json.companyLocation.radiusMeters === 150);
    r = await req('GET', '/api/state', { cookie: empCookie });
    check('funcionário sabe que localização está configurada, sem ver coordenadas', r.json.companyLocationConfigured === true && r.json.companyLocation === null);
    r = await req('POST', '/api/punch', { cookie: empCookie, body: { photo: PHOTO } });
    check('batida sem localização do celular registra marcada SEM_LOCALIZACAO', r.status === 201 && r.json.punch.type === 'saida_almoco' && r.json.punch.inconsistency === 'SEM_LOCALIZACAO' && !!r.json.warning);
    r = await req('POST', '/api/punch', { cookie: empCookie, body: { photo: PHOTO, location: { latitude: 999, longitude: 0 } } });
    check('batida com coordenada inválida registra marcada SEM_LOCALIZACAO', r.status === 201 && r.json.punch.type === 'volta_almoco' && r.json.punch.inconsistency === 'SEM_LOCALIZACAO');
    r = await req('POST', '/api/punch', { cookie: empCookie, body: { photo: PHOTO, location: FAR } });
    check('batida fora da empresa registra marcada FORA_DA_EMPRESA com distância', r.status === 201 && r.json.punch.type === 'saida' && r.json.punch.inconsistency === 'FORA_DA_EMPRESA' && r.json.punch.distanceMeters > 1000 && r.json.punch.radiusMeters === 150 && /fora da empresa/.test(r.json.warning));
    r = await req('POST', '/api/punch', { cookie: empCookie, body: { photo: PHOTO, location: NEAR } });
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
    check('batidas do relatório trazem foto', today.punches.every(p => p.hasPhoto && p.photoUrl));
    check('funcionário não vê coordenadas no próprio relatório', today.punches.every(p => p.location === null));
    check('relatório marca as 4 inconsistências do dia', JSON.stringify(today.inconsistencies) === JSON.stringify(['LOCALIZACAO_NAO_CONFIGURADA','SEM_LOCALIZACAO','SEM_LOCALIZACAO','FORA_DA_EMPRESA']));
    const photoUrl = today.punches.find(p => p.type === 'entrada').photoUrl;
    let photoRes = await fetch(BASE + photoUrl, { headers: { Cookie: empCookie } });
    check('funcionário vê a própria foto', photoRes.status === 200 && photoRes.headers.get('content-type').includes('image/jpeg'));
    photoRes = await fetch(BASE + photoUrl, { headers: { Cookie: managerCookie } });
    check('gestor vê a foto da batida', photoRes.status === 200);
    photoRes = await fetch(BASE + photoUrl);
    check('sem login não vê foto', photoRes.status === 401);
    r = await req('POST', '/api/users', { cookie: managerCookie, body: { name: 'Outra Teste', email: 'outra@teste.com', password: 'senha-inicial-2', restDays: [0, 6] } });
    r = await req('POST', '/api/login', { body: { email: 'outra@teste.com', password: 'senha-inicial-2' } });
    photoRes = await fetch(BASE + photoUrl, { headers: { Cookie: r.cookie } });
    check('funcionário não vê foto de outro', photoRes.status === 403);

    r = await req('POST', '/api/corrections', { cookie: managerCookie, body: { punchId: entradaId, correctedAt: new Date().toISOString(), justification: '' } });
    check('correção sem justificativa é bloqueada', r.status === 400);
    r = await req('POST', '/api/corrections', { cookie: empCookie, body: { punchId: entradaId, correctedAt: new Date().toISOString(), justification: 'motivo válido aqui' } });
    check('funcionário não corrige batida', r.status === 403);
    r = await req('POST', '/api/corrections', { cookie: managerCookie, body: { punchId: entradaId, correctedAt: new Date(Date.now() - 3600e3).toISOString(), justification: 'Bateu com atraso por falha no celular' } });
    check('gestor corrige com justificativa', r.status === 201);

    r = await req('GET', '/api/report?userId=' + employeeId, { cookie: managerCookie });
    const corrected = r.json.reports[0].days.flatMap(d => d.punches).find(p => p.id === entradaId);
    check('relatório marca batida corrigida', corrected && corrected.corrected === true);
    check('gestor vê localização e marca da batida', corrected.location && corrected.location.latitude === NEAR.latitude && corrected.inconsistency === 'LOCALIZACAO_NAO_CONFIGURADA');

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
    check('auditoria registra configuração da localização', r.json.audit.some(a => a.action === 'company-location'));

    r = await req('GET', '/api/export.csv', { cookie: managerCookie });
    check('CSV exporta com cabeçalho', r.status === 200 && r.text.includes('funcionario;email;data'));
    check('CSV contém a funcionária', r.text.includes('vendedora@teste.com'));
    check('CSV traz resumo para o contador', r.text.includes('RESUMO DO MÊS PARA O CONTADOR') && r.text.includes('dias_trabalhados') && r.text.includes('horas_extras_semana'));
    check('CSV traz horas por semana e alerta', r.text.includes('HORAS POR SEMANA') && r.text.includes('ACIMA DO LIMITE'));
    check('CSV marca folgas', r.text.includes('FOLGA') && r.text.includes('domingo e sábado'));
    check('CSV traz distância máxima da empresa', r.text.includes('distancia_maxima_empresa_m'));
    check('CSV marca FORA_DA_EMPRESA e demais inconsistências', r.text.includes('inconsistencias') && r.text.includes('FORA_DA_EMPRESA') && r.text.includes('SEM_LOCALIZACAO') && r.text.includes('LOCALIZACAO_NAO_CONFIGURADA'));
    check('CSV resumo traz inconsistências do mês', r.text.includes('inconsistencias_no_mes'));
    r = await req('GET', '/api/export.csv', { cookie: empCookie });
    check('funcionário não exporta CSV', r.status === 403);

    /* fechamento do ciclo no CRM: rotas manuais só do gestor; servidor de
       teste sem SS_INTEGRATION_SECRET -> pendente, sem chamar o CRM */
    r = await req('POST', '/api/cycle-report/send', { cookie: empCookie, body: { month: '2025-01' } });
    check('ciclo CRM: funcionário não envia fechamento', r.status === 403);
    r = await req('GET', '/api/cycle-report/status', { cookie: empCookie });
    check('ciclo CRM: funcionário não vê status de entrega', r.status === 403);
    r = await req('POST', '/api/cycle-report/send', { body: { month: '2025-01' } });
    check('ciclo CRM: sem login não envia fechamento', r.status === 401);
    r = await req('GET', '/api/cycle-report/status', { cookie: managerCookie });
    check('ciclo CRM: status do gestor mostra integração não configurada', r.status === 200 && r.json.configured === false && Array.isArray(r.json.deliveries));
    r = await req('POST', '/api/cycle-report/send', { cookie: managerCookie, body: { month: 'janeiro' } });
    check('ciclo CRM: mês inválido é recusado', r.status === 400);
    r = await req('POST', '/api/cycle-report/send', { cookie: managerCookie, body: { month: '2025-01' } });
    check('ciclo CRM: sem segredo, envio manual fica pendente sem chamar o CRM',
      r.status === 200 && r.json.ok === false && r.json.notConfigured === true && r.json.status === 'pendente'
      && r.json.error === 'Integração com o CRM não configurada no servidor (SS_INTEGRATION_SECRET).');
    r = await req('GET', '/api/cycle-report/status', { cookie: managerCookie });
    check('ciclo CRM: entrega pendente registrada no status',
      r.json.deliveries.some(d => d.cycle === '2025-01' && d.status === 'pendente' && d.attempts === 0 && /SS_INTEGRATION_SECRET/.test(d.lastError)));

    r = await req('GET', '/api/today', { cookie: managerCookie });
    check('gestor vê resumo da equipe hoje', r.status === 200 && r.json.rows.length === 3);
    check('equipe hoje traz fotos das batidas', r.json.rows.some(row => row.punches.length && row.punches.every(p => p.hasPhoto)));
    check('equipe hoje alerta inconsistências ao gestor', r.json.rows.some(row => row.inconsistencies && row.inconsistencies.includes('FORA_DA_EMPRESA')));
    check('equipe hoje traz distância da batida fora ao gestor', r.json.rows.some(row => row.punches.some(p => p.location && p.location.distanceMeters > 1000)));

    r = await req('POST', '/api/users/toggle', { cookie: managerCookie, body: { userId: employeeId } });
    check('gestor desativa funcionário', r.status === 200 && r.json.user.active === false);
    r = await req('POST', '/api/login', { body: { email: 'vendedora@teste.com', password: 'senha-inicial-1' } });
    check('funcionário desativado não entra', r.status === 401);

    const dbFile = JSON.parse(fs.readFileSync(path.join(dataDir, 'db.json'), 'utf8'));
    check('batidas originais continuam no banco (4)', dbFile.punches.length === 4);
    check('foto guardada ligada à batida com hash', dbFile.punches.every(p => p.photo && p.photo.sha256 && fs.existsSync(path.join(dataDir, 'photos', p.photo.file))));
    check('localização e marcas guardadas ligadas às batidas', JSON.stringify(dbFile.punches.map(p => p.location.inconsistency)) === JSON.stringify(['LOCALIZACAO_NAO_CONFIGURADA','SEM_LOCALIZACAO','SEM_LOCALIZACAO','FORA_DA_EMPRESA']) && dbFile.punches[3].location.distanceMeters > 1000);
    check('auditoria registra inconsistência da batida', dbFile.audit.some(a => a.action === 'punch' && /INCONSISTÊNCIA: FORA_DA_EMPRESA/.test(a.detail)));
    check('configuração da empresa guardada no banco', dbFile.settings.companyLocation.latitude === COMPANY.latitude && dbFile.settings.companyLocation.radiusMeters === 150);
    check('senha gravada com hash scrypt', dbFile.users.every(u => u.passwordHash.startsWith('scrypt$')));
    check('correções guardadas separadas da batida', dbFile.corrections.length === 2);

    r = await req('GET', '/');
    check('página inicial carrega', r.status === 200 && r.text.includes('PONTO ELETRÔNICO'));
    const logoRes = await fetch(BASE + '/logo.png');
    const logoBytes = Buffer.from(await logoRes.arrayBuffer());
    check('logo embutida responde como PNG', logoRes.status === 200 && logoRes.headers.get('content-type').includes('image/png') && logoBytes.subarray(0, 4).toString('hex') === '89504e47');

    /* PWA: instalar na tela inicial (manifest, ícones, service worker) */
    const pngSize = buf => [buf.readUInt32BE(16), buf.readUInt32BE(20)];
    const manRes = await fetch(BASE + '/manifest.webmanifest');
    const manifest = await manRes.json();
    check('PWA: manifest responde como manifest+json', manRes.status === 200 && manRes.headers.get('content-type').includes('application/manifest+json'));
    check('PWA: manifest nome, curto, standalone, start/scope e cores da marca',
      manifest.name === 'Ponto — SS Capital Prime' && manifest.short_name === 'Ponto SS'
      && manifest.display === 'standalone' && manifest.start_url === '/' && manifest.scope === '/'
      && manifest.theme_color === '#060f1e' && manifest.background_color === '#060f1e');
    check('PWA: manifest tem ícones 192, 512 e maskable',
      manifest.icons.some(i => i.sizes === '192x192' && i.purpose === 'any')
      && manifest.icons.some(i => i.sizes === '512x512' && i.purpose === 'any')
      && manifest.icons.some(i => i.sizes === '512x512' && i.purpose === 'maskable'));
    for (const icon of manifest.icons) {
      const ir = await fetch(BASE + icon.src);
      const ib = Buffer.from(await ir.arrayBuffer());
      const [w, h] = pngSize(ib);
      check(`PWA: ícone ${icon.sizes} ${icon.purpose} é PNG do tamanho certo, cache forte`,
        ir.status === 200 && ir.headers.get('content-type').includes('image/png')
        && ib.subarray(0, 4).toString('hex') === '89504e47'
        && `${w}x${h}` === icon.sizes
        && (ir.headers.get('cache-control') || '').includes('immutable'));
    }
    const appleRes = await fetch(BASE + '/apple-touch-icon.png?v2');
    const appleBytes = Buffer.from(await appleRes.arrayBuffer());
    check('PWA: apple-touch-icon 180x180 PNG', appleRes.status === 200
      && appleRes.headers.get('content-type').includes('image/png')
      && pngSize(appleBytes).join('x') === '180x180');
    const swRes = await fetch(BASE + '/sw.js');
    const sw = await swRes.text();
    check('PWA: sw.js responde JS sem prender versão velha (no-cache)',
      swRes.status === 200 && swRes.headers.get('content-type').includes('text/javascript')
      && (swRes.headers.get('cache-control') || '').includes('no-cache')
      && swRes.headers.get('service-worker-allowed') === '/');
    check('PWA: SW cache-first só nos estáticos versionados',
      sw.includes("const CACHE_NAME = 'ponto-ss-static-v2'")
      && sw.includes("'/icons/icon-192.png?v2'") && sw.includes("'/icons/icon-maskable-512.png?v2'")
      && sw.includes('STATIC_ASSETS.includes(url.pathname + url.search)'));
    check('PWA: SW nunca cacheia API/batida/foto e POST vai direto na rede',
      sw.includes("if (request.method !== 'GET') return;")
      && sw.includes("if (url.pathname.startsWith('/api/')) return;")
      && !sw.includes('/api/punch') && !sw.includes('sync'));
    check('PWA: SW navegação network-first, página nunca do cache',
      sw.includes("if (request.mode === 'navigate')") && sw.includes('event.respondWith(fetch(request))'));
    check('PWA: SW atualiza sem prender versão velha (skipWaiting + limpa cache antigo)',
      sw.includes('self.skipWaiting()') && sw.includes('caches.delete(k)') && sw.includes('self.clients.claim()'));
    check('PWA: ícone diferenciado do CRM (faixa PONTO, versão v2 no manifest)',
      manifest.icons.every(i => i.src.endsWith('?v2')));
    const headRes = await fetch(BASE + '/manifest.webmanifest', { method: 'HEAD' });
    check('PWA: HEAD do manifest responde 200 sem corpo', headRes.status === 200 && (await headRes.text()) === '');

    /* trava de código de acesso (ACCESS_CODE): servidor extra com código de teste */
    const gateDir = fs.mkdtempSync(path.join(os.tmpdir(), 'ponto-gate-'));
    const gate = spawn(process.execPath, [path.join(__dirname, '..', 'server.js')], {
      env: { ...process.env, PORT: '3398', PONTO_DATA_DIR: gateDir, ACCESS_CODE: 'codigo-teste-123', SS_INTEGRATION_SECRET: '', CRM_REPORT_URL: '' },
      stdio: ['ignore', 'pipe', 'pipe'],
    });
    try {
      const G = 'http://127.0.0.1:3398';
      for (let i = 0; i < 50; i++) { try { const r0 = await fetch(G + '/'); if (r0.ok) break; } catch {} await sleep(100); }
      let gr = await fetch(G + '/'); let gt = await gr.text();
      check('com ACCESS_CODE: tela pede o código', gt.includes('Código de acesso') && !gt.includes('PONTO ELETRÔNICO'));
      gr = await fetch(G + '/api/state');
      check('com ACCESS_CODE: API bloqueada sem código', gr.status === 401 && (await gr.json()).accessCodeRequired === true);
      gr = await fetch(G + '/logo.png');
      check('com ACCESS_CODE: logo da tela do código abre', gr.status === 200);
      gr = await fetch(G + '/manifest.webmanifest');
      check('com ACCESS_CODE: manifest abre para instalar, sem liberar dado', gr.status === 200 && (await gr.json()).short_name === 'Ponto SS');
      gr = await fetch(G + '/sw.js');
      check('com ACCESS_CODE: service worker abre para instalar', gr.status === 200);
      gr = await fetch(G + '/icons/icon-192.png?v2');
      check('com ACCESS_CODE: ícone abre para instalar', gr.status === 200);
      gr = await fetch(G + '/api/punch', { method: 'POST', headers: { 'Content-Type': 'application/json', 'X-Ponto': '1' }, body: '{}' });
      check('com ACCESS_CODE: batida continua travada sem código', gr.status === 401);
      gr = await fetch(G + '/access-code', { method: 'POST', headers: { 'Content-Type': 'application/x-www-form-urlencoded' }, body: 'code=errado', redirect: 'manual' });
      check('código errado é recusado sem vazar', gr.status === 401 && !(await gr.text()).includes('codigo-teste-123'));
      gr = await fetch(G + '/access-code', { method: 'POST', headers: { 'Content-Type': 'application/x-www-form-urlencoded' }, body: 'code=codigo-teste-123', redirect: 'manual' });
      const gateCookie = (gr.headers.get('set-cookie') || '').split(';')[0];
      check('código certo grava cookie HttpOnly de 180 dias', gr.status === 303 && gateCookie.startsWith('ss_access=') && (gr.headers.get('set-cookie') || '').includes('HttpOnly') && (gr.headers.get('set-cookie') || '').includes('Max-Age=15552000'));
      gr = await fetch(G + '/api/state', { headers: { Cookie: gateCookie } });
      check('com cookie do código a API abre', gr.status === 200);
      gr = await fetch(G + '/api/state', { headers: { Cookie: 'ss_access=9999999999999.forjado' } });
      check('cookie forjado não abre', gr.status === 401);
      for (let i = 0; i < 9; i++) await fetch(G + '/access-code', { method: 'POST', headers: { 'Content-Type': 'application/x-www-form-urlencoded' }, body: 'code=errado' + i, redirect: 'manual' });
      gr = await fetch(G + '/access-code', { method: 'POST', headers: { 'Content-Type': 'application/x-www-form-urlencoded' }, body: 'code=errado-final', redirect: 'manual' });
      check('rate limit nas tentativas do código', gr.status === 429);
    } finally { gate.kill(); fs.rmSync(gateDir, { recursive: true, force: true }); }

    /* folga curta pela API: 2ª batida encerra o dia como saída (sem almoço) */
    const todayWeekday = { Sun: 0, Mon: 1, Tue: 2, Wed: 3, Thu: 4, Fri: 5, Sat: 6 }[
      new Intl.DateTimeFormat('en-US', { timeZone: 'America/Belem', weekday: 'short' }).format(new Date())];
    r = await req('POST', '/api/users', { cookie: managerCookie, body: { name: 'Folga Curta', email: 'folgacurta@teste.com', password: 'senha-inicial-3', scheduleStart: '08:00', scheduleEnd: '18:00', restDays: [todayWeekday, (todayWeekday + 1) % 7] } });
    const folgaId = r.json.user.id;
    r = await req('POST', '/api/login', { body: { email: 'folgacurta@teste.com', password: 'senha-inicial-3' } });
    const folgaCookie = r.cookie;
    r = await req('POST', '/api/punch', { cookie: folgaCookie, body: { photo: PHOTO, location: NEAR, closeDay: true } });
    check('encerrar sem almoço na 1ª batida é recusado', r.status === 400);
    r = await req('POST', '/api/punch', { cookie: folgaCookie, body: { photo: PHOTO, location: NEAR } });
    check('folga curta: entrada registrada', r.status === 201 && r.json.punch.type === 'entrada' && r.json.canCloseDay === true);
    r = await req('GET', '/api/state', { cookie: folgaCookie });
    check('estado oferece encerrar o dia na folga curta', r.json.canCloseDay === true && r.json.nextPunch === 'saida_almoco');
    r = await req('POST', '/api/punch', { cookie: folgaCookie, body: { photo: PHOTO, location: NEAR, closeDay: true } });
    check('folga curta: 2ª batida encerra como saída', r.status === 201 && r.json.punch.type === 'saida' && r.json.nextPunch === null);
    r = await req('POST', '/api/punch', { cookie: folgaCookie, body: { photo: PHOTO, location: NEAR } });
    check('depois de encerrar a folga curta não bate mais', r.status === 409);
    r = await req('GET', '/api/report?userId=' + folgaId, { cookie: managerCookie });
    const folgaDay = r.json.reports[0].days.find(d => d.punches.length === 2);
    check('relatório da folga curta conta o saldo do dia encerrado',
      !!folgaDay && folgaDay.isRestDay && folgaDay.compensationCounted === true && folgaDay.compensationMinutes === folgaDay.workedMinutes);

    /* integração do saldo: banco semeado de novembro/2026 (mês já fechado).
       Compensou: sábado 07/11 9h–10h30 (+1h30), segunda 09/11 saiu 1h30 mais
       cedo (−1h30), terça 10/11 falta (não mexe), quarta 11/11 jornada cheia.
       Não compensou: sábado 07/11 9h–10h30 no registro antigo (saída p/ almoço)
       e segunda cheia => fecha o mês com +1h30 e alerta. Horas em UTC (Belem = UTC−3). */
    const compDir = fs.mkdtempSync(path.join(os.tmpdir(), 'ponto-comp-'));
    const hash = pw => { const salt = crypto.randomBytes(16).toString('hex');
      return `scrypt$${salt}$${crypto.scryptSync(pw, salt, 64).toString('hex')}`; };
    const mkUser = (name, email, role) => ({ id: crypto.randomUUID(), name, email, passwordHash: hash('senha-comp-123'),
      role, active: true, scheduleStart: '08:00', scheduleEnd: '18:00',
      restDays: [0, 6], workdays: [1, 2, 3, 4, 5],
      createdAt: '2026-11-01T12:00:00.000Z' });
    const gestorComp = mkUser('Gestor Comp', 'gestor-comp@teste.com', 'manager');
    const compensou = mkUser('Compensou Teste', 'compensou@teste.com', 'employee');
    const naoCompensou = mkUser('Nao Compensou Teste', 'naocompensou@teste.com', 'employee');
    const flexivel = mkUser('Almoço Flexível Teste', 'flexivel@teste.com', 'employee');
    const punch = (user, type, at) => ({ id: crypto.randomUUID(), userId: user.id, type, at, source: 'web',
      location: { latitude: null, longitude: null, accuracy: null, distanceMeters: null, radiusMeters: 150, inconsistency: null },
      photo: { file: 'seed.jpg', mime: 'image/jpeg', size: 100, sha256: 'seed' } });
    const punches = [
      punch(compensou, 'entrada', '2026-11-07T12:00:00.000Z'), punch(compensou, 'saida', '2026-11-07T13:30:00.000Z'),
      punch(compensou, 'entrada', '2026-11-09T11:00:00.000Z'), punch(compensou, 'saida_almoco', '2026-11-09T14:00:00.000Z'),
      punch(compensou, 'volta_almoco', '2026-11-09T16:00:00.000Z'), punch(compensou, 'saida', '2026-11-09T19:30:00.000Z'),
      punch(compensou, 'entrada', '2026-11-11T11:00:00.000Z'), punch(compensou, 'saida_almoco', '2026-11-11T14:00:00.000Z'),
      punch(compensou, 'volta_almoco', '2026-11-11T16:00:00.000Z'), punch(compensou, 'saida', '2026-11-11T21:00:00.000Z'),
      punch(naoCompensou, 'entrada', '2026-11-07T12:00:00.000Z'), punch(naoCompensou, 'saida_almoco', '2026-11-07T13:30:00.000Z'),
      punch(naoCompensou, 'entrada', '2026-11-09T11:00:00.000Z'), punch(naoCompensou, 'saida_almoco', '2026-11-09T14:00:00.000Z'),
      punch(naoCompensou, 'volta_almoco', '2026-11-09T16:00:00.000Z'), punch(naoCompensou, 'saida', '2026-11-09T21:00:00.000Z'),
      /* mesmo vendedor, almoço flexível: segunda 11:00–13:00, terça 13:00–15:00,
         quarta só 12:00–13:00 (intervalo curto, para conferência) — Belem = UTC−3 */
      punch(flexivel, 'entrada', '2026-11-09T11:00:00.000Z'), punch(flexivel, 'saida_almoco', '2026-11-09T14:00:00.000Z'),
      punch(flexivel, 'volta_almoco', '2026-11-09T16:00:00.000Z'), punch(flexivel, 'saida', '2026-11-09T21:00:00.000Z'),
      punch(flexivel, 'entrada', '2026-11-10T11:00:00.000Z'), punch(flexivel, 'saida_almoco', '2026-11-10T16:00:00.000Z'),
      punch(flexivel, 'volta_almoco', '2026-11-10T18:00:00.000Z'), punch(flexivel, 'saida', '2026-11-10T21:00:00.000Z'),
      punch(flexivel, 'entrada', '2026-11-11T11:00:00.000Z'), punch(flexivel, 'saida_almoco', '2026-11-11T15:00:00.000Z'),
      punch(flexivel, 'volta_almoco', '2026-11-11T16:00:00.000Z'), punch(flexivel, 'saida', '2026-11-11T21:00:00.000Z'),
    ];
    fs.writeFileSync(path.join(compDir, 'db.json'), JSON.stringify(
      { users: [gestorComp, compensou, naoCompensou, flexivel], punches, corrections: [], sessions: [], audit: [], settings: { companyLocation: null } }));
    const compServer = spawn(process.execPath, [path.join(__dirname, '..', 'server.js')], {
      env: { ...process.env, PORT: '3397', PONTO_DATA_DIR: compDir, SS_INTEGRATION_SECRET: '', CRM_REPORT_URL: '' }, stdio: ['ignore', 'pipe', 'pipe'] });
    try {
      const C = 'http://127.0.0.1:3397';
      for (let i = 0; i < 50; i++) { try { const r0 = await fetch(C + '/api/state'); if (r0.ok) break; } catch {} await sleep(100); }
      const login = await fetch(C + '/api/login', { method: 'POST',
        headers: { 'Content-Type': 'application/json', 'X-Ponto': '1' },
        body: JSON.stringify({ email: 'gestor-comp@teste.com', password: 'senha-comp-123' }) });
      const compCookie = (login.headers.get('set-cookie') || '').split(';')[0];
      const repRes = await fetch(C + '/api/report?month=2026-11', { headers: { Cookie: compCookie } });
      const reports = (await repRes.json()).reports;
      const repA = reports.find(x => x.user.email === 'compensou@teste.com');
      const repB = reports.find(x => x.user.email === 'naocompensou@teste.com');
      const dayA = d => repA.days.find(x => x.date === d);
      check('integração: sábado 9h–10h30 no relatório = +90 min de saldo',
        dayA('2026-11-07').compensationMinutes === 90 && dayA('2026-11-07').compensation === '+1h30');
      check('integração: sair 1h30 mais cedo na segunda = −90 min',
        dayA('2026-11-09').compensationMinutes === -90 && dayA('2026-11-09').compensation === '-1h30');
      check('integração: falta de terça não entra no saldo',
        dayA('2026-11-10').absent === true && dayA('2026-11-10').compensationCounted === false);
      check('integração: quem compensou fecha o mês zerado, sem alerta',
        repA.totals.compensationCreditMinutes === 90 && repA.totals.compensationOffsetMinutes === 90
        && repA.totals.compensationPendingMinutes === 0 && repA.totals.compensationAlert === false);
      check('integração: quem não compensou fecha com 1h30 e alerta ao contador',
        repB.totals.compensationPendingMinutes === 90 && repB.totals.compensationPending === '1h30'
        && repB.totals.compensationAlert === true && /contador/.test(repB.totals.compensationAlertLabel));
      const repF = reports.find(x => x.user.email === 'flexivel@teste.com');
      const dayF = d => repF.days.find(x => x.date === d);
      check('integração: mesmo vendedor almoçando 11–13h num dia = 8h, sem atraso/alerta',
        dayF('2026-11-09').workedMinutes === 480 && dayF('2026-11-09').lunchMinutes === 120
        && dayF('2026-11-09').lateMinutes === 0 && dayF('2026-11-09').lunchAlert === false
        && dayF('2026-11-09').compensationMinutes === 0);
      check('integração: mesmo vendedor almoçando 13–15h em outro dia = 8h, sem atraso/alerta',
        dayF('2026-11-10').workedMinutes === 480 && dayF('2026-11-10').lunchMinutes === 120
        && dayF('2026-11-10').lateMinutes === 0 && dayF('2026-11-10').lunchAlert === false
        && dayF('2026-11-10').compensationMinutes === 0);
      check('integração: intervalo de 1h aparece para conferência, sem bloquear',
        dayF('2026-11-11').lunchMinutes === 60 && dayF('2026-11-11').lunchAlert === true
        && dayF('2026-11-11').lunchShortMinutes === 60
        && repF.totals.lunchShortDays === 1 && repF.totals.lunchShortMinutes === 60);
      const csvRes = await fetch(C + '/api/export.csv?month=2026-11', { headers: { Cookie: compCookie } });
      const csv = await csvRes.text();
      check('CSV traz colunas de saldo sem quebrar as existentes',
        csv.includes('funcionario;email;data') && csv.includes('saldo_compensacao_min;saldo_compensacao')
        && csv.includes('saldo_a_compensar_min;saldo_a_compensar;alerta_saldo_compensacao'));
      check('CSV traz intervalo de almoço e alerta de intervalo menor que 2h',
        csv.includes('intervalo_almoco_min;alerta_intervalo_almoco')
        && csv.includes('INTERVALO DE ALMOÇO MENOR QUE 2H'));
      check('CSV marca alerta de saldo positivo não compensado',
        csv.includes('SALDO POSITIVO NÃO COMPENSADO') && csv.includes('CONFERIR COM O CONTADOR'));
      check('CSV traz saldo do sábado e compensado no mês',
        csv.includes(';90;+1h30') && csv.includes('compensado_no_mes'));
    } finally { compServer.kill(); fs.rmSync(compDir, { recursive: true, force: true }); }
    /* integração ponto -> CRM: payload e entrega contra stub HTTP local.
       Semeia o banco em memória deste processo (getDb) — o servidor de
       teste já cumpriu seu papel e o banco descartável é apagado no fim. */
    const http = require('http');
    const dbMem = getDb();
    const mkCycleUser = (name, email, role) => ({ id: 'u-' + email, name, email, role, active: true,
      scheduleStart: '08:00', scheduleEnd: '18:00', restDays: [0, 6], workdays: [1, 2, 3, 4, 5] });
    const empMem = mkCycleUser('Funcionária Ciclo', 'ciclo@teste.com', 'employee');
    dbMem.users.push(mkCycleUser('Gestor Ciclo', 'gestor-ciclo@teste.com', 'manager'), empMem);
    const punchMem = (type, at, inconsistency) => ({ id: 'p-' + type, userId: empMem.id, type, at,
      source: 'web', location: { latitude: -3.81, longitude: -49.67, accuracy: 10,
        distanceMeters: inconsistency ? 1100 : 50, radiusMeters: 150, inconsistency }, photo: null });
    /* 2026-11-02 (segunda) almoço 11:00-13:00: 08:00-11:00 e 13:00-18:00 em America/Belem = 8h */
    dbMem.punches.push(
      punchMem('entrada', '2026-11-02T11:00:00.000Z', 'FORA_DA_EMPRESA'),
      punchMem('saida_almoco', '2026-11-02T14:00:00.000Z', null),
      punchMem('volta_almoco', '2026-11-02T16:00:00.000Z', null),
      punchMem('saida', '2026-11-02T21:00:00.000Z', null));

    const payload = buildCycleReportPayload('2026-11');
    check('ciclo CRM: payload segue o protocolo (cycle/source/fileName)',
      payload.cycle === '2026-11' && payload.source === 'ponto' && payload.fileName === 'ponto-2026-11.csv'
      && !isNaN(new Date(payload.generatedAt)));
    check('ciclo CRM: payload summary soma a equipe',
      payload.summary.employees === 2 && payload.summary.workedMinutes === 480 && payload.summary.worked === '8h00'
      && payload.summary.inconsistencies === 1 && payload.summary.absences > 0);
    check('ciclo CRM: payload traz inconsistência detalhada com rótulo',
      payload.summary.inconsistencyDetails.length === 1
      && payload.summary.inconsistencyDetails[0].employeeName === 'Funcionária Ciclo'
      && payload.summary.inconsistencyDetails[0].date === '2026-11-02'
      && payload.summary.inconsistencyDetails[0].type === 'FORA_DA_EMPRESA'
      && payload.summary.inconsistencyDetails[0].label === 'Fora da empresa');
    const empPayload = payload.employees.find(e => e.email === 'ciclo@teste.com');
    check('ciclo CRM: payload por funcionário completo',
      !!empPayload && empPayload.worked === '8h00' && empPayload.workedMinutes === 480
      && empPayload.presentDays === 1 && empPayload.scheduledWorkDays > 0 && empPayload.restDays > 0
      && empPayload.inconsistencies === 1 && empPayload.overtimeMinutes === 0);
    check('ciclo CRM: CSV do payload íntegro, com BOM e idêntico ao export',
      payload.csv.startsWith('\uFEFF') && payload.csv.includes('funcionario;email;data')
      && payload.csv.includes('ciclo@teste.com') && payload.csv.includes('RESUMO DO MÊS PARA O CONTADOR')
      && payload.csv === buildMonthCsv('2026-11'));
    check('ciclo CRM: CSV do payload mantém colunas de saldo de compensação',
      payload.csv.includes('saldo_compensacao_min;saldo_compensacao')
      && payload.csv.includes('saldo_a_compensar_min;saldo_a_compensar;alerta_saldo_compensacao'));

    let stubMode = 201, stubHits = 0, stubLast = null;
    const stub = http.createServer((reqStub, resStub) => {
      const chunks = [];
      reqStub.on('data', c => chunks.push(c));
      reqStub.on('end', () => {
        stubHits++;
        stubLast = { method: reqStub.method, url: reqStub.url, headers: reqStub.headers,
          body: JSON.parse(Buffer.concat(chunks).toString('utf8')) };
        resStub.writeHead(stubMode, { 'Content-Type': 'application/json' });
        resStub.end(JSON.stringify(stubMode === 200 ? { duplicate: true } : stubMode === 201 ? { ok: true } : { error: 'recusado' }));
      });
    });
    await new Promise(resolve => stub.listen(0, '127.0.0.1', resolve));
    const stubUrl = `http://127.0.0.1:${stub.address().port}/api/integracao/ponto-relatorio`;
    const SECRET = 'segredo-de-teste-123456';
    try {
      let d = await deliverCycleReport('2026-11', { url: stubUrl, secret: SECRET, actorId: 'u-gestor' });
      check('ciclo CRM: entrega ok grava enviado', d.ok === true && d.status === 'enviado' && d.duplicate === false
        && dbMem.crmDeliveries.find(x => x.cycle === '2026-11').status === 'enviado'
        && dbMem.crmDeliveries.find(x => x.cycle === '2026-11').attempts === 1
        && !!dbMem.crmDeliveries.find(x => x.cycle === '2026-11').sentAt);
      check('ciclo CRM: stub recebeu POST do protocolo com segredo no header',
        stubHits === 1 && stubLast.method === 'POST' && stubLast.url === '/api/integracao/ponto-relatorio'
        && stubLast.headers['content-type'] === 'application/json'
        && stubLast.headers['x-ss-integration-secret'] === SECRET
        && stubLast.body.cycle === '2026-11' && stubLast.body.source === 'ponto'
        && stubLast.body.csv.startsWith('\uFEFF') && stubLast.body.summary.employees === 2);
      d = await deliverCycleReport('2026-11', { url: stubUrl, secret: SECRET });
      check('ciclo CRM: já enviado não duplica sem force', d.ok === true && d.skipped === true && stubHits === 1);
      stubMode = 200;
      d = await deliverCycleReport('2026-11', { url: stubUrl, secret: SECRET, force: true });
      check('ciclo CRM: reenvio manual com force aceita duplicate do CRM',
        d.ok === true && d.status === 'enviado' && d.duplicate === true && stubHits === 2
        && dbMem.crmDeliveries.find(x => x.cycle === '2026-11').attempts === 2);
      d = await deliverCycleReport('2026-10', { url: stubUrl, secret: '' });
      check('ciclo CRM: sem segredo não chama e fica pendente',
        d.ok === false && d.notConfigured === true && d.status === 'pendente' && stubHits === 2
        && dbMem.crmDeliveries.find(x => x.cycle === '2026-10').status === 'pendente'
        && dbMem.crmDeliveries.find(x => x.cycle === '2026-10').attempts === 0);
      d = await deliverCycleReport('2026-10', { url: stubUrl, secret: 'curto', force: true });
      check('ciclo CRM: segredo curto (<16) também não chama', d.ok === false && d.notConfigured === true && stubHits === 2);
      stubMode = 401;
      d = await deliverCycleReport('2026-09', { url: stubUrl, secret: SECRET });
      check('ciclo CRM: erro HTTP 401 registra erro sem vazar o segredo',
        d.ok === false && d.status === 'erro' && /401/.test(d.error) && !d.error.includes(SECRET)
        && dbMem.crmDeliveries.find(x => x.cycle === '2026-09').status === 'erro'
        && dbMem.crmDeliveries.find(x => x.cycle === '2026-09').attempts === 1);
      stubMode = 503;
      d = await deliverCycleReport('2026-08', { url: stubUrl, secret: SECRET });
      check('ciclo CRM: erro HTTP 503 registra erro amigável', d.ok === false && d.status === 'erro' && /503/.test(d.error));
      d = await deliverCycleReport('2026-07', { url: 'http://127.0.0.1:1/api/integracao/ponto-relatorio', secret: SECRET });
      check('ciclo CRM: falha de rede registra erro sem derrubar', d.ok === false && d.status === 'erro'
        && dbMem.crmDeliveries.find(x => x.cycle === '2026-07').status === 'erro');
      check('ciclo CRM: auditoria generated/sent/error registrada',
        ['cycle-report.generated', 'cycle-report.sent', 'cycle-report.error']
          .every(action => dbMem.audit.some(a => a.action === action))
        && !dbMem.audit.some(a => (a.detail || '').includes(SECRET)));
    } finally { stub.close(); }

    /* auto-configuração no mesmo servidor: SS_INTEGRATION_SECRET AUSENTE
       + PONTO_DATA_DIR explícito => chave criada sozinha no arquivo
       compartilhado irmão das pastas de dados (o CRM, com a pasta irmã,
       lê o mesmo arquivo). Variável vazia segue desligando sem criar
       arquivo. Entrega conferida contra stub que captura o header. */
    {
      const http2 = require('http');
      let autoStubLast = null;
      const autoStub = http2.createServer((reqStub, resStub) => {
        const chunks = [];
        reqStub.on('data', c => chunks.push(c));
        reqStub.on('end', () => {
          autoStubLast = { headers: reqStub.headers };
          resStub.writeHead(201, { 'Content-Type': 'application/json' });
          resStub.end(JSON.stringify({ ok: true }));
        });
      });
      await new Promise(resolve => autoStub.listen(0, '127.0.0.1', resolve));
      const autoStubUrl = `http://127.0.0.1:${autoStub.address().port}/api/integracao/ponto-relatorio`;
      const spawnPonto = (port, dataDirPath, secretEnv) => {
        const childEnv = { ...process.env, PORT: String(port), PONTO_DATA_DIR: dataDirPath,
          ACCESS_CODE: '', CRM_REPORT_URL: autoStubUrl, SS_INTEGRATION_SECRET_FILE: '' };
        if (secretEnv === undefined) delete childEnv.SS_INTEGRATION_SECRET;
        else childEnv.SS_INTEGRATION_SECRET = secretEnv;
        const child = spawn(process.execPath, [path.join(__dirname, '..', 'server.js')],
          { env: childEnv, stdio: ['ignore', 'pipe', 'pipe'] });
        child.log = '';
        child.stdout.on('data', d => { child.log += d; });
        child.stderr.on('data', d => { child.log += d; });
        return child;
      };
      const waitPonto = async (port) => {
        for (let i = 0; i < 50; i++) {
          try { const r0 = await fetch(`http://127.0.0.1:${port}/api/state`); if (r0.ok) return; } catch {}
          await sleep(100);
        }
        throw new Error('ponto extra não subiu na porta ' + port);
      };
      const setupGestor = async (port) => {
        const r0 = await fetch(`http://127.0.0.1:${port}/api/setup`, {
          method: 'POST', headers: { 'Content-Type': 'application/json', 'X-Ponto': '1' },
          body: JSON.stringify({ name: 'Gestor Auto', email: 'gestor-auto@teste.com', password: 'senha-gestor-auto-123' }),
        });
        await r0.text();
        return (r0.headers.get('set-cookie') || '').split(';')[0];
      };
      const autoParent = fs.mkdtempSync(path.join(os.tmpdir(), 'ss-auto-ponto-'));
      const autoSecretFile = path.join(autoParent, 'ss-integration-secret');
      try {
        const offChild = spawnPonto(3395, path.join(autoParent, 'data-ponto'), '');
        try {
          await waitPonto(3395);
          const offCookie = await setupGestor(3395);
          const st = await (await fetch('http://127.0.0.1:3395/api/cycle-report/status',
            { headers: { Cookie: offCookie } })).json();
          check('auto: variável vazia desliga (configured:false) e não cria arquivo',
            st.configured === false && !fs.existsSync(autoSecretFile));
        } finally { offChild.kill(); await sleep(200); }

        const autoChild = spawnPonto(3396, path.join(autoParent, 'data-ponto'), undefined);
        try {
          await waitPonto(3396);
          const loginRes = await fetch('http://127.0.0.1:3396/api/login', {
            method: 'POST', headers: { 'Content-Type': 'application/json', 'X-Ponto': '1' },
            body: JSON.stringify({ email: 'gestor-auto@teste.com', password: 'senha-gestor-auto-123' }),
          });
          await loginRes.text();
          const autoCookie = (loginRes.headers.get('set-cookie') || '').split(';')[0];
          const st = await (await fetch('http://127.0.0.1:3396/api/cycle-report/status',
            { headers: { Cookie: autoCookie } })).json();
          check('auto: sem variável, status mostra integração configurada',
            st.configured === true);
          const fileSecret = fs.readFileSync(autoSecretFile, 'utf8').trim();
          check('auto: arquivo compartilhado irmão criado 0600 com segredo forte',
            (fs.statSync(autoSecretFile).mode & 0o777) === 0o600
            && fileSecret.length >= 32 && !/\s/.test(fileSecret));
          const sendRes = await fetch('http://127.0.0.1:3396/api/cycle-report/send', {
            method: 'POST',
            headers: { 'Content-Type': 'application/json', 'X-Ponto': '1', Cookie: autoCookie },
            body: JSON.stringify({ month: '2026-11' }),
          });
          const sendJson = await sendRes.json();
          check('auto: entrega usa o segredo do arquivo compartilhado (header igual)',
            sendRes.status === 200 && sendJson.ok === true && sendJson.status === 'enviado'
            && autoStubLast && autoStubLast.headers['x-ss-integration-secret'] === fileSecret);
          check('auto: segredo não vaza na resposta nem no log do servidor',
            !JSON.stringify(sendJson).includes(fileSecret)
            && !autoChild.log.includes(fileSecret));
        } finally { autoChild.kill(); await sleep(200); }
      } finally {
        autoStub.close();
        fs.rmSync(autoParent, { recursive: true, force: true });
      }
    }
  } catch (err) {
    failed++;
    console.log('ERRO inesperado:', err.message);
    console.log(serverLog);
  } finally {
    server.kill();
    fs.rmSync(dataDir, { recursive: true, force: true });
  }

  /* câmera normal, sem espelho: o iOS espelha a frontal sozinho, então a
     página desfaz só no iOS (prévia e foto salva); o caminho reserva do
     seletor de foto não inverte nada. */
  const page = fs.readFileSync(path.join(__dirname, '..', 'public', 'index.html'), 'utf8');
  check('câmera: desfaz o espelho do iOS na prévia', page.includes("classList.toggle('unmirror', IS_IOS)") && page.includes('video.unmirror{transform:scaleX(-1)}'));
  check('câmera: foto salva desfaz o espelho do iOS', page.includes('video.videoHeight, IS_IOS)'));
  check('câmera: seletor de foto reserva sem inversão', page.includes('shrinkToDataUrl(img, img.naturalWidth, img.naturalHeight)'));
  check('PWA: página tem manifest, theme-color e metas Apple',
    page.includes('<link rel="manifest" href="/manifest.webmanifest">')
    && page.includes('<meta name="theme-color" content="#060f1e">')
    && page.includes('<meta name="apple-mobile-web-app-capable" content="yes">')
    && page.includes('<meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">')
    && page.includes('<meta name="apple-mobile-web-app-title" content="Ponto SS">')
    && page.includes('<link rel="apple-touch-icon" sizes="180x180" href="/apple-touch-icon.png?v2">'));
  check('PWA: página registra o service worker no escopo /',
    page.includes("navigator.serviceWorker.register('/sw.js', { scope: '/' })"));
  check('página oferece encerrar folga curta sem almoço', page.includes('closeDayBtn') && page.includes('folga curta, sem almoço') && page.includes('closeDay: punchCloseDay'));
  check('relatório da página mostra saldo a compensar e alerta', page.includes('Saldo de compensação') && page.includes('saldo a compensar') && page.includes('compensationAlertLabel'));
  check('página de cadastro nasce 08:00–18:00 com almoço flexível de 2h, sem turma fixa',
    page.includes('id="nu-start" type="time" value="08:00"')
    && page.includes('id="nu-end" type="time" value="18:00"')
    && page.includes('almoço flexível de 2h')
    && !page.includes('nu-lunch-shift') && !page.includes('Plantão A') && !page.includes('Plantão B'));
  check('ciclo CRM: relatório mensal tem botão de fechar ciclo e status',
    page.includes('Fechar ciclo e enviar ao CRM') && page.includes("post('/api/cycle-report/send', { month })")
    && page.includes("api('/api/cycle-report/status')") && page.includes('id="cycleStatus"'));

  console.log(`\n${passed} testes aprovados, ${failed} falhas`);
  process.exit(failed ? 1 : 0);
})();

# Ponto Eletrônico — SS Capital Prime

Primeira versão de teste do ponto eletrônico da SS Capital Prime Empreendimentos,
**separado do CRM** — a ligação entre os dois é o envio automático do relatório
de fim de ciclo (resumo + CSV) do ponto para a aba Administrativa do CRM.

Node puro, zero dependências — mesmo padrão do CRM.

## O que já funciona

- **Primeiro acesso:** quem entra primeiro cria a conta de gestor (senha mínima de 12 caracteres).
- **Gestor cadastra funcionários** com e-mail de login, senha inicial, horário previsto
  de entrada/saída, tipo (funcionário ou gestor) e os **2 dias de folga da escala 5x2**
  (padrão domingo e sábado; pode alterar depois, com registro em auditoria).
  Pode desativar/ativar sem apagar histórico.
- **Bater ponto** pelo celular ou computador: entrada → saída para o almoço → volta → saída,
  sempre nessa ordem, com **data e hora do servidor** (o funcionário não escolhe a hora).
- **Foto obrigatória na batida:** ao bater, abre a câmera frontal (com seletor de foto
  como reserva), a foto é reduzida no aparelho (máx. ~640px, JPEG) e enviada junto.
  Sem foto, a batida é recusada. O servidor valida a imagem pelos magic bytes
  (JPEG/PNG de verdade) e pelo tamanho (máx. 1 MB), guarda a foto privada em
  `data/photos/` ligada à batida, com hash SHA-256. O gestor vê a foto de cada
  batida em "Equipe hoje" e no relatório; o funcionário vê só as próprias.
- **Geolocalização sem bloquear o registro (Portaria 671):** na aba **Empresa**, o
  gestor configura latitude/longitude da empresa e o raio de referência em metros
  (padrão **150 m**, entre 20 e 5000 m), podendo tocar em "Usar minha localização
  atual" estando dentro da empresa. A batida **nunca é recusada por localização**:
  dentro do raio entra normal; fora do raio, sem GPS/coordenada inválida ou sem
  configuração da empresa, ela é **registrada com foto, hora e localização** e
  marcada como inconsistência (`FORA_DA_EMPRESA`, `SEM_LOCALIZACAO` ou
  `LOCALIZACAO_NAO_CONFIGURADA`), com aviso ao funcionário e alerta ao gestor em
  "Equipe hoje", no relatório mensal e no CSV do contador (distância e marca).
  Coordenadas, precisão, distância, raio e marca ficam guardados na batida
  imutável e na auditoria. O funcionário não vê as coordenadas da empresa.
  Configurar/alterar a localização fica na auditoria.
- **Registro imutável:** batida não pode ser editada nem apagada — não existe essa função.
  Correção só pelo gestor, como **registro novo com justificativa obrigatória**; a batida
  original continua guardada e o relatório marca a corrigida com `*`.
- **Trilha de auditoria:** login, batidas, cadastro, correção e exportação ficam registrados.
- **Escala 5x2:** dois dias de repouso por semana por funcionário, definidos pelo gestor.
  Jornada máxima semanal considerada: **42h até 15/12/2027** e **40h a partir de
  16/12/2027**. Semana de segunda a domingo; numa semana que cruza a virada, vale o
  limite vigente no domingo.
- **Relatório mensal para o contador** por funcionário: dias trabalhados, dias previstos,
  folgas no mês, batidas do dia, horas trabalhadas, **horas por semana com alerta
  "ACIMA DO LIMITE"**, horas extras semanais (acima do limite), atrasos
  (tolerância de 5 minutos na entrada) e faltas nos dias previstos de trabalho.
- **Exportação CSV completa** do mês (abre no Excel) para o contador, em três blocos:
  batidas do mês (com FOLGA/TRABALHO), resumo do mês e horas por semana com alerta.
- **Fechamento do ciclo no CRM (integração ponto → CRM):** ao subir o servidor e
  de hora em hora, o ponto gera o relatório do **mês anterior** (resumo da equipe,
  inconsistências e o mesmo CSV do contador) e envia ao CRM; falha fica registrada
  e tenta de novo na próxima conferência, sem travar o ponto. O gestor também pode
  fechar/reenviar na mão em **Relatório do mês → "Fechar ciclo e enviar ao CRM"**
  (mês selecionado; o CRM é idempotente e não duplica ciclo já recebido). Cada
  entrega fica registrada (`enviado`/`pendente`/`erro`, tentativas, último erro)
  e na auditoria. A chave da integração se resolve sozinha quando ponto e CRM
  estão **no mesmo servidor** (oficial): sem `SS_INTEGRATION_SECRET` definida e
  com `PONTO_DATA_DIR` explícito, ela vive no arquivo compartilhado irmão das
  pastas de dados (`ss-integration-secret`, permissão 0600), criado na primeira
  chamada — nenhum passo manual. Em **servidores separados**, definir
  `SS_INTEGRATION_SECRET` (mín. 16 caracteres) com **o mesmo valor no ponto e
  no CRM, só no ambiente**. Variável definida vazia/curta desliga a integração:
  nada é enviado e o ciclo fica `pendente` com aviso na tela do relatório.
- **Logo embutida em base64 no `server.js`** (rota `/logo.png`), porque o push pelo
  conector não sobe binário. Para trocar a logo, regenere o bloco marcado a partir de
  `public/logo.png`.
- **PWA (instalar na tela inicial):** manifest (`/manifest.webmanifest`, nome
  "Ponto — SS Capital Prime", curto "Ponto SS", `standalone`, azul-marinho
  `#060f1e`), ícones 192/512 + maskable e apple-touch-icon 180 gerados do símbolo
  SS da logo, embutidos em base64 no `server.js` com cache forte versionado, e
  service worker (`/sw.js`) seguro: cache-first **só** nos estáticos versionados,
  navegação network-first e **nunca** cacheia API, batidas, fotos ou páginas —
  bater ponto continua exigindo online, com foto e localização, e POST vai direto
  para a rede (sem fila offline, sem fingir registro). Manifest/ícones/SW ficam
  fora da trava `ACCESS_CODE` para dar para instalar; API e telas continuam
  travadas. Para trocar os ícones, regenere os blocos base64 e suba a
  `PWA_VERSION` no `server.js` (descarta o cache antigo no aparelho).
- Senhas com hash **scrypt**, sessão por cookie HttpOnly, bloqueio após tentativas
  repetidas de login, visual preto/dourado/azul-marinho da SS, leve no celular.

## Como rodar local

```bash
cd ~/workspace/ponto-ss-capital-prime
node server.js
# abrir http://localhost:3210
```

Testes automatizados (banco descartável, não mexe nos dados reais):

```bash
node test/run-tests.js
```

Variáveis de ambiente:

| Variável | Para quê |
|---|---|
| `PORT` | Porta do servidor (padrão 3210) |
| `PONTO_DATA_DIR` | Pasta do banco `db.json` (padrão `./data`) |
| `ACCESS_CODE` | Se definida, trava o link inteiro com código de acesso único da empresa (mesmo código do CRM): tela de código antes de qualquer tela/API, cookie assinado HttpOnly de 180 dias, rate limit nas tentativas |
| `PONTO_SETUP_TOKEN` | Se definida, o primeiro acesso exige esse token (trava opcional para o link oficial) |
| `SS_INTEGRATION_SECRET` | Segredo da integração ponto → CRM — nunca no código. **Mesmo servidor**: não definir (chave automática no arquivo compartilhado irmão de `PONTO_DATA_DIR`). **Servidores separados**: mesmo valor (mín. 16 caracteres) no ponto e no CRM, só no ambiente. Vazia/curta = desligada, ciclo fica pendente |
| `SS_INTEGRATION_SECRET_FILE` | Opcional: caminho do arquivo da chave automática, se o padrão não servir |
| `CRM_REPORT_URL` | Opcional: endereço que recebe o relatório do ciclo no CRM (padrão `http://127.0.0.1:3000/api/integracao/ponto-relatorio`) |

## Limites desta versão — ler antes do uso oficial

**Esta é uma versão de teste. Ela não promete conformidade legal completa.**

- O registro eletrônico de ponto no Brasil segue a **Portaria 671/2021 do MTE**
  (tipos de REP, comprovante ao trabalhador, arquivos AFD/AEJ, assinatura, etc.).
  Esta versão **ainda não implementa** esses requisitos formais.
- Antes de usar como registro oficial de jornada/folha, é obrigatória a **conferência
  com o contador e/ou advogado trabalhista** da empresa: enquadramento do sistema,
  acordo/convenção coletiva, regras de tolerância, banco de horas, horas extras,
  adicional noturno, atestados e faltas justificadas (ainda não tratados aqui).
- Faltas aqui = dia previsto de trabalho (fora das 2 folgas) sem batida. **Atestado médico e justificativa de falta**
  ainda não têm tela própria (hoje, só via correção/auditoria do gestor).
- Banco em arquivo JSON local: serve para teste e equipe pequena com **instância única**.
  Para o oficial, migrar para banco persistente (ex.: Postgres) com backup externo testado.
- Sem biometria na batida (a foto é só registro visual, sem reconhecimento
  facial). Foto e geolocalização envolvem privacidade/LGPD: informar a equipe,
  guardar só o necessário e validar com o jurídico. GPS de celular pode ter
  imprecisão (principalmente em ambiente fechado) e pode ser falsificado por
  aparelho adulterado — a foto junto ajuda na conferência do gestor.
- Fuso fixo America/Belem.

## Próximos passos para publicar o link de teste

1. Subir o código para um repositório (separado do CRM).
2. Criar o serviço web na hospedagem (ex.: Render) apontando para `node server.js`,
   com a variável `PORT` da plataforma.
3. No plano gratuito, os dados somem a cada reinício — **só dados inventados no teste**.
4. Para o link oficial: disco persistente ou Postgres, HTTPS, backup externo,
   `PONTO_SETUP_TOKEN` definida, e a validação trabalhista acima concluída.

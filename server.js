'use strict';
/* ============================================================
   DROP ZONE BR ONLINE - servidor autoritativo (Node.js + Socket.io)
   - Sem bots: so jogadores reais.
   - O servidor controla: posicao, tiros, vida, eliminacoes e a zona.
   ============================================================ */
const express = require('express');
const http = require('http');
const path = require('path');
const { Server } = require('socket.io');

const PORT = process.env.PORT || 3000;
const app = express();
const server = http.createServer(app);
const io = new Server(server, { pingInterval: 8000, pingTimeout: 16000 });

app.disable('x-powered-by');
app.get('/health', (q, r) => r.type('text/plain').send('ok'));
app.get('/', (q, r) => r.sendFile(path.join(__dirname, 'index.html')));

/* ---------------- constantes ---------------- */
const TICK = 30, DT = 1 / TICK, SNAP_EVERY = 2;
const HALF = 160;                 // mapa vai de -160 a +160
const MAX_PLAYERS = 16, COUNTDOWN = 10, END_DELAY = 9, FREEZE = 3;
const PH = 1.8, PR = 0.4, EYE = 1.6;
const WEAPON = { mag: 30, rate: 0.1, reload: 2.0, dmg: 20, head: 50, range: 220, spread: 0.012 };
const ZONE_START = 175;
const ZP = [                      // fases da zona segura
  { wait: 25, shrink: 45, r: 95, dps: 2 },
  { wait: 15, shrink: 35, r: 52, dps: 4 },
  { wait: 10, shrink: 30, r: 24, dps: 7 },
  { wait: 8,  shrink: 25, r: 7,  dps: 12 }
];

/* ---------------- fisica (mesma funcao existe no index.html) ---------------- */
function stepPlayer(p, i, dt, B) {
  let mx = +i.mx || 0, mz = +i.mz || 0;
  const l = Math.hypot(mx, mz);
  if (l > 1) { mx /= l; mz /= l; }
  const sn = Math.sin(i.yaw), cs = Math.cos(i.yaw);
  const wx = cs * mx - sn * mz, wz = -sn * mx - cs * mz;
  const sp = (i.sprint && mz > 0.3) ? 9.2 : 6.3;
  p.x += wx * sp * dt; p.z += wz * sp * dt;
  for (let it = 0; it < 2; it++) {
    for (let k = 0; k < B.length; k++) {
      const b = B[k];
      if (p.y + PH <= b[1] + 0.02 || p.y >= b[4] - 0.45) continue;
      const cx = Math.max(b[0], Math.min(p.x, b[3])), cz = Math.max(b[2], Math.min(p.z, b[5]));
      const dx = p.x - cx, dz = p.z - cz, d2 = dx * dx + dz * dz;
      if (d2 < PR * PR) {
        if (d2 > 1e-8) { const d = Math.sqrt(d2), f = (PR - d) / d; p.x += dx * f; p.z += dz * f; }
        else {
          const px = Math.min(p.x - b[0], b[3] - p.x), pz = Math.min(p.z - b[2], b[5] - p.z);
          if (px < pz) p.x += (p.x - b[0] < b[3] - p.x) ? -(px + PR) : (px + PR);
          else p.z += (p.z - b[2] < b[5] - p.z) ? -(pz + PR) : (pz + PR);
        }
      }
    }
  }
  if (i.jump && p.g) p.vy = 7.6;
  p.vy -= 24 * dt; p.y += p.vy * dt;
  let h = 0;
  for (let k = 0; k < B.length; k++) {
    const b = B[k];
    if (p.x > b[0] - PR * 0.6 && p.x < b[3] + PR * 0.6 && p.z > b[2] - PR * 0.6 && p.z < b[5] + PR * 0.6 && b[4] <= p.y + 0.5 && b[4] > h) h = b[4];
  }
  p.g = false;
  if (p.y <= h) { p.y = h; if (p.vy < 0) p.vy = 0; p.g = true; }
  const lim = HALF - 1;
  p.x = Math.max(-lim, Math.min(lim, p.x)); p.z = Math.max(-lim, Math.min(lim, p.z));
}

/* ---------------- raio x caixa (tiros e paredes) ---------------- */
function rayBox(o, d, b) {
  let tmin = 0, tmax = 1e9;
  for (let k = 0; k < 3; k++) {
    const od = d[k], ob = o[k], lo = b[k], hi = b[k + 3];
    if (Math.abs(od) < 1e-9) { if (ob < lo || ob > hi) return Infinity; }
    else {
      let t1 = (lo - ob) / od, t2 = (hi - ob) / od;
      if (t1 > t2) { const t = t1; t1 = t2; t2 = t; }
      if (t1 > tmin) tmin = t1;
      if (t2 < tmax) tmax = t2;
      if (tmin > tmax) return Infinity;
    }
  }
  return tmin;
}

/* ---------------- mapa (gerado no servidor e enviado aos clientes) ---------------- */
function mulberry(a) {
  return function () {
    a |= 0; a = a + 0x6D2B79F5 | 0;
    let t = Math.imul(a ^ a >>> 15, 1 | a);
    t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
    return ((t ^ t >>> 14) >>> 0) / 4294967296;
  };
}
function genMap(seed) {
  const r = mulberry(seed), R = (a, b) => a + r() * (b - a), B = [];
  const add = (x0, y0, z0, x1, y1, z1, ty) => {
    if (x1 - x0 > 0.01 && y1 - y0 > 0.01 && z1 - z0 > 0.01)
      B.push([x0, y0, z0, x1, y1, z1, ty].map(v => Math.round(v * 100) / 100));
  };
  // parede com aberturas: ops = [centro, largura, yInicio, yFim]
  const wl = (hz, c0, c1, f0, f1, H, ops, ty) => {
    ops = ops.slice().sort((a, b) => a[0] - b[0]);
    let cur = c0;
    const bx = (a, b, y0, y1) => {
      if (b - a < 0.05 || y1 - y0 < 0.05) return;
      if (hz) add(a, y0, f0, b, y1, f1, ty); else add(f0, y0, a, f1, y1, b, ty);
    };
    for (const o of ops) { const a = o[0] - o[1] / 2, b = o[0] + o[1] / 2; bx(cur, a, 0, H); bx(a, b, 0, o[2]); bx(a, b, o[3], H); cur = b; }
    bx(cur, c1, 0, H);
  };
  const houses = [];
  for (let n = 0, k = 0; n < 18 && k < 800; k++) {
    const w = R(8, 13), d = R(8, 12), cx = R(-HALF + 20, HALF - 20), cz = R(-HALF + 20, HALF - 20);
    if (Math.hypot(cx, cz) < 12) continue;
    if (houses.some(h => Math.abs(h.cx - cx) < (h.w + w) / 2 + 7 && Math.abs(h.cz - cz) < (h.d + d) / 2 + 7)) continue;
    houses.push({ cx, cz, w, d }); n++;
    const t = 0.4, H = 3.2, x0 = cx - w / 2, x1 = cx + w / 2, z0 = cz - d / 2, z1 = cz + d / 2, side = Math.floor(r() * 4);
    const ops = [0, 1, 2, 3].map(s => {
      const hz = s < 2, len = hz ? w : d, c = hz ? cx : cz;
      const o = [[c - len * 0.3, 1.5, 1, 2.2], [c + len * 0.3, 1.5, 1, 2.2]];
      if (s === side) o.push([c, 2.2, 0, 2.4]);
      return o;
    });
    wl(1, x0, x1, z0, z0 + t, H, ops[0], 0);
    wl(1, x0, x1, z1 - t, z1, H, ops[1], 0);
    wl(0, z0, z1, x0, x0 + t, H, ops[2], 0);
    wl(0, z0, z1, x1 - t, x1, H, ops[3], 0);
    add(x0, H, z0, x1, H + 0.3, z1, 1);                       // telhado
    const ix = cx + R(-w / 4, w / 4), iz = cz + R(-d / 4, d / 4);
    add(ix - 0.6, 0, iz - 0.6, ix + 0.6, 1.1, iz + 0.6, 2);   // caixa dentro da casa
  }
  for (let n = 0, k = 0; n < 30 && k < 800; k++) {          // coberturas
    const w = R(1.5, 4), h = R(1, 2.2), d = R(1.5, 4), x = R(-HALF + 6, HALF - 6), z = R(-HALF + 6, HALF - 6);
    if (houses.some(o => Math.abs(o.cx - x) < o.w / 2 + w / 2 + 2 && Math.abs(o.cz - z) < o.d / 2 + d / 2 + 2)) continue;
    add(x - w / 2, 0, z - d / 2, x + w / 2, h, z + d / 2, 2); n++;
  }
  return { boxes: B, houses };
}
function collidesAt(B, x, z) {
  for (const b of B) {
    if (b[1] >= PH || b[4] <= 0.3) continue;
    const cx = Math.max(b[0], Math.min(x, b[3])), cz = Math.max(b[2], Math.min(z, b[5]));
    if ((x - cx) * (x - cx) + (z - cz) * (z - cz) < (PR + 0.4) * (PR + 0.4)) return true;
  }
  return false;
}
function pickSpawns(n, B) {
  const out = [];
  for (let k = 0; out.length < n && k < 4000; k++) {
    const a = Math.random() * Math.PI * 2, rr = 25 + Math.random() * (HALF - 55);
    const x = Math.cos(a) * rr, z = Math.sin(a) * rr, minD = Math.max(8, 45 - k / 40);
    if (collidesAt(B, x, z)) continue;
    if (out.some(s => Math.hypot(s.x - x, s.z - z) < minD)) continue;
    out.push({ x, z });
  }
  while (out.length < n) out.push({ x: (Math.random() - 0.5) * 100, z: (Math.random() - 0.5) * 100 });
  return out;
}

/* ---------------- zona segura (controlada pelo servidor) ---------------- */
function zoneAt(t) {
  let r0 = ZONE_START;
  if (t < 0) t = 0;
  for (let i = 0; i < ZP.length; i++) {
    const z = ZP[i];
    if (t < z.wait) return { r: r0, next: z.r, ph: 'wait', left: z.wait - t, dps: i ? ZP[i - 1].dps : 1 };
    t -= z.wait;
    if (t < z.shrink) return { r: r0 + (z.r - r0) * (t / z.shrink), next: z.r, ph: 'shrink', left: z.shrink - t, dps: z.dps };
    t -= z.shrink; r0 = z.r;
  }
  return { r: r0, next: r0, ph: 'final', left: 0, dps: ZP[ZP.length - 1].dps };
}

/* ---------------- sala unica ---------------- */
const room = { status: 'waiting', players: new Map(), cd: null, cdTimer: null, m: null, endTimer: null };
const round2 = v => Math.round(v * 100) / 100;

function lobbyInfo() {
  return {
    status: room.status, count: room.players.size, cd: room.cd, max: MAX_PLAYERS,
    players: [...room.players.values()].map(p => ({ id: p.id, name: p.name }))
  };
}
function bcastLobby() { io.to('main').emit('lobby', lobbyInfo()); }
function bcastOnline() { io.emit('online', io.engine ? io.engine.clientsCount : room.players.size); }

function checkAuto() {
  const n = room.players.size;
  if (room.status === 'waiting' && n >= 2) {
    if (room.cd === null) {
      room.cd = COUNTDOWN;
      room.cdTimer = setInterval(() => {
        room.cd--;
        if (room.cd <= 0) { clearInterval(room.cdTimer); room.cdTimer = null; room.cd = null; startMatch(); }
        else bcastLobby();
      }, 1000);
      bcastLobby();
    }
  } else if (room.cd !== null) {
    clearInterval(room.cdTimer); room.cdTimer = null; room.cd = null; bcastLobby();
  }
}

function startMatch() {
  if (room.status !== 'waiting' || room.players.size < 1) return;
  if (room.cdTimer) { clearInterval(room.cdTimer); room.cdTimer = null; }
  room.cd = null;
  const seed = (Math.random() * 1e9) | 0;
  const map = genMap(seed);
  const ps = [...room.players.values()];
  const sp = pickSpawns(ps.length, map.boxes);
  room.m = { t: 0, seed, B: map.boxes, n: ps.length, deaths: 0, over: false };
  room.status = 'playing';
  ps.forEach((p, i) => {
    Object.assign(p, {
      inMatch: true, alive: true, x: sp[i].x, z: sp[i].z, y: 0, vy: 0, g: true,
      yaw: Math.atan2(sp[i].x, sp[i].z), pitch: 0, hp: 100, ammo: WEAPON.mag, rel: 0, cd: 0,
      kills: 0, q: [], ack: 0, fireHeld: false, wantReload: false, rank: 0
    });
    p.socket.join('match');
  });
  const info = ps.map(p => ({ id: p.id, name: p.name }));
  ps.forEach(p => p.socket.emit('start', { you: p.id, boxes: map.boxes, half: HALF, players: info, freeze: FREEZE }));
  bcastLobby();
}

function endMatch() {
  const m = room.m;
  if (!m || m.over) return;
  m.over = true;
  const all = [...room.players.values()].filter(p => p.inMatch);
  const winner = all.find(p => p.alive) || null;
  if (winner) winner.rank = 1;
  const ranking = all.slice().sort((a, b) => a.rank - b.rank)
    .map(p => ({ name: p.name, kills: p.kills, rank: p.rank }));
  room.status = 'ended';
  io.to('match').emit('end', { winner: winner ? winner.name : null, ranking, back: END_DELAY });
  bcastLobby();
  room.endTimer = setTimeout(resetToLobby, END_DELAY * 1000);
}

function resetToLobby() {
  room.endTimer = null;
  room.status = 'waiting'; room.m = null;
  for (const p of room.players.values()) { p.inMatch = false; p.alive = false; p.q = []; p.socket.leave('match'); }
  bcastLobby();
  checkAuto();
}

function aliveCount() {
  let n = 0;
  for (const p of room.players.values()) if (p.inMatch && p.alive) n++;
  return n;
}

function die(victim, killer, head, reason) {
  if (!victim.alive) return;
  victim.alive = false; victim.hp = 0; victim.fireHeld = false; victim.q = [];
  const m = room.m;
  victim.rank = aliveCount() + 1;           // aliveCount ja nao conta a vitima
  m.deaths++;
  if (killer && killer !== victim) killer.kills++;
  io.to('match').emit('kill', { k: killer && killer !== victim ? killer.name : null, v: victim.name, h: head ? 1 : 0, r: reason || '' });
}

function checkEnd() {
  const m = room.m;
  if (!m || m.over || room.status !== 'playing') return;
  const al = aliveCount();
  if (al === 0 || (m.n >= 2 && al <= 1)) endMatch();
}

function shoot(p) {
  const m = room.m;
  p.ammo--; p.cd = WEAPON.rate;
  const yaw = p.yaw + (Math.random() - 0.5) * WEAPON.spread, pit = p.pitch + (Math.random() - 0.5) * WEAPON.spread;
  const cp = Math.cos(pit), d = [-Math.sin(yaw) * cp, Math.sin(pit), -Math.cos(yaw) * cp];
  const o = [p.x, p.y + EYE, p.z];
  let best = WEAPON.range;
  for (let k = 0; k < m.B.length; k++) { const t = rayBox(o, d, m.B[k]); if (t < best) best = t; }
  let victim = null, head = false;
  for (const q of room.players.values()) {
    if (q === p || !q.inMatch || !q.alive) continue;
    const th = rayBox(o, d, [q.x - 0.22, q.y + 1.45, q.z - 0.22, q.x + 0.22, q.y + 1.85, q.z + 0.22]);
    const tb = rayBox(o, d, [q.x - 0.33, q.y, q.z - 0.33, q.x + 0.33, q.y + 1.45, q.z + 0.33]);
    if (th < best && th <= tb) { best = th; victim = q; head = true; }
    else if (tb < best) { best = tb; victim = q; head = false; }
  }
  const e = [o[0] + d[0] * best, o[1] + d[1] * best, o[2] + d[2] * best];
  io.to('match').emit('shot', { i: p.id, o: o.map(round2), e: e.map(round2), h: victim ? 1 : 0 });
  if (victim) {
    const dmg = head ? WEAPON.head : WEAPON.dmg;
    victim.hp -= dmg;
    const killed = victim.hp <= 0;
    p.socket.emit('hit', { v: victim.id, d: dmg, h: head ? 1 : 0, k: killed ? 1 : 0 });
    victim.socket.emit('hurt', { d: dmg, x: round2(p.x), z: round2(p.z) });
    if (killed) die(victim, p, head, '');
  }
}

function tick() {
  if (room.status !== 'playing') return;
  const m = room.m;
  m.t += DT;
  const frozen = m.t < FREEZE;
  const zs = zoneAt(m.t - FREEZE);
  for (const p of room.players.values()) {
    if (!p.inMatch || !p.alive) continue;
    if (frozen) { p.q.length = 0; continue; }
    let n = 0;
    while (p.q.length && n < 4) {
      const i = p.q.shift(); n++;
      stepPlayer(p, i, DT, m.B);
      p.yaw = i.yaw; p.pitch = i.pitch; p.ack = i.seq; p.fireHeld = !!i.fire;
      if (i.reload) p.wantReload = true;
    }
    p.cd = Math.max(0, p.cd - DT);
    if (p.rel > 0) { p.rel -= DT; if (p.rel <= 0) { p.rel = 0; p.ammo = WEAPON.mag; } }
    if (p.wantReload && p.rel === 0 && p.ammo < WEAPON.mag) p.rel = WEAPON.reload;
    p.wantReload = false;
    if (p.fireHeld && p.cd <= 0 && p.rel === 0) {
      if (p.ammo > 0) shoot(p); else p.rel = WEAPON.reload;
    }
    if (p.alive && Math.hypot(p.x, p.z) > zs.r) {          // fora da zona: dano
      p.hp -= zs.dps * DT;
      if (p.hp <= 0) die(p, null, false, 'zona');
    }
  }
  checkEnd();
  if (room.status === 'playing' && (++room.tickN % SNAP_EVERY) === 0) {
    const list = [];
    for (const p of room.players.values()) {
      if (!p.inMatch) continue;
      list.push({ i: p.id, x: round2(p.x), y: round2(p.y), z: round2(p.z), a: round2(p.yaw), b: round2(p.pitch),
        h: Math.max(0, Math.round(p.hp)), al: p.alive ? 1 : 0, am: p.ammo, rl: round2(p.rel), k: p.kills,
        ack: p.ack, vy: round2(p.vy), g: p.g ? 1 : 0 });
    }
    io.to('match').emit('state', { t: Math.round(m.t * 1000), zone: { r: round2(zs.r), next: zs.next, ph: zs.ph, left: round2(zs.left), dps: zs.dps }, p: list });
  }
}
room.tickN = 0;
const loop = setInterval(tick, 1000 / TICK);

/* ---------------- conexoes ---------------- */
function cleanName(s) {
  if (typeof s !== 'string') return '';
  s = s.replace(/\s+/g, ' ').trim().slice(0, 14);
  return /^[\p{L}\p{N} _.\-]{2,14}$/u.test(s) ? s : '';
}
function num(v, lo, hi) { v = +v; if (!isFinite(v)) return 0; return Math.max(lo, Math.min(hi, v)); }

io.on('connection', socket => {
  bcastOnline();
  socket.on('join', (name, ack) => {
    ack = typeof ack === 'function' ? ack : () => {};
    if (room.players.has(socket.id)) return ack({ ok: true, name: room.players.get(socket.id).name });
    const nm = cleanName(name);
    if (!nm) return ack({ ok: false, err: 'Nome invalido (2 a 14 letras, numeros, espaco, ponto, - ou _)' });
    if (room.players.size >= MAX_PLAYERS) return ack({ ok: false, err: 'Sala cheia' });
    for (const p of room.players.values()) if (p.name.toLowerCase() === nm.toLowerCase()) return ack({ ok: false, err: 'Esse nome ja esta em uso na sala' });
    room.players.set(socket.id, { id: socket.id, name: nm, socket, inMatch: false, alive: false, q: [], rank: 0 });
    socket.join('main');
    ack({ ok: true, name: nm });
    bcastLobby(); checkAuto();
  });
  socket.on('start', () => {
    if (!room.players.has(socket.id) || room.status !== 'waiting') return;
    startMatch();
  });
  socket.on('input', i => {
    const p = room.players.get(socket.id);
    if (!p || !p.inMatch || !p.alive || !i || typeof i !== 'object') return;
    if (p.q.length >= 8) p.q.shift();
    p.q.push({
      seq: (i.seq | 0), mx: num(i.mx, -1, 1), mz: num(i.mz, -1, 1), yaw: num(i.yaw, -1e4, 1e4), pitch: num(i.pitch, -1.55, 1.55),
      jump: !!i.jump, sprint: !!i.sprint, fire: !!i.fire, reload: !!i.reload
    });
  });
  socket.on('disconnect', () => {
    const p = room.players.get(socket.id);
    if (p) {
      room.players.delete(socket.id);
      if (room.status === 'playing' && p.inMatch && p.alive) { die(p, null, false, 'desconectou'); checkEnd(); }
      bcastLobby(); checkAuto();
      if (room.players.size === 0) {
        if (room.endTimer) { clearTimeout(room.endTimer); room.endTimer = null; }
        room.status = 'waiting'; room.m = null;
      }
    }
    bcastOnline();
  });
});

if (require.main === module) {
  server.listen(PORT, () => console.log('Drop Zone BR Online rodando na porta ' + PORT));
} else {
  module.exports = { room, stepPlayer, genMap, zoneAt, startMatch, tick, shoot, resetToLobby, pickSpawns, loop, WEAPON, HALF, FREEZE, DT };
}

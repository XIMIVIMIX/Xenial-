import http from 'node:http';
import path from 'node:path';
import fs from 'node:fs';
import crypto from 'node:crypto';
import express from 'express';
import { WebSocketServer, WebSocket } from 'ws';
import type { Request, Response } from 'express';

const PORT = Number(process.env.PORT) || 3000;
const IS_PROD = process.env.NODE_ENV === 'production';

// ============================================================================
// SERVER-AUTHORITATIVE COMBAT CONSTANTS (MATCHES CLIENT 3D RING GEOMETRY)
// ============================================================================
const RING_HALF = 3.25;
const MAX_BOUND = RING_HALF - 0.52;
const MOVE_SPEED = 3.2;
const TURN_SPEED = 3.1;
const PUNCH_DURATION = 0.34;
const PUNCH_COOLDOWN = 0.08;
const TICK_RATE_HZ = 40;
const TICK_DT = 1 / TICK_RATE_HZ;
const BROADCAST_EVERY_N_TICKS = 1; // 40 Hz smooth state updates

interface PunchState {
  active: boolean;
  phase: number;
  cooldown: number;
  hitRegistered: boolean;
}

interface FighterInput {
  mx: number;
  mz: number;
}

interface ServerFighter {
  id: 0 | 1;
  name: string;
  x: number;
  z: number;
  vx: number;
  vz: number;
  yaw: number;
  jawHealth: number;
  roundsWon: number;
  headPopped: boolean;
  hitStun: number;
  input: FighterInput;
  punches: {
    L: PunchState;
    R: PunchState;
  };
  lastPunchReqMs: number;
}

interface RoomPlayer {
  ws: WebSocket;
  slot: 0 | 1;
  name: string;
  rematchReady: boolean;
}

interface GameRoom {
  code: string;
  isPrivate: boolean;
  players: [RoomPlayer | null, RoomPlayer | null];
  fighters: [ServerFighter, ServerFighter];
  phase: 'waiting' | 'intro' | 'fighting' | 'ko' | 'matchEnd';
  roundNumber: number;
  phaseTimer: number;
  tickCount: number;
  winnerId: number;
  lastActivityMs: number;
}

interface ClientMeta {
  id: string;
  name: string;
  roomCode: string | null;
  slot: 0 | 1 | null;
  isAlive: boolean;
  msgWindowStart: number;
  msgCount: number;
}

const rooms = new Map<string, GameRoom>();
const waitingQueue: WebSocket[] = [];
const clientMeta = new WeakMap<WebSocket, ClientMeta>();

function sanitizeName(raw: unknown, fallback: string): string {
  if (typeof raw !== 'string') return fallback;
  const cleaned = raw.replace(/[^\p{L}\p{N}_\- ]/gu, '').trim().slice(0, 14);
  return cleaned || fallback;
}

function sanitizeRoomCode(raw: unknown): string | null {
  if (typeof raw !== 'string') return null;
  const code = raw.toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 6);
  return code.length >= 4 ? code : null;
}

function generateRoomCode(): string {
  const chars = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
  for (let attempt = 0; attempt < 20; attempt++) {
    let code = '';
    const bytes = crypto.randomBytes(5);
    for (let i = 0; i < 5; i++) {
      code += chars[bytes[i] % chars.length];
    }
    if (!rooms.has(code)) return code;
  }
  return crypto.randomBytes(3).toString('hex').toUpperCase();
}

function createServerFighter(id: 0 | 1, name: string): ServerFighter {
  return {
    id,
    name,
    x: id === 0 ? -1.75 : 1.75,
    z: 0,
    vx: 0,
    vz: 0,
    yaw: id === 0 ? Math.PI / 2 : -Math.PI / 2,
    jawHealth: 100,
    roundsWon: 0,
    headPopped: false,
    hitStun: 0,
    input: { mx: 0, mz: 0 },
    punches: {
      L: { active: false, phase: 0, cooldown: 0, hitRegistered: false },
      R: { active: false, phase: 0, cooldown: 0, hitRegistered: false }
    },
    lastPunchReqMs: 0
  };
}

function resetServerFighter(f: ServerFighter): void {
  f.x = f.id === 0 ? -1.75 : 1.75;
  f.z = 0;
  f.vx = 0;
  f.vz = 0;
  f.yaw = f.id === 0 ? Math.PI / 2 : -Math.PI / 2;
  f.jawHealth = 100;
  f.headPopped = false;
  f.hitStun = 0;
  f.input = { mx: 0, mz: 0 };
  f.punches.L = { active: false, phase: 0, cooldown: 0, hitRegistered: false };
  f.punches.R = { active: false, phase: 0, cooldown: 0, hitRegistered: false };
}

function damp(current: number, target: number, lambda: number, dt: number): number {
  return current + (target - current) * (1 - Math.exp(-lambda * dt));
}

function sendJson(ws: WebSocket | null | undefined, payload: unknown): void {
  if (!ws || ws.readyState !== WebSocket.OPEN) return;
  ws.send(JSON.stringify(payload));
}

function broadcastRoom(room: GameRoom, payload: unknown): void {
  const msg = JSON.stringify(payload);
  for (const p of room.players) {
    if (p && p.ws.readyState === WebSocket.OPEN) {
      p.ws.send(msg);
    }
  }
}

function startRoomRound(room: GameRoom, roundNum: number): void {
  room.roundNumber = roundNum;
  room.phase = 'intro';
  room.phaseTimer = 1.25;
  room.winnerId = -1;
  resetServerFighter(room.fighters[0]);
  resetServerFighter(room.fighters[1]);
  if (room.players[0]) room.players[0].rematchReady = false;
  if (room.players[1]) room.players[1].rematchReady = false;

  broadcastRoom(room, {
    type: 'event',
    event: 'roundStart',
    roundNumber: room.roundNumber,
    names: [room.fighters[0].name, room.fighters[1].name]
  });
}

// Compute approximate 3D world glove & chin positions matching client rig
function getGloveWorldPos(f: ServerFighter, hand: 'L' | 'R', ext: number): { x: number; y: number; z: number } {
  const sideSign = hand === 'L' ? -1 : 1;
  // Local forward reach from robot center: shoulder(+0.04) + reach(0.40..0.96), side offset
  const reachZ = 0.45 + Math.max(0, ext) * 0.68;
  const sideX = sideSign * (0.58 - Math.max(0, ext) * 0.36);
  const sinY = Math.sin(f.yaw);
  const cosY = Math.cos(f.yaw);
  return {
    x: f.x + sideX * cosY + reachZ * sinY,
    y: 1.55 + Math.max(0, ext) * 0.35,
    z: f.z - sideX * sinY + reachZ * cosY
  };
}

function getChinWorldPos(f: ServerFighter): { x: number; y: number; z: number } {
  const chinForward = 0.23;
  return {
    x: f.x + chinForward * Math.sin(f.yaw),
    y: 1.92,
    z: f.z + chinForward * Math.cos(f.yaw)
  };
}

function stepRoomPhysics(room: GameRoom, dt: number): void {
  if (room.phase === 'waiting') return;

  if (room.phase === 'intro') {
    room.phaseTimer -= dt;
    if (room.phaseTimer <= 0) {
      room.phase = 'fighting';
      broadcastRoom(room, { type: 'event', event: 'fight' });
    }
    return;
  }

  if (room.phase === 'ko') {
    room.phaseTimer -= dt;
    if (room.phaseTimer <= 0) {
      startRoomRound(room, room.roundNumber + 1);
    }
    return;
  }

  if (room.phase === 'matchEnd') {
    return;
  }

  // Fighting Phase Simulation
  for (let idx = 0; idx < 2; idx++) {
    const f = room.fighters[idx];
    const opp = room.fighters[idx === 0 ? 1 : 0];

    if (f.hitStun > 0) f.hitStun = Math.max(0, f.hitStun - dt);

    if (!f.headPopped) {
      const dx = opp.x - f.x;
      const dz = opp.z - f.z;
      const oppDist = Math.hypot(dx, dz);
      if (oppDist > 0.25) {
        const targetYaw = Math.atan2(dx, dz);
        let diff = targetYaw - f.yaw;
        while (diff > Math.PI) diff -= Math.PI * 2;
        while (diff < -Math.PI) diff += Math.PI * 2;
        const maxTurn = (f.punches.L.active || f.punches.R.active ? 9.5 : 5.4) * dt;
        f.yaw += Math.max(-maxTurn, Math.min(maxTurn, diff));
      }

      const mag = Math.hypot(f.input.mx, f.input.mz);
      if (mag > 0.05 && f.hitStun <= 0.05) {
        const scale = mag > 1 ? 1 / mag : 1;
        f.vx = damp(f.vx, f.input.mx * scale * MOVE_SPEED, 14, dt);
        f.vz = damp(f.vz, f.input.mz * scale * MOVE_SPEED, 14, dt);
      } else {
        f.vx = damp(f.vx, 0, 10, dt);
        f.vz = damp(f.vz, 0, 10, dt);
      }
    } else {
      f.vx = damp(f.vx, 0, 8, dt);
      f.vz = damp(f.vz, 0, 8, dt);
    }

    f.x += f.vx * dt;
    f.z += f.vz * dt;

    // Ring Perimeter Rope Bounce
    if (f.x > MAX_BOUND) { f.x = MAX_BOUND; f.vx = -Math.abs(f.vx) * 0.55; }
    else if (f.x < -MAX_BOUND) { f.x = -MAX_BOUND; f.vx = Math.abs(f.vx) * 0.55; }
    if (f.z > MAX_BOUND) { f.z = MAX_BOUND; f.vz = -Math.abs(f.vz) * 0.55; }
    else if (f.z < -MAX_BOUND) { f.z = -MAX_BOUND; f.vz = Math.abs(f.vz) * 0.55; }

    // Punches & Authoritative Hit Detection
    (['L', 'R'] as const).forEach((hand) => {
      const p = f.punches[hand];
      if (p.cooldown > 0) p.cooldown = Math.max(0, p.cooldown - dt);
      if (!p.active) return;

      p.phase += dt / PUNCH_DURATION;
      let ext = 0;
      if (p.phase >= 1) {
        p.active = false;
        p.phase = 0;
        p.cooldown = PUNCH_COOLDOWN;
        return;
      } else if (p.phase < 0.25) {
        ext = -0.25 * (p.phase / 0.25);
      } else if (p.phase < 0.58) {
        ext = Math.sin(((p.phase - 0.25) / 0.33) * Math.PI * 0.5);
      } else {
        ext = 1 - (p.phase - 0.58) / 0.42;
      }

      if (!p.hitRegistered && p.phase >= 0.28 && p.phase <= 0.62 && !opp.headPopped) {
        const glove = getGloveWorldPos(f, hand, ext);
        const chin = getChinWorldPos(opp);
        const distChin = Math.hypot(glove.x - chin.x, glove.y - chin.y, glove.z - chin.z);
        const distBody = Math.hypot(glove.x - opp.x, glove.y - 1.5, glove.z - opp.z);

        const oppIdle = !opp.punches.L.active && !opp.punches.R.active && opp.hitStun <= 0;
        const toAttX = f.x - opp.x;
        const toAttZ = f.z - opp.z;
        const toAttLen = Math.hypot(toAttX, toAttZ) || 1;
        const facingAttacker = (Math.sin(opp.yaw) * toAttX + Math.cos(opp.yaw) * toAttZ) / toAttLen;

        const knockLen = Math.hypot(opp.x - f.x, opp.z - f.z) || 1;
        const knockX = (opp.x - f.x) / knockLen;
        const knockZ = (opp.z - f.z) / knockLen;

        if (distChin < 0.50) {
          p.hitRegistered = true;
          const oppMoving = Math.hypot(opp.vx, opp.vz) > 0.75;
          const isCounterOrAngle = !oppIdle || facingAttacker < 0.78 || oppMoving;

          if (oppIdle && facingAttacker >= 0.78 && opp.jawHealth > 36) {
            opp.jawHealth = Math.max(10, opp.jawHealth - 18);
            opp.vx += knockX * 2.8;
            opp.vz += knockZ * 2.8;
            broadcastRoom(room, {
              type: 'event',
              event: 'hit',
              hitType: 'block',
              targetId: opp.id,
              pos: [glove.x, glove.y, glove.z]
            });
          } else {
            const dmg = isCounterOrAngle ? 42 : 28;
            opp.jawHealth = Math.max(0, opp.jawHealth - dmg);

            if ((distChin < 0.36 && isCounterOrAngle) || opp.jawHealth <= 0) {
              opp.headPopped = true;
              opp.jawHealth = 0;
              f.roundsWon += 1;
              room.winnerId = f.id;
              room.phase = f.roundsWon >= 2 ? 'matchEnd' : 'ko';
              room.phaseTimer = 2.9;

              broadcastRoom(room, {
                type: 'event',
                event: 'ko',
                winnerId: f.id,
                loserId: opp.id,
                matchEnd: room.phase === 'matchEnd',
                roundsWon: [room.fighters[0].roundsWon, room.fighters[1].roundsWon],
                pos: [chin.x, chin.y, chin.z]
              });
            } else {
              opp.hitStun = 0.22;
              opp.vx += knockX * 4.2;
              opp.vz += knockZ * 4.2;
              broadcastRoom(room, {
                type: 'event',
                event: 'hit',
                hitType: 'chin',
                targetId: opp.id,
                pos: [chin.x, chin.y, chin.z]
              });
            }
          }
        } else if (distBody < 0.60) {
          p.hitRegistered = true;
          opp.jawHealth = Math.max(8, opp.jawHealth - 10);
          opp.hitStun = 0.14;
          opp.vx += knockX * 3.6;
          opp.vz += knockZ * 3.6;
          broadcastRoom(room, {
            type: 'event',
            event: 'hit',
            hitType: 'body',
            targetId: opp.id,
            pos: [glove.x, glove.y, glove.z]
          });
        }
      }
    });
  }

  // Body Separation
  const sepDx = room.fighters[1].x - room.fighters[0].x;
  const sepDz = room.fighters[1].z - room.fighters[0].z;
  const sepDist = Math.hypot(sepDx, sepDz);
  if (sepDist > 0.0001 && sepDist < 1.16) {
    const overlap = ((1.16 - sepDist) * 0.5) / sepDist;
    room.fighters[0].x -= sepDx * overlap;
    room.fighters[0].z -= sepDz * overlap;
    room.fighters[1].x += sepDx * overlap;
    room.fighters[1].z += sepDz * overlap;
  }
}

function serializeRoomState(room: GameRoom) {
  return {
    type: 'state',
    phase: room.phase,
    roundNumber: room.roundNumber,
    winnerId: room.winnerId,
    fighters: room.fighters.map((f) => ({
      x: Math.round(f.x * 1000) / 1000,
      z: Math.round(f.z * 1000) / 1000,
      vx: Math.round(f.vx * 100) / 100,
      vz: Math.round(f.vz * 100) / 100,
      yaw: Math.round(f.yaw * 1000) / 1000,
      jawHealth: f.jawHealth,
      roundsWon: f.roundsWon,
      headPopped: f.headPopped,
      hitStun: Math.round(f.hitStun * 100) / 100,
      pL: f.punches.L.active ? Math.round(f.punches.L.phase * 100) / 100 : -1,
      pR: f.punches.R.active ? Math.round(f.punches.R.phase * 100) / 100 : -1
    }))
  };
}

function leaveCurrentRoom(ws: WebSocket): void {
  const qIdx = waitingQueue.indexOf(ws);
  if (qIdx !== -1) waitingQueue.splice(qIdx, 1);

  const meta = clientMeta.get(ws);
  if (!meta || !meta.roomCode) return;

  const room = rooms.get(meta.roomCode);
  const slot = meta.slot;
  meta.roomCode = null;
  meta.slot = null;

  if (!room || slot === null) return;
  room.players[slot] = null;

  const otherSlot = slot === 0 ? 1 : 0;
  const other = room.players[otherSlot];
  if (other) {
    sendJson(other.ws, {
      type: 'event',
      event: 'opponentLeft',
      slotLeft: slot
    });
    const otherMeta = clientMeta.get(other.ws);
    if (otherMeta) {
      otherMeta.roomCode = null;
      otherMeta.slot = null;
    }
  }
  rooms.delete(room.code);
}

function createRoomWithHost(ws: WebSocket, name: string, isPrivate: boolean): GameRoom {
  const code = generateRoomCode();
  const room: GameRoom = {
    code,
    isPrivate,
    players: [{ ws, slot: 0, name, rematchReady: false }, null],
    fighters: [createServerFighter(0, name), createServerFighter(1, 'BLUE')],
    phase: 'waiting',
    roundNumber: 1,
    phaseTimer: 0,
    tickCount: 0,
    winnerId: -1,
    lastActivityMs: Date.now()
  };
  rooms.set(code, room);
  const meta = clientMeta.get(ws);
  if (meta) {
    meta.roomCode = code;
    meta.slot = 0;
  }
  return room;
}

function joinRoomAsGuest(room: GameRoom, ws: WebSocket, name: string): void {
  room.players[1] = { ws, slot: 1, name, rematchReady: false };
  room.fighters[1].name = name;
  room.lastActivityMs = Date.now();
  const meta = clientMeta.get(ws);
  if (meta) {
    meta.roomCode = room.code;
    meta.slot = 1;
  }

  sendJson(room.players[0]?.ws, {
    type: 'roomJoined',
    code: room.code,
    slot: 0,
    names: [room.fighters[0].name, room.fighters[1].name],
    isPrivate: room.isPrivate
  });
  sendJson(room.players[1]?.ws, {
    type: 'roomJoined',
    code: room.code,
    slot: 1,
    names: [room.fighters[0].name, room.fighters[1].name],
    isPrivate: room.isPrivate
  });

  startRoomRound(room, 1);
}

// ============================================================================
// EXPRESS + HTTP + WEBSOCKET SERVER SETUP (SINGLE PORT 3000)
// ============================================================================
async function startServer() {
  const app = express();
  const server = http.createServer(app);
  const wss = new WebSocketServer({
    server,
    path: '/ws',
    maxPayload: 2048
  });

  app.get('/api/health', (_req: Request, res: Response) => {
    res.json({ ok: true, rooms: rooms.size, online: wss.clients.size });
  });

  app.get('/api/lobby', (_req: Request, res: Response) => {
    res.json({
      onlinePlayers: wss.clients.size,
      activeRooms: rooms.size,
      queueLength: waitingQueue.length
    });
  });

  if (IS_PROD) {
    const distDir = path.resolve(process.cwd(), 'dist');
    if (fs.existsSync(distDir)) {
      app.use(express.static(distDir));
      app.get('*', (_req: Request, res: Response) => {
        res.sendFile(path.join(distDir, 'index.html'));
      });
    }
  } else {
    const { createServer: createViteServer } = await import('vite');
    const vite = await createViteServer({
      server: { middlewareMode: true },
      appType: 'spa'
    });
    app.use(vite.middlewares);
  }

  // WebSocket Connection Lifecycle
  wss.on('connection', (ws: WebSocket) => {
    clientMeta.set(ws, {
      id: crypto.randomUUID(),
      name: 'Player',
      roomCode: null,
      slot: null,
      isAlive: true,
      msgWindowStart: Date.now(),
      msgCount: 0
    });

    sendJson(ws, {
      type: 'lobby',
      onlinePlayers: wss.clients.size,
      activeRooms: rooms.size
    });

    ws.on('pong', () => {
      const meta = clientMeta.get(ws);
      if (meta) meta.isAlive = true;
    });

    ws.on('message', (rawData) => {
      const meta = clientMeta.get(ws);
      if (!meta) return;

      // Simple per-connection rate limit (max 150 msgs/sec)
      const now = Date.now();
      if (now - meta.msgWindowStart > 1000) {
        meta.msgWindowStart = now;
        meta.msgCount = 0;
      }
      meta.msgCount++;
      if (meta.msgCount > 150) return;

      let msg: Record<string, unknown>;
      try {
        const parsed = JSON.parse(rawData.toString());
        if (!parsed || typeof parsed !== 'object') return;
        msg = parsed as Record<string, unknown>;
      } catch {
        return;
      }

      const type = msg.type;

      if (type === 'quickMatch') {
        leaveCurrentRoom(ws);
        meta.name = sanitizeName(msg.name, 'Fighter');

        // Clean stale entries in queue
        while (waitingQueue.length > 0 && waitingQueue[0].readyState !== WebSocket.OPEN) {
          waitingQueue.shift();
        }

        const opponentWs = waitingQueue.shift();
        if (opponentWs && opponentWs !== ws) {
          const oppMeta = clientMeta.get(opponentWs);
          const oppName = oppMeta ? oppMeta.name : 'Fighter';
          const room = createRoomWithHost(opponentWs, oppName, false);
          joinRoomAsGuest(room, ws, meta.name);
        } else {
          waitingQueue.push(ws);
          sendJson(ws, { type: 'queued', onlinePlayers: wss.clients.size });
        }
        return;
      }

      if (type === 'createRoom') {
        leaveCurrentRoom(ws);
        meta.name = sanitizeName(msg.name, 'Red Rocker');
        const room = createRoomWithHost(ws, meta.name, true);
        sendJson(ws, {
          type: 'roomCreated',
          code: room.code,
          slot: 0,
          name: meta.name
        });
        return;
      }

      if (type === 'joinRoom') {
        const code = sanitizeRoomCode(msg.code);
        if (!code) {
          sendJson(ws, { type: 'error', reason: 'invalidCode' });
          return;
        }
        const room = rooms.get(code);
        if (!room) {
          sendJson(ws, { type: 'error', reason: 'roomNotFound' });
          return;
        }
        if (room.players[1] !== null) {
          sendJson(ws, { type: 'error', reason: 'roomFull' });
          return;
        }
        leaveCurrentRoom(ws);
        meta.name = sanitizeName(msg.name, 'Blue Bomber');
        joinRoomAsGuest(room, ws, meta.name);
        return;
      }

      if (type === 'leaveRoom') {
        leaveCurrentRoom(ws);
        sendJson(ws, { type: 'leftRoom' });
        return;
      }

      // Active Room Combat Inputs
      if (!meta.roomCode || meta.slot === null) return;
      const room = rooms.get(meta.roomCode);
      if (!room) return;
      room.lastActivityMs = now;
      const fighter = room.fighters[meta.slot];

      if (type === 'input') {
        const rawX = typeof msg.mx === 'number' && Number.isFinite(msg.mx) ? msg.mx : 0;
        const rawZ = typeof msg.mz === 'number' && Number.isFinite(msg.mz) ? msg.mz : 0;
        const clampedX = Math.max(-1, Math.min(1, rawX));
        const clampedZ = Math.max(-1, Math.min(1, rawZ));
        const len = Math.hypot(clampedX, clampedZ);
        fighter.input.mx = len > 1 ? clampedX / len : clampedX;
        fighter.input.mz = len > 1 ? clampedZ / len : clampedZ;
        return;
      }

      if (type === 'punch') {
        if (room.phase !== 'fighting' || fighter.headPopped || fighter.hitStun > 0.12) return;
        const hand = msg.hand === 'R' ? 'R' : 'L';
        const p = fighter.punches[hand];
        if (p.active || p.cooldown > 0 || now - fighter.lastPunchReqMs < 110) return;
        fighter.lastPunchReqMs = now;
        p.active = true;
        p.phase = 0;
        p.hitRegistered = false;

        // Subtle arcade punch lunge toward opponent
        const opp = room.fighters[meta.slot === 0 ? 1 : 0];
        const ldx = opp.x - fighter.x;
        const ldz = opp.z - fighter.z;
        const lDist = Math.hypot(ldx, ldz);
        if (lDist > 0.72 && lDist < 2.25) {
          fighter.vx += (ldx / lDist) * 1.15;
          fighter.vz += (ldz / lDist) * 1.15;
        }

        broadcastRoom(room, { type: 'event', event: 'punch', fighterId: fighter.id, hand });
        return;
      }

      if (type === 'rematch') {
        if (room.phase !== 'matchEnd') return;
        const player = room.players[meta.slot];
        if (!player) return;
        player.rematchReady = true;
        broadcastRoom(room, {
          type: 'event',
          event: 'rematchVote',
          slot: meta.slot
        });
        if (room.players[0]?.rematchReady && room.players[1]?.rematchReady) {
          room.fighters[0].roundsWon = 0;
          room.fighters[1].roundsWon = 0;
          startRoomRound(room, 1);
        }
      }
    });

    ws.on('close', () => {
      leaveCurrentRoom(ws);
    });
  });

  // 40 Hz Server-Authoritative Simulation Loop
  setInterval(() => {
    const now = Date.now();
    for (const [code, room] of rooms.entries()) {
      if (now - room.lastActivityMs > 180_000) {
        rooms.delete(code);
        continue;
      }
      stepRoomPhysics(room, TICK_DT);
      room.tickCount++;
      if (room.phase === 'fighting' || room.phase === 'ko' || room.phase === 'intro') {
        if (room.tickCount % BROADCAST_EVERY_N_TICKS === 0) {
          broadcastRoom(room, serializeRoomState(room));
        }
      } else if (room.phase === 'matchEnd' && room.tickCount % 10 === 0) {
        broadcastRoom(room, serializeRoomState(room));
      }
    }
  }, 1000 / TICK_RATE_HZ);

  // Heartbeat & Lobby Presence Broadcast (every 8s)
  setInterval(() => {
    const lobbyPayload = JSON.stringify({
      type: 'lobby',
      onlinePlayers: wss.clients.size,
      activeRooms: rooms.size
    });
    for (const ws of wss.clients) {
      const meta = clientMeta.get(ws);
      if (meta && !meta.isAlive) {
        ws.terminate();
        continue;
      }
      if (meta) meta.isAlive = false;
      ws.ping();
      if (ws.readyState === WebSocket.OPEN) {
        ws.send(lobbyPayload);
      }
    }
  }, 8000);

  server.listen(PORT, '0.0.0.0', () => {
    console.log(`Tap Pow server listening on http://0.0.0.0:${PORT}`);
  });
}

startServer().catch((err) => {
  console.error('Failed to start server:', err);
  process.exit(1);
});

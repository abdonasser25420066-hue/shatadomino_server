// Shata domino online server — zero dependencies (Node >= 18).
// Transport: plain HTTP API (POST /api/call + long-poll GET /api/poll),
// because raw WebSocket proved unreliable on some phones/networks while
// ordinary HTTPS worked. The old WebSocket upgrade is still accepted so
// older game versions keep working; both share the same session logic.
// Accounts (unique username + unique Gmail, numeric ID), Discord-style
// rooms (public / private with code), realtime text chat, always-on
// voice (mu-law frames relayed as binary WebSocket frames), and domino
// matches played inside rooms: the room owner hosts the game state and
// the server relays game lines between the seated players.
// Data persists in data.json next to this file (override with DATA_FILE).
const http = require('http');
const crypto = require('crypto');
const fs = require('fs');
const path = require('path');

const PORT = process.env.PORT || 8080;
const DATA_FILE = process.env.DATA_FILE || path.join(__dirname, 'data.json');
const GOOGLE_CLIENT_ID = process.env.GOOGLE_CLIENT_ID || '';
const GOOGLE_CLIENT_SECRET = process.env.GOOGLE_CLIENT_SECRET || '';

let db = { nextId: 100001, nextRoom: 1, users: [], rooms: [] };
let dataLoadError = '';
try {
  db = Object.assign(db, JSON.parse(fs.readFileSync(DATA_FILE, 'utf8')));
} catch (e) {
  if (e.code !== 'ENOENT') dataLoadError = e.code + ': ' + e.message;
}
// rooms live only while people are inside them: members are ephemeral,
// so any room persisted from a previous run is empty now — drop it
db.rooms = [];
console.log('[data] file=' + DATA_FILE + ' users=' + db.users.length +
  (dataLoadError ? ' loadError=' + dataLoadError : ''));
let saveTimer = null;
let dataSaveError = '';
function save() {
  clearTimeout(saveTimer);
  saveTimer = setTimeout(() => {
    try {
      fs.mkdirSync(path.dirname(DATA_FILE), { recursive: true });
      const tmp = DATA_FILE + '.tmp';
      fs.writeFileSync(tmp, JSON.stringify(db));
      fs.renameSync(tmp, DATA_FILE); // atomic: never a half-written file
      dataSaveError = '';
    } catch (e) {
      dataSaveError = e.code + ': ' + e.message;
      console.error('[data] SAVE FAILED ' + DATA_FILE + ' ' + dataSaveError);
    }
  }, 200);
}
function hashPass(pass, salt) {
  return crypto.scryptSync(pass, salt, 64).toString('hex');
}
function newToken() { return crypto.randomBytes(32).toString('hex'); }
function publicUser(u) { return { id: u.id, name: u.name, email: u.email }; }
function findByEmail(email) {
  email = String(email || '').trim().toLowerCase();
  return db.users.find(u => u.email === email);
}
function findByName(name) {
  name = String(name || '').trim().toLowerCase();
  return db.users.find(u => u.name.toLowerCase() === name);
}
function findByToken(token) {
  if (!token) return null;
  return db.users.find(u => (u.tokens || []).includes(token)) || null;
}
function issueSession(u) {
  const token = newToken();
  u.tokens = (u.tokens || []).slice(-4); u.tokens.push(token); save();
  return token;
}
// returns {user} or {err}
function createUser(name, email, passHash, salt, googleSub) {
  name = String(name || '').trim();
  email = String(email || '').trim().toLowerCase();
  if (name.length < 2 || name.length > 24) return { err: 'اليوزر نيم من حرفين لـ24' };
  if (!/^[^@\s]+@[^@\s]+\.[^@\s]+$/.test(email)) return { err: 'اكتب جيميل صح' };
  if (findByName(name)) return { err: 'اليوزر نيم ده متاخد' };
  if (findByEmail(email)) return { err: 'الجيميل ده متسجل قبل كده' };
  const u = { id: db.nextId++, name, email, passHash: passHash || '', salt: salt || '',
              googleSub: googleSub || '', tokens: [], created: Date.now() };
  db.users.push(u); save();
  return { user: u };
}

// ---------- rooms (members are ephemeral) ----------
const roomMembers = new Map(); // roomId -> Set<client>
const roomGames = new Map();   // roomId -> {type,seats,hostId,fillAi,players:[{id,name,slot,seat,left}]}
function gameView(roomId) {
  const g = roomGames.get(roomId);
  if (!g) return { state: 'waiting' };
  return { state: 'playing', type: g.type, seats: g.seats, hostId: g.hostId,
           fillAi: g.fillAi,
           players: g.players.map(p => ({ id: p.id, name: p.name, slot: p.slot, seat: p.seat, left: !!p.left })) };
}
function roomView(r, forUser) {
  const members = roomMembers.get(r.id);
  const v = { id: r.id, name: r.name, priv: !!r.priv, owner: r.ownerName,
              ownerId: r.ownerId, count: members ? members.size : 0,
              game: gameView(r.id) };
  if (forUser && r.ownerId === forUser.id && r.priv) v.code = r.code;
  return v;
}
function memberList(roomId) {
  const out = [];
  for (const c of roomMembers.get(roomId) || [])
    out.push({ id: c.user.id, name: c.user.name, slot: c.slot });
  return out;
}

// ---------- WebSocket (RFC6455, server side) ----------
const clients = new Set();
function wsAccept(key) {
  return crypto.createHash('sha1')
    .update(key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64');
}
function wsFrame(opcode, payload) {
  const len = payload.length;
  let head;
  if (len < 126) { head = Buffer.alloc(2); head[1] = len; }
  else if (len < 65536) { head = Buffer.alloc(4); head[1] = 126; head.writeUInt16BE(len, 2); }
  else { head = Buffer.alloc(10); head[1] = 127; head.writeBigUInt64BE(BigInt(len), 2); }
  head[0] = 0x80 | opcode;
  return Buffer.concat([head, payload]);
}
class Client {
  constructor(sock) {
    this.sock = sock || null; this.buf = Buffer.alloc(0); this.frag = [];
    this.user = null; this.roomId = null; this.slot = -1; this.alive = true;
    // HTTP transport state (sock == null): events queue with a per-session
    // sequence number, delivered by long-polling; lastSeen drives expiry
    this.httpId = null; this.queue = []; this.seq = 0;
    this.lastSeen = Date.now(); this.pollWaiters = [];
    clients.add(this);
    if (this.sock) {
      sock.on('data', d => this.onData(d));
      sock.on('close', () => this.close());
      sock.on('error', () => this.close());
    }
  }
  send(obj) { this.raw(1, Buffer.from(JSON.stringify(obj))); }
  sendBin(buf) { this.raw(2, buf); }
  raw(op, payload) {
    if (this.sock) { try { this.sock.write(wsFrame(op, payload)); } catch (e) {} return; }
    // HTTP: queue the event for the next poll. Voice is droppable under
    // pressure; text/game events are not.
    let ev;
    if (op === 2) {
      ev = { t: 'voice', slot: payload[0] & 0xff,
             data: payload.slice(1).toString('base64') };
    } else if (op === 1) {
      try { ev = JSON.parse(payload.toString('utf8')); } catch (e) { return; }
    } else return; // ws ping/pong frames have no HTTP meaning
    ev._seq = ++this.seq;
    this.queue.push(ev);
    if (this.queue.length > 400)
      this.queue = this.queue.filter(e => e.t !== 'voice')
        .concat(this.queue.filter(e => e.t === 'voice').slice(-50))
        .sort((x, y) => x._seq - y._seq);
    const waiters = this.pollWaiters; this.pollWaiters = [];
    for (const w of waiters) w();
  }
  close() {
    if (!this.alive) return; this.alive = false;
    this.leaveRoom(true);
    clients.delete(this);
    if (this.httpId) httpSessions.delete(this.httpId);
    const waiters = this.pollWaiters; this.pollWaiters = [];
    for (const w of waiters) w();
    try { if (this.sock) this.sock.destroy(); } catch (e) {}
  }
  onData(d) {
    this.buf = Buffer.concat([this.buf, d]);
    while (true) {
      if (this.buf.length < 2) return;
      const b0 = this.buf[0], b1 = this.buf[1];
      const fin = !!(b0 & 0x80), op = b0 & 0x0f, masked = !!(b1 & 0x80);
      let len = b1 & 0x7f, off = 2;
      if (len === 126) { if (this.buf.length < 4) return; len = this.buf.readUInt16BE(2); off = 4; }
      else if (len === 127) {
        if (this.buf.length < 10) return;
        len = Number(this.buf.readBigUInt64BE(2)); off = 10;
      }
      if (len > 262144) { this.close(); return; }
      let mask = null;
      if (masked) { if (this.buf.length < off + 4) return; mask = this.buf.slice(off, off + 4); off += 4; }
      if (this.buf.length < off + len) return;
      let payload = this.buf.slice(off, off + len);
      this.buf = this.buf.slice(off + len);
      if (mask) { payload = Buffer.from(payload); for (let i = 0; i < payload.length; i++) payload[i] ^= mask[i % 4]; }
      if (op === 8) { this.raw(8, Buffer.alloc(0)); this.close(); return; }
      if (op === 9) { this.raw(10, payload); continue; }
      if (op === 10) continue;
      this.frag.push(payload);
      if (!fin) continue;
      const full = Buffer.concat(this.frag); this.frag = [];
      if (op === 2 || (op === 0 && this.fragBinary)) this.onVoice(full);
      else this.onText(full.toString('utf8'));
      this.fragBinary = op === 2;
    }
  }
  err(msg) { this.send({ t: 'err', msg }); }
  authOk(u) {
    this.user = u;
    this.send({ t: 'auth_ok', token: issueSession(u), user: publicUser(u) });
    this.sendRooms();
  }
  sendRooms() {
    // only rooms with people inside are ever listed
    const live = db.rooms.filter(r => (roomMembers.get(r.id) || new Set()).size > 0);
    this.send({ t: 'rooms', rooms: live.map(r => roomView(r, this.user)) });
  }
  broadcastRooms() { for (const c of clients) if (c.user) c.sendRooms(); }
  leaveRoom(silent) {
    if (this.roomId == null) return;
    const roomId = this.roomId;
    const set = roomMembers.get(roomId);
    // leaving mid-match: host leaving ends the match for everyone; a
    // seated player leaving is reported so the host can put Ai in the seat
    const g = roomGames.get(roomId);
    if (g && this.user) {
      const me = g.players.find(p => p.id === this.user.id && !p.left);
      if (me) {
        me.left = true;
        if (g.hostId === this.user.id) {
          roomGames.delete(roomId);
          if (set) for (const c of set) if (c !== this)
            c.send({ t: 'game_end', reason: 'host_left', name: this.user.name });
        } else if (set) for (const c of set) if (c !== this)
          c.send({ t: 'game_left', id: this.user.id, name: this.user.name, seat: me.seat });
      }
    }
    if (set) {
      set.delete(this);
      const r = db.rooms.find(x => x.id === roomId);
      if (set.size === 0) {
        // last one out: the room is deleted immediately
        roomMembers.delete(roomId);
        roomGames.delete(roomId);
        db.rooms = db.rooms.filter(x => x.id !== roomId);
        save();
      } else {
        // owner left but people remain: ownership passes to the
        // longest-present member so the room can still start matches
        if (r && this.user && r.ownerId === this.user.id) {
          const next = [...set][0];
          r.ownerId = next.user.id; r.ownerName = next.user.name; save();
          for (const c of set)
            c.send({ t: 'sys', text: next.user.name + ' بقى صاحب الروم 👑' });
        }
        for (const c of set) {
          c.send({ t: 'members', members: memberList(roomId),
                   room: r ? roomView(r, c.user) : null });
          c.send({ t: 'sys', text: this.user.name + ' خرج' });
        }
      }
    }
    this.roomId = null; this.slot = -1;
    if (!silent) { this.send({ t: 'left' }); this.sendRooms(); }
    this.broadcastRooms();
  }
  joinRoom(r) {
    this.leaveRoom(true);
    if (!roomMembers.has(r.id)) roomMembers.set(r.id, new Set());
    const set = roomMembers.get(r.id);
    const used = new Set([...set].map(c => c.slot));
    this.slot = 0; while (used.has(this.slot)) this.slot++;
    this.roomId = r.id; set.add(this);
    this.send({ t: 'joined', room: roomView(r, this.user),
                members: memberList(r.id), history: r.history || [] });
    for (const c of set) if (c !== this) {
      c.send({ t: 'members', members: memberList(r.id), room: roomView(r, c.user) });
      c.send({ t: 'sys', text: this.user.name + ' دخل' });
    }
    this.broadcastRooms();
  }
  onVoice(payload) {
    if (!this.user || this.roomId == null || payload.length > 8192) return;
    const frame = Buffer.concat([Buffer.from([this.slot & 0xff]), payload]);
    for (const c of roomMembers.get(this.roomId) || [])
      if (c !== this) c.sendBin(frame);
  }
  async onText(text) {
    let m; try { m = JSON.parse(text); } catch (e) { return; }
    try { await this.handle(m); } catch (e) { this.err('حصل خطأ، جرّب تاني'); }
  }
  async handle(m) {
    switch (m.t) {
      case 'register': {
        const pass = String(m.pass || '');
        if (pass.length < 4) return this.err('كلمة السر 4 حروف على الأقل');
        const salt = crypto.randomBytes(16).toString('hex');
        const r = createUser(m.name, m.email, hashPass(pass, salt), salt);
        if (r.err) return this.err(r.err);
        return this.authOk(r.user);
      }
      case 'login': {
        const who = String(m.login || m.email || m.name || '').trim();
        const u = who.includes('@') ? findByEmail(who) : findByName(who);
        if (!u || !u.passHash) return this.err('بيانات الدخول غلط');
        const h = hashPass(String(m.pass || ''), u.salt);
        if (!crypto.timingSafeEqual(Buffer.from(h), Buffer.from(u.passHash)))
          return this.err('بيانات الدخول غلط');
        return this.authOk(u);
      }
      case 'logout': {
        if (this.user && m.token)
          this.user.tokens = (this.user.tokens || []).filter(t => t !== m.token);
        save(); this.leaveRoom(true); this.user = null;
        return this.send({ t: 'logged_out' });
      }
      case 'auth': {
        const u = findByToken(m.token);
        if (!u) return this.err('سجّل دخول تاني');
        this.user = u;
        this.send({ t: 'auth_ok', token: m.token, user: publicUser(u) });
        return this.sendRooms();
      }
      case 'google': { // idToken from Google sign-in
        const u = await userFromGoogleIdToken(m.idToken);
        if (!u) return this.err('ربط جيميل ما نفعش');
        return this.authOk(u);
      }
      case 'oauth_poll': {
        const s = oauthStates.get(String(m.state || ''));
        if (!s) return this.send({ t: 'oauth_wait' });
        oauthStates.delete(String(m.state));
        if (s.err) return this.err(s.err);
        return this.authOk(s.user);
      }
      case 'rooms': if (this.user) this.sendRooms(); return;
      case 'search': {
        if (!this.user) return this.err('سجّل دخول الأول');
        const q = String(m.q || '').trim().toLowerCase();
        const hits = db.users.filter(u =>
          String(u.id) === q || u.name.toLowerCase().includes(q))
          .slice(0, 20).map(u => ({ id: u.id, name: u.name }));
        return this.send({ t: 'search', hits });
      }
      case 'create': {
        if (!this.user) return this.err('سجّل دخول الأول');
        const name = String(m.name || '').trim().slice(0, 40);
        if (name.length < 2) return this.err('اكتب اسم الروم');
        const r = { id: db.nextRoom++, name, priv: !!m.priv,
          code: m.priv ? String(1000 + Math.floor(Math.random() * 9000)) : '',
          ownerId: this.user.id, ownerName: this.user.name, history: [] };
        db.rooms.push(r); save();
        return this.joinRoom(r);
      }
      case 'join': {
        if (!this.user) return this.err('سجّل دخول الأول');
        const r = db.rooms.find(x => x.id === m.id);
        if (!r) return this.err('الروم ده مش موجود');
        if (r.priv && r.ownerId !== this.user.id && String(m.code || '') !== r.code)
          return this.err('كود الروم غلط');
        return this.joinRoom(r);
      }
      case 'leave': return this.leaveRoom(false);
      case 'chat': {
        if (!this.user || this.roomId == null) return;
        const text = String(m.text || '').trim().slice(0, 500);
        if (!text) return;
        const r = db.rooms.find(x => x.id === this.roomId);
        const msg = { from: this.user.name, fromId: this.user.id, text, at: Date.now() };
        if (r) { r.history = (r.history || []).concat(msg).slice(-50); save(); }
        for (const c of roomMembers.get(this.roomId) || [])
          c.send({ t: 'chat', ...msg });
        return;
      }
      case 'game_start': {
        if (!this.user || this.roomId == null) return this.err('ادخل روم الأول');
        const r = db.rooms.find(x => x.id === this.roomId);
        if (!r || r.ownerId !== this.user.id) return this.err('صاحب الروم بس يبدأ');
        if (roomGames.has(r.id)) return this.err('في ماتش شغال');
        const seats = m.seats === 4 ? 4 : 2;
        const type = m.type === 1 ? 1 : 0;
        const fillAi = m.fillAi !== false;
        const members = [...(roomMembers.get(r.id) || [])];
        if (members.length > seats) return this.err('العدد أكبر من الكراسي');
        if (!fillAi && members.length < seats) return this.err('محتاج لاعبين');
        // owner sits at seat 0 (host), the rest in join order
        members.sort((x, y) => (y.user.id === r.ownerId) - (x.user.id === r.ownerId)
                               || x.slot - y.slot);
        const g = { type, seats, hostId: this.user.id, fillAi,
          players: members.map((c, i) => ({ id: c.user.id, name: c.user.name,
                                            slot: c.slot, seat: i, left: false })) };
        roomGames.set(r.id, g);
        const out = { t: 'game_start', roomId: r.id, ...gameView(r.id) };
        for (const c of roomMembers.get(r.id) || []) c.send(out);
        return this.broadcastRooms();
      }
      case 'game': {
        // relay one game line (STATE / MOVE / DRAW / PASS / CHAT) between
        // the seated players; the host owns the state, like Wi-Fi play
        if (!this.user || this.roomId == null) return;
        const g = roomGames.get(this.roomId);
        if (!g) return;
        const me = g.players.find(p => p.id === this.user.id && !p.left);
        if (!me) return;
        const line = String(m.line || '');
        if (!line || line.length > 16384) return;
        const out = { t: 'game', line, fromId: this.user.id,
                      fromName: this.user.name, fromSeat: me.seat };
        const set = roomMembers.get(this.roomId) || [];
        if (m.to) { // host -> one player (their personal STATE)
          for (const c of set) if (c.user && c.user.id === m.to) c.send(out);
        } else if (g.hostId === this.user.id) {
          for (const c of set) if (c !== this) c.send(out);
        } else { // player -> host only
          for (const c of set) if (c.user && c.user.id === g.hostId) c.send(out);
        }
        return;
      }
      case 'game_leave': {
        // leave the match but stay in the room (host puts Ai in the seat)
        if (!this.user || this.roomId == null) return;
        const g = roomGames.get(this.roomId);
        if (!g) return;
        const me = g.players.find(p => p.id === this.user.id && !p.left);
        if (!me) return;
        me.left = true;
        const set = roomMembers.get(this.roomId) || [];
        if (g.hostId === this.user.id) {
          roomGames.delete(this.roomId);
          for (const c of set) if (c !== this)
            c.send({ t: 'game_end', reason: 'host_left', name: this.user.name });
          this.broadcastRooms();
        } else {
          for (const c of set) if (c !== this)
            c.send({ t: 'game_left', id: this.user.id, name: this.user.name, seat: me.seat });
        }
        return;
      }
      case 'game_end': {
        if (!this.user || this.roomId == null) return;
        const g = roomGames.get(this.roomId);
        if (!g || g.hostId !== this.user.id) return;
        roomGames.delete(this.roomId);
        for (const c of roomMembers.get(this.roomId) || [])
          if (c !== this) c.send({ t: 'game_end', reason: 'ended', name: this.user.name });
        return this.broadcastRooms();
      }
      case 'ping': return this.send({ t: 'pong' });
    }
  }
}


// ---------- HTTP API (the transport the game uses since 7.5) ----------
// POST /api/call  {sid?, msg}      -> {sid, seq}   (events via poll)
// POST /api/voice {sid, data:b64}  -> {ok}         (mu-law chunk)
// GET  /api/poll?sid=&since=&wait= -> {seq, events:[...]}  (long-poll)
// GET  /api/ping                   -> {ok:true}
const httpSessions = new Map(); // sid -> Client
function readBody(req) {
  return new Promise((resolve, reject) => {
    const chunks = []; let len = 0;
    req.on('data', d => { len += d.length; if (len > 262144) { reject(new Error('big')); req.destroy(); } else chunks.push(d); });
    req.on('end', () => resolve(Buffer.concat(chunks).toString('utf8')));
    req.on('error', reject);
  });
}
function jsonRes(res, code, obj) {
  const body = JSON.stringify(obj);
  res.writeHead(code, { 'Content-Type': 'application/json; charset=utf-8',
                        'Cache-Control': 'no-store' });
  res.end(body);
}
function httpSession(sid) {
  let c = sid ? httpSessions.get(String(sid)) : null;
  if (c && !c.alive) c = null;
  if (!c) {
    c = new Client(null);
    c.httpId = crypto.randomBytes(18).toString('hex');
    httpSessions.set(c.httpId, c);
  }
  c.lastSeen = Date.now();
  return c;
}
async function handleApi(req, res, url) {
  if (url.pathname === '/api/ping') return jsonRes(res, 200, {
    ok: true, dataFile: DATA_FILE, users: db.users.length,
    loadError: dataLoadError, saveError: dataSaveError });
  if (url.pathname === '/api/poll' && req.method === 'GET') {
    const c = httpSessions.get(String(url.searchParams.get('sid') || ''));
    if (!c || !c.alive) return jsonRes(res, 410, { err: 'session' });
    c.lastSeen = Date.now();
    const since = Number(url.searchParams.get('since') || 0) || 0;
    const wait = Math.min(15000, Math.max(0,
      Number(url.searchParams.get('wait') || 12000) || 0));
    const ready = () => c.queue.some(e => e._seq > since);
    if (!ready() && wait > 0 && c.alive) {
      await new Promise(resolve => {
        const timer = setTimeout(resolve, wait);
        c.pollWaiters.push(() => { clearTimeout(timer); resolve(); });
      });
      c.lastSeen = Date.now();
    }
    const events = c.queue.filter(e => e._seq > since).slice(0, 200);
    // prune what this client has now seen (it polls in order)
    if (events.length) {
      const upto = events[events.length - 1]._seq;
      c.queue = c.queue.filter(e => e._seq > upto);
    }
    return jsonRes(res, 200, { seq: c.seq, events });
  }
  if ((url.pathname === '/api/call' || url.pathname === '/api/voice')
      && req.method === 'POST') {
    let body;
    try { body = JSON.parse(await readBody(req) || '{}'); }
    catch (e) { return jsonRes(res, 400, { err: 'bad json' }); }
    const c = httpSession(body.sid);
    if (url.pathname === '/api/voice') {
      const buf = Buffer.from(String(body.data || ''), 'base64');
      if (buf.length) c.onVoice(buf);
      return jsonRes(res, 200, { ok: true, sid: c.httpId });
    }
    if (body.msg && typeof body.msg === 'object') {
      try { await c.handle(body.msg); }
      catch (e) { c.err('حصل خطأ، جرّب تاني'); }
    }
    return jsonRes(res, 200, { sid: c.httpId, seq: c.seq });
  }
  return jsonRes(res, 404, { err: 'not found' });
}
// HTTP sessions that stop polling are gone (app closed / network lost):
// leave their room / match seat exactly like a dropped socket would.
const SESSION_TTL_MS = Number(process.env.SESSION_TTL_MS || 45000);
setInterval(() => {
  const now = Date.now();
  for (const c of [...httpSessions.values()])
    if (now - c.lastSeen > SESSION_TTL_MS) c.close();
}, Math.min(10000, Math.max(250, Math.floor(SESSION_TTL_MS / 3))));

// ---------- Google sign-in ----------
async function verifyGoogleIdToken(idToken) {
  if (!GOOGLE_CLIENT_ID || !idToken) return null;
  const res = await fetch('https://oauth2.googleapis.com/tokeninfo?id_token=' +
    encodeURIComponent(idToken));
  if (!res.ok) return null;
  const info = await res.json();
  if (info.aud !== GOOGLE_CLIENT_ID || info.email_verified !== 'true') return null;
  return info; // {sub, email, name}
}
async function userFromGoogleIdToken(idToken) {
  const info = await verifyGoogleIdToken(idToken);
  if (!info) return null;
  let u = db.users.find(x => x.googleSub === info.sub) || findByEmail(info.email);
  if (u) { u.googleSub = info.sub; save(); return u; }
  let base = (info.name || info.email.split('@')[0]).trim().slice(0, 20) || 'لاعب';
  let name = base, n = 1;
  while (findByName(name)) name = base + (++n);
  const r = createUser(name, info.email, '', '', info.sub);
  return r.user || null;
}
const oauthStates = new Map(); // state -> {user} | {err}

const server = http.createServer(async (req, res) => {
  const url = new URL(req.url, 'http://x');
  if (url.pathname.startsWith('/api/')) {
    try { return await handleApi(req, res, url); }
    catch (e) { try { return jsonRes(res, 500, { err: 'server' }); } catch (e2) {} return; }
  }
  if (url.pathname === '/') {
    res.writeHead(200, { 'Content-Type': 'text/plain; charset=utf-8' });
    return res.end('Shata domino server شغال ✅');
  }
  if (url.pathname === '/oauth/callback') {
    const code = url.searchParams.get('code');
    const state = url.searchParams.get('state') || '';
    const done = (ok) => {
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
      res.end('<h2 dir="rtl">' + (ok ? 'تمام ✅ ارجع للعبة' : 'ما نفعش، جرّب تاني') + '</h2>');
    };
    if (!code || !GOOGLE_CLIENT_ID || !GOOGLE_CLIENT_SECRET) {
      oauthStates.set(state, { err: 'ربط جيميل لسه ما اتظبطش' }); return done(false);
    }
    try {
      const proto = req.headers['x-forwarded-proto'] || 'http';
      const redirect = proto + '://' + req.headers.host + '/oauth/callback';
      const tokRes = await fetch('https://oauth2.googleapis.com/token', {
        method: 'POST', headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
        body: new URLSearchParams({ code, client_id: GOOGLE_CLIENT_ID,
          client_secret: GOOGLE_CLIENT_SECRET, redirect_uri: redirect,
          grant_type: 'authorization_code' }) });
      const tok = await tokRes.json();
      const u = tok.id_token ? await userFromGoogleIdToken(tok.id_token) : null;
      oauthStates.set(state, u ? { user: u } : { err: 'ربط جيميل ما نفعش' });
      return done(!!u);
    } catch (e) { oauthStates.set(state, { err: 'ربط جيميل ما نفعش' }); return done(false); }
  }
  res.writeHead(404); res.end();
});
server.on('upgrade', (req, sock) => {
  const key = req.headers['sec-websocket-key'];
  if (!key) { sock.destroy(); return; }
  sock.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\n' +
    'Connection: Upgrade\r\nSec-WebSocket-Accept: ' + wsAccept(key) + '\r\n\r\n');
  sock.setNoDelay(true);
  new Client(sock);
});
setInterval(() => { for (const c of clients) if (c.sock) c.raw(9, Buffer.alloc(0)); }, 30000);
server.listen(PORT, () => console.log('Shata domino server on :' + PORT));

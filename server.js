// Shata domino online server — zero dependencies (Node >= 18).
// Accounts (unique username + unique Gmail, numeric ID), Discord-style
// rooms (public / private with code), realtime text chat and push-to-talk
// voice (mu-law frames relayed as binary WebSocket frames).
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
try { db = Object.assign(db, JSON.parse(fs.readFileSync(DATA_FILE, 'utf8'))); } catch (e) {}
let saveTimer = null;
function save() {
  clearTimeout(saveTimer);
  saveTimer = setTimeout(() => {
    try { fs.writeFileSync(DATA_FILE, JSON.stringify(db)); } catch (e) {}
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
function roomView(r, forUser) {
  const members = roomMembers.get(r.id);
  const v = { id: r.id, name: r.name, priv: !!r.priv, owner: r.ownerName,
              count: members ? members.size : 0 };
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
    this.sock = sock; this.buf = Buffer.alloc(0); this.frag = [];
    this.user = null; this.roomId = null; this.slot = -1; this.alive = true;
    clients.add(this);
    sock.on('data', d => this.onData(d));
    sock.on('close', () => this.close());
    sock.on('error', () => this.close());
  }
  send(obj) { this.raw(1, Buffer.from(JSON.stringify(obj))); }
  sendBin(buf) { this.raw(2, buf); }
  raw(op, payload) { try { this.sock.write(wsFrame(op, payload)); } catch (e) {} }
  close() {
    if (!this.alive) return; this.alive = false;
    this.leaveRoom(true);
    clients.delete(this);
    try { this.sock.destroy(); } catch (e) {}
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
    this.send({ t: 'rooms', rooms: db.rooms.map(r => roomView(r, this.user)) });
  }
  broadcastRooms() { for (const c of clients) if (c.user) c.sendRooms(); }
  leaveRoom(silent) {
    if (this.roomId == null) return;
    const set = roomMembers.get(this.roomId);
    if (set) {
      set.delete(this);
      for (const c of set) {
        c.send({ t: 'members', members: memberList(this.roomId) });
        c.send({ t: 'sys', text: this.user.name + ' خرج' });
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
      c.send({ t: 'members', members: memberList(r.id) });
      c.send({ t: 'sys', text: this.user.name + ' دخل' });
    }
    this.broadcastRooms();
  }
  onVoice(payload) {
    if (!this.user || this.roomId == null || payload.length > 4096) return;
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
        const u = findByEmail(m.email);
        if (!u || !u.passHash) return this.err('الجيميل أو كلمة السر غلط');
        const h = hashPass(String(m.pass || ''), u.salt);
        if (!crypto.timingSafeEqual(Buffer.from(h), Buffer.from(u.passHash)))
          return this.err('الجيميل أو كلمة السر غلط');
        return this.authOk(u);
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
      case 'ping': return this.send({ t: 'pong' });
    }
  }
}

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
setInterval(() => { for (const c of clients) c.raw(9, Buffer.alloc(0)); }, 30000);
server.listen(PORT, () => console.log('Shata domino server on :' + PORT));

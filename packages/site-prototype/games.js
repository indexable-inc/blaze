// Things to play. Each is a function that makes a fresh one and returns:
//   view        [w, h]: the part of its world that is always visible, with 0, 0 in the middle
//   step(dt, i) i: { x, y in its world, down, hit, left, right, up, back, vw, vh, demo }
//   draw(g, i)  in its world; g is a 2D context
//   score()     a number or a text, and over() once it is lost
// With i.demo it plays by itself. All colours come from one small set.
{
const C = window.INKS = { ink: '#151515', bone: '#efebe2', orange: '#ff6a00', peach: '#ffb98a', plum: '#5b2a86', lilac: '#c9aef0', petrol: '#0f4a5a', sky: '#8ed3e0', white: '#ffffff' };
const TAU = Math.PI * 2, clamp = (x, a, b) => Math.max(a, Math.min(b, x)), mix = (a, b, t) => a + (b - a) * t, rnd = (a = 1, b = 0) => b + Math.random() * (a - b), pick = a => a[Math.floor(Math.random() * a.length)];
const turn = (a, b) => Math.atan2(Math.sin(b - a), Math.cos(b - a));
const disc = (g, x, y, r) => { g.beginPath(); g.arc(x, y, Math.max(r, 0), 0, TAU); g.fill(); };
const put = (g, text, x, y, size, align = 'center') => { g.save(); g.translate(x, y); g.scale(size / 100, size / 100); g.font = '100px "Blaze Mono", monospace'; g.textAlign = align; g.fillText(text, 0, 0); g.restore(); };
const beep = (...a) => window.beep?.(...a);

// ---- Plop: two that are the same become one that is larger
function plop() {
  const R = [.40, .56, .76, .98, 1.22, 1.50, 1.82, 2.18, 2.6], COL = [C.bone, C.peach, C.sky, C.orange, '#e0566f', C.petrol, C.white, C.plum, C.ink];
  const W = 5, FLOOR = 6.6, LINE = -4.6; let balls = [], next = 0, after = 1, wait = 0, points = 0, lost = 0, high = 0, at = 0, aim = 0, chain = 0, bits = [];
  const add = (x, y, n) => { const b = { x, y, ox: x, oy: y, n, r: R[n], size: .2, a: 0, age: 0, blink: rnd(4) }; balls.push(b); return b; };
  const plan = () => { // over the open one of its kind, else where it is lowest
    let best = null; for (let k = 0; k <= 20; k++) { const x = mix(-W + R[next], W - R[next], k / 20); let top = FLOOR, on = null; for (const b of balls) if (Math.abs(b.x - x) < b.r + R[next] * .6) { const y = b.y - Math.sqrt(Math.max(0, (b.r + R[next]) ** 2 - (b.x - x) ** 2)); if (y < top) { top = y; on = b; } } const v = top + (on?.n === next ? 5 : 0) - (on && on.n < next ? 1.5 : 0) + Math.abs(x) * .06; if (!best || v > best.v) best = { v, x }; } return best.x; };
  return {
    view: [13, 16], back: C.lilac,
    step(dt, i) {
      if (lost) { lost += dt; return; }
      wait -= dt; if (i.demo) { if (wait < .1 && !aim) aim = plan(); at = mix(at, aim || at, 1 - Math.exp(-dt * 7)); } else { if (i.left || i.right) at += (i.right - i.left) * dt * 9; else if (i.moved || i.down) at = i.x; }
      at = clamp(at, -W + R[next], W - R[next]);
      if (wait <= 0 && (i.demo ? wait < -.35 : i.up)) { const b = add(at, LINE - 1.1, next); b.size = 1; next = after; after = Math.floor(Math.random() ** 1.4 * 4.4); wait = .5; aim = 0; chain = 0; beep(180, .12, .07); }
      for (let n = 0; n < 5; n++) {
        const h = dt / 5;
        for (const b of balls) { const vx = (b.x - b.ox) * .9985, vy = (b.y - b.oy) * .9985; b.ox = b.x; b.oy = b.y; b.x += vx; b.y += vy + 42 * h * h; b.size += (1 - b.size) * h * 14; b.age += h; }
        for (let k = 0; k < 3; k++) {
          for (let p = 0; p < balls.length; p++) for (let q = p + 1; q < balls.length; q++) {
            const a = balls[p], b = balls[q], dx = b.x - a.x, dy = b.y - a.y, d = Math.hypot(dx, dy) || .001, r = a.r * Math.min(1, a.size + .15) + b.r * Math.min(1, b.size + .15); if (d >= r) continue;
            if (a.n === b.n && a.n < R.length - 1 && a.age > .06 && b.age > .06) {
              balls.splice(q, 1); balls.splice(p, 1); const c = add((a.x + b.x) / 2, (a.y + b.y) / 2, a.n + 1); c.size = .72; c.ox = c.x - (a.x - a.ox + b.x - b.ox) / 3; c.oy = c.y - (a.y - a.oy + b.y - b.oy) / 3; points += (a.n + 1) * (++chain); beep(220 * 2 ** ((a.n * 2 + chain) / 12 * 2), .2, .16);
              for (let j = 0; j < 9; j++) { const t = rnd(TAU), v = rnd(7, 2); bits.push({ x: c.x, y: c.y, vx: Math.cos(t) * v, vy: Math.sin(t) * v, t: .5, c: COL[a.n] }); } p = -1; break;
            }
            const m = a.r * a.r / (a.r * a.r + b.r * b.r), push = (r - d) * .8, nx = dx / d, ny = dy / d, i = push * (1 - m), j = push * m;
            // They move apart without gaining speed; then what still brings them together is taken away.
            a.x -= nx * i; a.ox -= nx * i; a.y -= ny * i; a.oy -= ny * i; b.x += nx * j; b.ox += nx * j; b.y += ny * j; b.oy += ny * j; const v = (b.x - b.ox - a.x + a.ox) * nx + (b.y - b.oy - a.y + a.oy) * ny; if (v < 0) { a.ox -= nx * v * (1 - m); a.oy -= ny * v * (1 - m); b.ox += nx * v * m; b.oy += ny * v * m; }
            const slip = ((b.x - b.ox - a.x + a.ox) * -ny + (b.y - b.oy - a.y + a.oy) * nx) * .05; a.ox += ny * slip; a.oy -= nx * slip; b.ox -= ny * slip; b.oy += nx * slip; a.a += slip / a.r; b.a += slip / b.r;
          }
          for (const b of balls) { if (b.x < -W + b.r) b.x = -W + b.r; if (b.x > W - b.r) b.x = W - b.r; if (b.y > FLOOR - b.r) { b.y = FLOOR - b.r; const v = b.x - b.ox; b.ox += v * .04; b.a += v / b.r * .3; } }
        }
      }
      for (const b of bits) { b.x += b.vx * dt; b.y += b.vy * dt; b.vy += 12 * dt; b.t -= dt; } bits = bits.filter(b => b.t > 0);
      high = balls.some(b => b.age > 1.2 && b.y - b.r < LINE) ? high + dt : 0; if (high > 1.6 || balls.length > 90) { lost = .001; beep(70, .3, .6); }
    },
    draw(g) {
      g.fillStyle = '#00000014'; g.beginPath(); g.roundRect(-W - .28, LINE - .2, W * 2 + .56, FLOOR - LINE + .5, .7); g.fill();
      g.strokeStyle = C.ink; g.lineWidth = .16; g.lineCap = 'round'; g.beginPath(); g.moveTo(-W - .1, LINE - .2); g.lineTo(-W - .1, FLOOR - .5); g.quadraticCurveTo(-W - .1, FLOOR + .1, -W + .5, FLOOR + .1); g.lineTo(W - .5, FLOOR + .1); g.quadraticCurveTo(W + .1, FLOOR + .1, W + .1, FLOOR - .5); g.lineTo(W + .1, LINE - .2); g.stroke();
      if (high > .2) { g.globalAlpha = .5 + .5 * Math.sin(high * 20); g.lineWidth = .06; g.setLineDash([.3, .3]); g.beginPath(); g.moveTo(-W, LINE); g.lineTo(W, LINE); g.stroke(); g.setLineDash([]); g.globalAlpha = 1; }
      const face = (x, y, r, n, a, look, shut) => { g.fillStyle = COL[n]; disc(g, x, y, r); g.fillStyle = n === 8 || n === 5 || n === 7 ? C.white : C.ink; g.save(); g.translate(x, y); g.rotate(clamp(a, -9, 9)); const e = r * .30, lx = look[0] * r * .10, ly = look[1] * r * .10; for (const s of [-1, 1]) { g.beginPath(); g.ellipse(s * e + lx, -r * .06 + ly, r * .085, r * (shut ? .015 : .13), 0, 0, TAU); g.fill(); } g.lineWidth = r * .07; g.strokeStyle = g.fillStyle; g.beginPath(); g.arc(lx, r * .14 + ly, r * .15, .35, Math.PI - .35); g.stroke(); g.restore(); };
      const t = performance.now() / 1000; if (!lost) { g.strokeStyle = '#15151530'; g.lineWidth = .05; g.beginPath(); g.moveTo(at, LINE - 1); g.lineTo(at, FLOOR); g.stroke(); face(at, LINE - 1.1, R[next] * clamp(1 - wait * 2, .1, 1), next, 0, [0, 1], false); }
      for (const b of balls) { let look = [0, 0], d = 1e9; for (const o of balls) if (o !== b && o.n === b.n) { const h = Math.hypot(o.x - b.x, o.y - b.y); if (h < d) { d = h; look = [(o.x - b.x) / h, (o.y - b.y) / h]; } } face(b.x, b.y, b.r * b.size, b.n, b.a, look, (t + b.blink) % 4 < .12); }
      for (const b of bits) { g.fillStyle = b.c; disc(g, b.x, b.y, b.t * .3); }
    },
    score: () => points, over: () => lost,
  };
}

// ---- Sand: a box of things that fall, flow, grow and burn
function sand() {
  const W = 220, H = 138, AIR = 0, SAND = 1, WATER = 2, SEED = 3, FIRE = 4, STONE = 5, OIL = 6, NAMES = ['Sand', 'Water', 'Seed', 'Fire', 'Stone', 'Oil'];
  const RGB = [[21, 21, 21], [255, 185, 138], [54, 134, 156], [120, 176, 110], [255, 106, 0], [98, 96, 104], [91, 42, 134]], cell = new Uint8Array(W * H), life = new Uint8Array(W * H), done = new Uint8Array(W * H), shade = new Uint8Array(W * H).map(() => Math.random() * 34);
  const sheet = document.createElement('canvas'); sheet.width = W; sheet.height = H; const s = sheet.getContext('2d'), img = s.createImageData(W, H), px = new Uint32Array(img.data.buffer);
  let brush = 1, last = null, time = 0, tick = 0, spare = 0;
  const swap = (a, b) => { const c = cell[a], l = life[a], d = shade[a]; cell[a] = cell[b]; life[a] = life[b]; shade[a] = shade[b]; cell[b] = c; life[b] = l; shade[b] = d; done[b] = tick; done[a] = tick; };
  const pour = (x, y, r, what, dense = .5) => { for (let j = -r; j <= r; j++) for (let i = -r; i <= r; i++) { const a = Math.round(x + i), b = Math.round(y + j); if (i * i + j * j > r * r || a < 1 || a >= W - 1 || b < 1 || b >= H - 1 || Math.random() > dense) continue; const k = b * W + a; if (what === AIR || cell[k] === AIR || what === STONE) { cell[k] = what; life[k] = what === FIRE ? rnd(60, 30) : what === SEED ? rnd(40, 14) : 0; shade[k] = rnd(34); } } };
  const slab = (x, y, w, a) => { for (let t = 0; t < w; t += .5) pour(x + Math.cos(a) * t, y + Math.sin(a) * t, 1, STONE, 1); };
  function open() { cell.fill(0); slab(26, 52, 46, .30); slab(192, 44, 42, Math.PI - .34); slab(74, 92, 60, -.04); for (let t = 0; t < 26; t++) { pour(142, 122 - t, 1, STONE, 1); pour(58, 122 - t * .6, 1, STONE, 1); } }
  open();
  const free = k => cell[k] === AIR, loose = k => cell[k] === AIR || cell[k] === WATER || cell[k] === OIL;
  function move() {
    tick = tick % 250 + 1; const right = tick & 1;
    for (let y = H - 2; y > 0; y--) for (let i = 1; i < W - 1; i++) {
      const x = right ? i : W - 1 - i, k = y * W + x, c = cell[k]; if (c === AIR || c === STONE || done[k] === tick) continue; const d = Math.random() < .5 ? 1 : -1;
      if (c === SAND) { if (loose(k + W)) swap(k, k + W); else if (loose(k + W + d) && loose(k + d)) swap(k, k + W + d); }
      else if (c === WATER || c === OIL) {
        const under = o => cell[o] === AIR || c === WATER && cell[o] === OIL; if (under(k + W)) swap(k, k + W); else if (under(k + W + d)) swap(k, k + W + d);
        else { const w = shade[k] & 1 ? 1 : -1; let n = 0; while (n < (c === WATER ? 5 : 2) && x + (n + 1) * w > 0 && x + (n + 1) * w < W - 1 && free(k + (n + 1) * w)) n++; if (n) swap(k, k + n * w); else shade[k] ^= 1; }
      } else if (c === SEED) {
        if (life[k] && free(k + W) && !life[k - W] ) { if (cell[k - 1] !== SEED && cell[k + 1] !== SEED && cell[k - W] !== SEED) { swap(k, k + W); continue; } }
        // It drinks, and grows upwards.
        for (const o of [1, -1, W, -W]) if (cell[k + o] === WATER && Math.random() < .10) { cell[k + o] = AIR; if (life[k] < 90) life[k] += 8; const u = k - W + (Math.random() < .55 ? 0 : d); if (u > W && (free(u) || cell[u] === WATER)) { cell[u] = SEED; life[u] = Math.max(0, life[k] - 2); shade[u] = rnd(34); } }
        if (life[k] > 2 && Math.random() < .02) { const u = k - W + pick([0, 0, 1, -1]); if (u > W && free(u)) { cell[u] = SEED; life[u] = life[k] - 2; shade[u] = rnd(34); life[k] = 1; } }
      } else if (c === FIRE) {
        for (const o of [1, -1, W, -W, W + 1, W - 1]) { const n = cell[k + o]; if (n === WATER) { cell[k] = AIR; if (Math.random() < .5) cell[k + o] = AIR; } else if ((n === SEED && Math.random() < .09) || (n === OIL && Math.random() < .22)) { cell[k + o] = FIRE; life[k + o] = n === OIL ? rnd(90, 50) : rnd(60, 30); done[k + o] = tick; } }
        if (cell[k] !== FIRE) continue; if (life[k]-- < 2) { cell[k] = AIR; continue; } const u = k - W + pick([0, 1, -1]); if (free(u) && Math.random() < .55) swap(k, u);
      }
    }
  }
  const bar = i => { const n = NAMES.length, w = Math.min(16, i.vw / n - 1); return NAMES.map((name, k) => ({ name, k: k + 1, x: (k - (n - 1) / 2) * (w + 1), y: i.vh / 2 - 8, w, h: 8 })); };
  return {
    view: [220, 138], fit: 'cover', back: C.ink, tools: true,
    step(dt, i) {
      time += dt; const x = i.x + W / 2, y = i.y + H / 2;
      if (i.demo) {
        const t = time % 46; if (t < dt * 1.5) open(); if (t < 15) pour(40 + Math.sin(t * .9) * 8, 4, 2, SAND, .25); if (t > 2 && t < 24) pour(176 + Math.sin(t) * 10, 4, 2, WATER, .5); if (t > 5 && t < 20 && Math.random() < .05) pour(rnd(150, 60), 40, 1, SEED, .7); if (t > 9 && t < 15) pour(112, 4, 1, OIL, .5); if (t > 27 && t < 40 && Math.random() < .04) pour(rnd(190, 30), 30, 2, FIRE, .7);
      } else {
        if (i.key >= 1 && i.key <= NAMES.length) brush = i.key; const over = bar(i).find(b => Math.abs(i.x - b.x) < b.w / 2 && Math.abs(i.y - b.y) < b.h / 2);
        if (i.hit && over) { brush = over.k; beep(300 + brush * 60, .15, .05); last = null; i.taken = true; } else if (i.down && !i.taken) { const n = last ? Math.ceil(Math.hypot(x - last[0], y - last[1]) / 2) : 1; for (let k = 1; k <= n; k++) pour(last ? mix(last[0], x, k / n) : x, last ? mix(last[1], y, k / n) : y, brush === STONE ? 2 : 4, brush, brush === STONE ? 1 : .35); last = [x, y]; } if (!i.down) { last = null; i.taken = false; }
      }
      spare = Math.min(spare + dt * 80, 4); while (spare > 1) { move(); spare--; }
    },
    draw(g, i) {
      for (let k = 0; k < W * H; k++) { const c = cell[k], p = RGB[c]; if (!c) { px[k] = 0xff151515; continue; } const d = c === FIRE ? life[k] * 1.6 - 30 : c === WATER ? shade[k] * .3 : c === STONE ? -shade[k] * .5 : -shade[k]; const f = c === FIRE ? [255, clamp(90 + d * 1.4, 60, 220), clamp(d, 0, 120)] : [clamp(p[0] + d, 0, 255), clamp(p[1] + d, 0, 255), clamp(p[2] + d, 0, 255)]; px[k] = 0xff000000 | f[2] << 16 | f[1] << 8 | f[0]; }
      s.putImageData(img, 0, 0); g.imageSmoothingEnabled = false; g.drawImage(sheet, -W / 2, -H / 2);
      if (!i.demo) for (const b of bar(i)) { g.fillStyle = b.k === brush ? `rgb(${RGB[b.k]})` : '#ffffff14'; g.beginPath(); g.roundRect(b.x - b.w / 2, b.y - b.h / 2, b.w, b.h, 1.6); g.fill(); g.fillStyle = b.k === brush && [1, 3, 4].includes(b.k) ? C.ink : C.white; put(g, b.name, b.x, b.y + 1.1, Math.min(3.1, b.w * .3)); }
    },
    score: () => '', over: () => 0,
  };
}

// ---- Swing: hold to hook on, let go to fly
function swing() {
  const p = { x: 0, y: 0, vx: 9, vy: -3 }; let hooks = [], end = -4, hook = null, rope = 0, trail = [], cam = 0, lost = 0, far = 0, shake = 0, gems = [], got = 0, wait = 0;
  function more() { while (end < cam + 60) { end += rnd(8.5, 5.5); hooks.push({ x: end, y: rnd(-3.2, -6.4) }); if (Math.random() < .7) { const n = 4, y = rnd(4, -1); for (let i = 0; i < n; i++) gems.push({ x: end + 2.5 + i * .9, y: y + Math.sin(i / (n - 1) * Math.PI) * 1.2 }); } } hooks = hooks.filter(h => h.x > cam - 24); gems = gems.filter(h => h.x > cam - 24); }
  const best = () => { let b = null, v = 1e9; for (const h of hooks) { const dx = h.x - p.x, d = Math.hypot(dx, h.y - p.y), c = Math.abs(dx - 4) + (dx < -.5 ? 9 : 0) + (d > 13 ? 99 : 0); if (c < v) { v = c; b = h; } } return v < 60 ? b : null; };
  more(); hook = hooks[1]; rope = Math.hypot(hook.x - p.x, hook.y - p.y);
  return {
    view: [26, 17], back: C.petrol,
    step(dt, i) {
      if (lost) { lost += dt; shake *= .9; return; } wait -= dt;
      let hold = i.down || i.keydown;
      if (i.demo) hold = hook ? !(p.vy < -2.2 && p.x > hook.x + rope * .42) && !(p.x > hook.x + rope * .8) : p.vy > -.5 || p.y > 2;
      if (!i.demo && far < 1 && !this.begun) { if (i.tap) this.begun = true; hold = true; }
      if (hold && !hook && wait < 0) { hook = best(); if (hook) { rope = Math.hypot(hook.x - p.x, hook.y - p.y); beep(520, .12, .05); } }
      if (!hold && hook) { hook = null; wait = .06; p.vx += .9; p.vy -= .8; beep(300, .12, .08); }
      const n = 4, h = dt / n; for (let k = 0; k < n; k++) {
        p.vy += 17 * h; if (hook) { rope = Math.max(3, rope - h * 1.1); if (rope > 1.5 && p.y > 4) rope -= h * 5; } p.x += p.vx * h; p.y += p.vy * h;
        if (hook) { const dx = p.x - hook.x, dy = p.y - hook.y, d = Math.hypot(dx, dy); if (d > rope) { const nx = dx / d, ny = dy / d, v = p.vx * nx + p.vy * ny; p.x = hook.x + nx * rope; p.y = hook.y + ny * rope; if (v > 0) { p.vx -= v * nx; p.vy -= v * ny; } const s = Math.hypot(p.vx, p.vy); if (s < 17) { const a = 1 + h * .55; p.vx *= a; p.vy *= a; } } }
      }
      if (p.y < -8.2) { p.y = -8.2; p.vy = Math.abs(p.vy) * .4; }
      gems = gems.filter(q => { if (Math.hypot(q.x - p.x, q.y - p.y) > 1.1) return true; got++; beep(880 * 2 ** ((got % 5) * 2 / 12), .12, .1); return false; });
      far = Math.max(far, p.x); trail.push([p.x, p.y]); if (trail.length > 34) trail.shift(); cam = mix(cam, p.x + 5 + p.vx * .1, 1 - Math.exp(-dt * 6)); more();
      if (p.y > 8.6) { lost = .001; shake = 1; beep(80, .3, .5); }
    },
    draw(g, i) {
      const top = -i.vh / 2, wide = i.vw; g.save(); g.translate(-cam + Math.sin(lost * 90) * shake * .3, 0);
      for (const [k, c, y, s] of [[.75, '#0c3f4d', 3.2, 9], [.5, '#0a3440', 5.2, 6]]) { g.fillStyle = c; g.beginPath(); const a = cam - wide / 2 - 2; g.moveTo(a, i.vh); for (let x = a; x < a + wide + 4; x += .8) { const q = x - cam * k; g.lineTo(x, y + Math.sin(q / s * 2.1) * 1.1 + Math.sin(q / s * 5.3) * .5); } g.lineTo(a + wide + 5, i.vh); g.fill(); }
      g.fillStyle = C.ink; g.fillRect(cam - wide, 8.6 - .1, wide * 2, 20); g.fillStyle = C.orange; for (let x = Math.floor(cam - wide / 2) - 1; x < cam + wide / 2 + 1; x++) { g.beginPath(); g.moveTo(x, 8.6); g.lineTo(x + .5, 7.9); g.lineTo(x + 1, 8.6); g.fill(); }
      const b = hook ?? best(); for (const h of hooks) { g.strokeStyle = '#ffffff22'; g.lineWidth = .08; g.beginPath(); g.moveTo(h.x, top); g.lineTo(h.x, h.y); g.stroke(); g.fillStyle = h === b ? C.white : C.sky; disc(g, h.x, h.y, h === b ? .34 : .24); }
      g.fillStyle = C.peach; for (const q of gems) { g.save(); g.translate(q.x, q.y + Math.sin(performance.now() / 300 + q.x) * .12); g.rotate(Math.PI / 4); g.fillRect(-.2, -.2, .4, .4); g.restore(); }
      g.lineCap = 'round'; for (let k = 1; k < trail.length; k++) { g.strokeStyle = C.orange; g.globalAlpha = k / trail.length * .7; g.lineWidth = k / trail.length * .7; g.beginPath(); g.moveTo(...trail[k - 1]); g.lineTo(...trail[k]); g.stroke(); } g.globalAlpha = 1;
      if (hook) { g.strokeStyle = C.white; g.lineWidth = .1; g.beginPath(); g.moveTo(hook.x, hook.y); g.lineTo(p.x, p.y); g.stroke(); }
      const s = Math.min(Math.hypot(p.vx, p.vy) * .012, .25); g.save(); g.translate(p.x, p.y); g.rotate(Math.atan2(p.vy, p.vx)); g.scale(1 + s, 1 - s); g.fillStyle = C.orange; disc(g, 0, 0, .56); g.fillStyle = C.white; disc(g, .2, -.16, .16); disc(g, .2, .16, .16); g.fillStyle = C.ink; disc(g, .25, -.16, .08); disc(g, .25, .16, .08); g.restore(); g.restore();
    },
    score: () => Math.floor(Math.max(0, far)) + got * 5, over: () => lost,
  };
}

// ---- Overhang: drop each slab on the last one. What hangs over falls off.
function overhang() {
  const HUE = [C.bone, C.peach, C.orange, '#c2435a', C.plum, '#33307a', C.petrol, C.sky], col = n => { const a = n / 5 % HUE.length, i = Math.floor(a); return blend(HUE[i], HUE[(i + 1) % HUE.length], a - i); };
  const hex = h => [1, 3, 5].map(i => parseInt(h.slice(i, i + 2), 16)), blend = (a, b, t) => hex(a).map((v, i) => mix(v, hex(b)[i], t)); const T = .5;
  let pile = [{ x: 0, z: 0, w: 4, d: 4, n: 0 }], falls = [], now, dir = 0, t = 0, cam = 0, lost = 0, run = 0, glow = 0, bad = rnd(.5);
  const next = () => { const b = pile.at(-1); dir = pile.length % 2; now = { x: b.x, z: b.z, w: b.w, d: b.d, n: pile.length }; t = -1.6; bad = Math.random() < .5 ? 0 : rnd(.34, -.34); }; next();
  const speed = () => 3.6 + Math.min(pile.length * .06, 4), place = () => { const a = Math.sin(t) * 5.4, k = dir ? 'z' : 'x'; now[k] = pile.at(-1)[k] + a; return a; };
  function drop() {
    const b = pile.at(-1), k = dir ? 'z' : 'x', s = dir ? 'd' : 'w', off = now[k] - b[k], left = b[s] - Math.abs(off); if (left <= 0) { falls.push({ ...now, vy: 0, y: pile.length * T, r: 0 }); lost = .001; now = null; beep(80, .3, .6); return; }
    if (Math.abs(off) < .16) { now[k] = b[k]; run++; glow = 1; if (run > 2) now[s] = Math.min(4, now[s] + .25); beep(330 * 2 ** (Math.min(run, 12) / 12 * 2), .2, .25); }
    else { run = 0; const cut = { ...now, vy: 0, y: pile.length * T, r: 0 }; cut[s] = Math.abs(off); cut[k] = b[k] + Math.sign(off) * (b[s] / 2 + Math.abs(off) / 2); falls.push(cut); now[s] = left; now[k] = b[k] + off / 2; beep(200, .15, .09); }
    pile.push({ ...now }); next();
  }
  const iso = (x, y, z) => [(x - z) * .866, (x + z) * .5 - y];
  function slab(g, b, y, light = 0) {
    const [x0, x1, z0, z1] = [b.x - b.w / 2, b.x + b.w / 2, b.z - b.d / 2, b.z + b.d / 2], c = col(b.n), tone = k => `rgb(${c.map(v => clamp(v * k + light * 90, 0, 255) | 0)})`, face = (k, ...p) => { g.fillStyle = tone(k); g.strokeStyle = g.fillStyle; g.lineWidth = .015; g.beginPath(); p.forEach((q, i) => g[i ? 'lineTo' : 'moveTo'](...iso(...q))); g.closePath(); g.fill(); g.stroke(); };
    face(.62, [x0, y, z1], [x1, y, z1], [x1, y + T, z1], [x0, y + T, z1]); face(.80, [x1, y, z0], [x1, y, z1], [x1, y + T, z1], [x1, y + T, z0]); face(1.04, [x0, y + T, z0], [x1, y + T, z0], [x1, y + T, z1], [x0, y + T, z1]);
  }
  return {
    view: [11, 13], back: C.plum,
    step(dt, i) {
      glow *= Math.exp(-dt * 5); cam = mix(cam, pile.length * T, 1 - Math.exp(-dt * 5)); for (const f of falls) { f.vy += 22 * dt; f.y -= f.vy * dt; } falls = falls.filter(f => f.y > cam - 16);
      if (lost) { lost += dt; return; } const was = now ? place() : 0; t += dt * speed() / 3.2; const a = place();
      if (i.demo ? t > -1 && Math.sign(was - bad) !== Math.sign(a - bad) : i.tap) { if (i.demo) { const k = dir ? 'z' : 'x'; now[k] = pile.at(-1)[k] + bad; if (pile.length > 34) now[k] += 9; } drop(); }
    },
    draw(g) {
      g.save(); g.translate(0, cam + 1.6); g.fillStyle = '#00000020'; const n = pile.length;
      for (const f of falls) if (f.x < pile[0].x - 1 || f.z < pile[0].z - 1) slab(g, f, f.y);
      const base = { ...pile[0] }; for (let y = -26; y < 0; y++) if (y * T > cam - 14) slab(g, { ...base, n: 0 }, y * T); pile.forEach((b, k) => { if (k * T > cam - 13) slab(g, b, k * T, k > n - 2 ? glow : 0); });
      for (const f of falls) if (!(f.x < pile[0].x - 1 || f.z < pile[0].z - 1)) slab(g, f, f.y); if (now) slab(g, now, n * T); g.restore();
    },
    score: () => pile.length - 1, over: () => lost,
  };
}

// ---- Drift: one car, one track, one hand
function drift() {
  const N = 14, pts = [], seed = rnd(99), WIDE = 3.4; for (let i = 0; i < N; i++) { const a = i / N * TAU, r = 25 + Math.sin(a * 2 + seed) * 6 + Math.sin(a * 3 + seed * 2) * 6 + Math.sin(a * 5 + seed * 3) * 2.5; pts.push([Math.cos(a) * r * 1.25, Math.sin(a) * r]); }
  const road = []; for (let i = 0; i < N; i++) for (let k = 0; k < 16; k++) { const t = k / 16, q = [-1, 0, 1, 2].map(j => pts[(i + j + N) % N]); road.push([0, 1].map(c => .5 * (2 * q[1][c] + (q[2][c] - q[0][c]) * t + (2 * q[0][c] - 5 * q[1][c] + 4 * q[2][c] - q[3][c]) * t * t + (3 * q[1][c] - q[0][c] - 3 * q[2][c] + q[3][c]) * t * t * t))); }
  const M = road.length, car = { x: road[0][0], y: road[0][1], a: Math.atan2(road[2][1] - road[0][1], road[2][0] - road[0][0]), vx: 0, vy: 0, w: 0 }; let on = 0, laps = 0, time = 0, best = 0, marks = [], smoke = [], cam = [car.x, car.y], half = false, slide = 0, said = 0, ghost = [], rec = [], points = 0;
  const trees = Array.from({ length: 90 }, () => { for (;;) { const p = [rnd(52, -52), rnd(44, -44)]; if (road.every(q => Math.hypot(q[0] - p[0], q[1] - p[1]) > WIDE + 1.6)) return [...p, rnd(1.5, .7), pick(['#1b6072', '#2a7587', C.sky])]; } });
  const path = new Path2D(); road.forEach((p, i) => path[i ? 'lineTo' : 'moveTo'](...p)); path.closePath();
  return {
    view: [30, 20], back: C.sky,
    step(dt, i) {
      time += dt; said -= dt; let near = 1e9, k = on; for (let j = -6; j < 14; j++) { const q = (on + j + M) % M, d = Math.hypot(road[q][0] - car.x, road[q][1] - car.y); if (d < near) { near = d; k = q; } } if (near > 14) for (let q = 0; q < M; q++) { const d = Math.hypot(road[q][0] - car.x, road[q][1] - car.y); if (d < near) { near = d; k = q; } }
      if (k > M * .4 && k < M * .6) half = true; if (half && on > M * .9 && k < M * .1) { half = false; laps++; if (!best || time < best) { best = time; ghost = rec; } rec = []; said = 2.4; this.lap = time; time = 0; beep(660, .2, .2); } on = k; rec.push([car.x, car.y, car.a]);
      let steer = i.right - i.left; if (!steer && i.down) steer = clamp(i.x / 5, -1, 1);
      if (i.demo) { const q = road[(k + 11) % M]; steer = clamp(turn(car.a, Math.atan2(q[1] - car.y, q[0] - car.x)) * 2.6, -1, 1); }
      const c = Math.cos(car.a), s = Math.sin(car.a), f = car.vx * c + car.vy * s, l = -car.vx * s + car.vy * c, grass = near > WIDE + .3, gas = i.back ? -16 : 15; slide = Math.abs(l);
      const nf = f + (gas - f * (grass ? 2.4 : .72) - Math.abs(steer) * f * .16) * dt, nl = l * Math.exp(-dt * (grass ? 4 : 2.5)); car.vx = nf * c - nl * s; car.vy = nf * s + nl * c;
      car.w += (steer * clamp(f / 7, -1, 1) * 2.75 - car.w) * (1 - Math.exp(-dt * 9)); car.a += car.w * dt; car.x += car.vx * dt; car.y += car.vy * dt;
      if (slide > 3.2 && !grass) { points += slide * dt * 3; for (const e of [-.5, .5]) marks.push([car.x - c * .8 - s * e, car.y - s * .8 + c * e, car.a, Math.min(slide / 9, .8)]); if (Math.random() < .5) smoke.push({ x: car.x - c, y: car.y - s, t: 1, r: rnd(.5, .2) }); if (Math.random() < dt * 9) beep(rnd(260, 220), .03, .06); } if (marks.length > 900) marks.splice(0, 40);
      for (const q of smoke) { q.t -= dt * 1.6; q.r += dt * 1.4; } smoke = smoke.filter(q => q.t > 0); cam[0] = mix(cam[0], car.x + car.vx * .32, 1 - Math.exp(-dt * 4)); cam[1] = mix(cam[1], car.y + car.vy * .32, 1 - Math.exp(-dt * 4));
    },
    draw(g, i) {
      g.save(); g.translate(-cam[0], -cam[1]); g.lineJoin = 'round'; g.strokeStyle = '#6fc0cf'; g.lineWidth = WIDE * 2 + 2.6; g.stroke(path); g.strokeStyle = C.bone; g.lineWidth = WIDE * 2 + .7; g.stroke(path); g.strokeStyle = C.orange; g.setLineDash([1.6, 1.6]); g.stroke(path); g.setLineDash([]); g.strokeStyle = '#2b2b30'; g.lineWidth = WIDE * 2; g.stroke(path); g.strokeStyle = '#ffffff30'; g.lineWidth = .16; g.setLineDash([1.4, 1.8]); g.stroke(path); g.setLineDash([]);
      { const p = road[0], q = road[1], a = Math.atan2(q[1] - p[1], q[0] - p[0]); g.save(); g.translate(...p); g.rotate(a); for (let y = 0; y < 8; y++) for (let x = 0; x < 2; x++) { g.fillStyle = (x + y) % 2 ? C.white : C.ink; g.fillRect(x * .8, -WIDE + y * WIDE / 4, .8, WIDE / 4); } g.restore(); }
      for (const m of marks) { g.fillStyle = `rgba(0,0,0,${m[3] * .6})`; g.save(); g.translate(m[0], m[1]); g.rotate(m[2]); g.fillRect(-.22, -.12, .44, .24); g.restore(); }
      const body = (x, y, a, c, w, k) => { g.save(); g.translate(x, y); g.rotate(a); if (k) { g.fillStyle = '#00000030'; g.beginPath(); g.roundRect(-1.1, -.42, 2.3, 1.2, .3); g.fill(); } g.fillStyle = c; g.beginPath(); g.roundRect(-1.15, -.6, 2.3, 1.2, .36); g.fill(); if (k) { g.fillStyle = C.ink; for (const s of [-1, 1]) for (const e of [-.7, .62]) { g.save(); g.translate(e, s * .58); if (e > 0) g.rotate(w * .2); g.fillRect(-.24, -.12, .48, .24); g.restore(); } g.fillStyle = '#1c2a33'; g.beginPath(); g.roundRect(-.5, -.45, .95, .9, .2); g.fill(); g.fillStyle = C.white; g.fillRect(1.0, -.48, .12, .24); g.fillRect(1.0, .24, .12, .24); } g.restore(); };
      const h = ghost[Math.min(rec.length, ghost.length - 1)]; if (h && ghost.length) body(h[0], h[1], h[2], '#ffffff44', 0, 0); body(car.x, car.y, car.a, C.orange, car.w, 1);
      for (const q of smoke) { g.fillStyle = `rgba(255,255,255,${q.t * .35})`; disc(g, q.x, q.y, q.r); }
      for (const [x, y, r, c] of trees) if (Math.abs(x - cam[0]) < i.vw && Math.abs(y - cam[1]) < i.vh) { g.fillStyle = '#0f4a5a30'; disc(g, x + r * .3, y + r * .35, r); g.fillStyle = c; disc(g, x, y, r); } g.restore();
      g.fillStyle = C.ink; if (said > 0) put(g, this.lap.toFixed(2) + ' s', 0, -i.vh * .28, 1.6);
    },
    score: () => best ? best.toFixed(2) + ' s' : time.toFixed(1), over: () => 0, less: true,
  };
}

// ---- Long: eat, grow, and let the others run into you
function long() {
  const R = 46, food = [], all = [], COL = [C.orange, C.sky, C.lilac, C.peach, C.bone, '#e0566f', '#57a773']; let cam = [0, 0], lost = 0, zoom = 1;
  const spot = () => { const a = rnd(TAU), r = Math.sqrt(Math.random()) * (R - 3); return [Math.cos(a) * r, Math.sin(a) * r]; };
  const snack = (x, y, v = 1) => food.push({ x, y, v, c: pick(COL), p: rnd(TAU) });
  const hatch = (c, len = 14) => { let p = spot(); for (let i = 0; i < 9 && all.some(s => s.body.some(b => Math.hypot(b[0] - p[0], b[1] - p[1]) < 7)); i++) p = spot(); const a = rnd(TAU), s = { a, c, len, body: Array.from({ length: len }, (_, i) => [p[0] - Math.cos(a) * i * .5, p[1] - Math.sin(a) * i * .5]), dead: false, go: 7, think: 0, want: a, fast: false }; return s; };
  for (let i = 0; i < 170; i++) snack(...spot()); all.push(hatch(C.orange, 18)); for (let i = 1; i < 7; i++) all.push(hatch(COL[i], Math.floor(rnd(50, 12))));
  const wide = s => .42 + Math.min(s.len, 220) * .0032;
  function mind(s, dt) { // looks along a few ways ahead, and takes the one with most food and least danger
    s.think -= dt; if (s.think > 0) return; s.think = .09; const h = s.body[0]; let best = -1e9;
    for (let k = -4; k <= 4; k++) { const a = s.a + k * .34, c = Math.cos(a), n = Math.sin(a); let v = -Math.abs(k) * .12; if (Math.hypot(h[0] + c * 6, h[1] + n * 6) > R - 1.5) v -= 40; for (const o of all) { if (o === s) continue; for (let j = 0; j < o.body.length; j += 2) { const dx = o.body[j][0] - h[0], dy = o.body[j][1] - h[1], t = dx * c + dy * n; if (t > 0 && t < 7 && Math.abs(-dx * n + dy * c) < 1.4) { v -= (8 - t) * 3; break; } } } for (const f of food) { const dx = f.x - h[0], dy = f.y - h[1], d = Math.hypot(dx, dy); if (d < 12 && (dx * c + dy * n) / d > .9) v += f.v / (1 + d * .5); } if (v > best) { best = v; s.want = a; } }
  }
  return {
    view: [34, 24], back: C.ink,
    step(dt, i) {
      const me = all[0]; if (lost) lost += dt;
      for (const s of all) {
        if (s.dead) continue; if (s === me && !i.demo) { if (i.left || i.right) s.want = s.a + (i.right - i.left) * .9; else if (i.moved || i.down) s.want = Math.atan2(i.y, i.x); s.fast = (i.down || i.keydown) && s.len > 14; } else mind(s, dt);
        s.a += clamp(turn(s.a, s.want), -dt * 4.6, dt * 4.6); const v = s.fast ? 14 : 7.6; if (s.fast) { s.len -= dt * 4; if (Math.random() < dt * 4) snack(...s.body.at(-1), 1); }
        const h = s.body[0]; h[0] += Math.cos(s.a) * v * dt; h[1] += Math.sin(s.a) * v * dt; for (let k = 1; k < s.body.length; k++) { const a = s.body[k - 1], b = s.body[k], dx = b[0] - a[0], dy = b[1] - a[1], d = Math.hypot(dx, dy) || .01; if (d > .5) { b[0] = a[0] + dx / d * .5; b[1] = a[1] + dy / d * .5; } } while (s.body.length < s.len) s.body.push([...s.body.at(-1)]); while (s.body.length > s.len + 1) s.body.pop();
        for (let k = food.length - 1; k >= 0; k--) { const f = food[k], d = Math.hypot(f.x - h[0], f.y - h[1]), w = wide(s); if (d < w + 1.3) { f.x += (h[0] - f.x) * dt * 14; f.y += (h[1] - f.y) * dt * 14; } if (d < w + .2) { s.len += f.v * .7; food.splice(k, 1); if (s === me) beep(500 + Math.min(s.len, 200) * 3, .06, .05); } }
        if (Math.hypot(...h) > R - wide(s)) s.dead = true; for (const o of all) if (o !== s && !o.dead) { const w = (wide(s) + wide(o)) * .86; for (const b of o.body) if (Math.hypot(b[0] - h[0], b[1] - h[1]) < w) { s.dead = true; break; } if (s.dead) break; }
        if (s.dead) { for (let k = 0; k < s.body.length; k += 2) snack(s.body[k][0] + rnd(.5, -.5), s.body[k][1] + rnd(.5, -.5), 2); if (s === me) { lost = .001; beep(70, .3, .6); } }
      }
      for (let k = 1; k < all.length; k++) if (all[k].dead) all[k] = hatch(all[k].c); while (food.length < 170) snack(...spot()); if (!lost) { cam[0] = mix(cam[0], me.body[0][0], 1 - Math.exp(-dt * 7)); cam[1] = mix(cam[1], me.body[0][1], 1 - Math.exp(-dt * 7)); zoom = mix(zoom, 1 / (1 + Math.min(me.len, 300) * .0022), dt); }
    },
    draw(g, i) {
      g.save(); g.scale(zoom, zoom); g.translate(-cam[0], -cam[1]); g.fillStyle = '#1d1d1f'; disc(g, 0, 0, R); g.fillStyle = '#2a2a2d'; const vw = i.vw / zoom / 2 + 2, vh = i.vh / zoom / 2 + 2; for (let y = Math.floor((cam[1] - vh) / 2) * 2; y < cam[1] + vh; y += 2) for (let x = Math.floor((cam[0] - vw) / 2) * 2; x < cam[0] + vw; x += 2) if (x * x + y * y < R * R) g.fillRect(x - .05, y - .05, .1, .1); g.strokeStyle = C.orange; g.lineWidth = .3; g.beginPath(); g.arc(0, 0, R, 0, TAU); g.stroke();
      const t = performance.now() / 400; for (const f of food) if (Math.abs(f.x - cam[0]) < vw && Math.abs(f.y - cam[1]) < vh) { g.fillStyle = f.c; disc(g, f.x, f.y, .14 + f.v * .07 + Math.sin(t + f.p) * .03); }
      g.lineCap = g.lineJoin = 'round'; for (const s of [...all].reverse()) { if (s.dead) continue; const w = wide(s), line = () => { g.beginPath(); s.body.forEach((b, k) => g[k ? 'lineTo' : 'moveTo'](b[0], b[1])); g.stroke(); }; g.strokeStyle = C.ink; g.lineWidth = w * 2 + .28; line(); g.strokeStyle = s.c; g.lineWidth = w * 2; line(); g.strokeStyle = '#00000022'; g.lineWidth = w * 2; g.setLineDash([.001, 2.2]); g.lineWidth = w * 1.1; line(); g.setLineDash([]);
        const h = s.body[0], c = Math.cos(s.a), n = Math.sin(s.a); for (const e of [-1, 1]) { const x = h[0] + c * w * .3 - n * e * w * .48, y = h[1] + n * w * .3 + c * e * w * .48; g.fillStyle = C.white; disc(g, x, y, w * .36); g.fillStyle = C.ink; disc(g, x + Math.cos(s.want) * w * .12, y + Math.sin(s.want) * w * .12, w * .19); } } g.restore();
    },
    score: () => Math.floor(all[0].len), over: () => lost,
  };
}

// ---- Swarm: you move, it shoots, and there are always more of them
function swarm() {
  const me = { x: 0, y: 0, vx: 0, vy: 0, hp: 5, safe: 0, a: 0 }; let foes = [], shots = [], gems = [], bits = [], t = 0, fire = 0, xp = 0, level = 1, kills = 0, lost = 0, shake = 0, note = '', noted = 0, next = 0; const gun = { n: 1, rate: .34, hit: 1, orbit: 0, pierce: 0, pull: 3 };
  const GAIN = [['One more barrel', () => gun.n++], ['Faster', () => { gun.rate *= .78; }], ['Moons', () => gun.orbit += 2], ['Through and through', () => gun.pierce++], ['Harder', () => gun.hit++], ['A longer reach', () => gun.pull += 2]], CELL = 2, grid = new Map();
  const burst = (x, y, c, n) => { for (let i = 0; i < n && bits.length < 260; i++) { const a = rnd(TAU), v = rnd(9, 2); bits.push({ x, y, vx: Math.cos(a) * v, vy: Math.sin(a) * v, t: rnd(.5, .2), c }); } };
  const hurt = (f, n) => { f.hp -= n; f.flash = .08; if (f.hp <= 0 && !f.dead) { f.dead = true; kills++; burst(f.x, f.y, f.c, f.r > .7 ? 14 : 5); gems.push({ x: f.x, y: f.y, v: f.r > .7 ? 5 : 1 }); beep(rnd(190, 130), .05, .05); } };
  return {
    view: [32, 22], back: C.bone,
    step(dt, i) {
      shake *= Math.exp(-dt * 9); for (const b of bits) { b.x += b.vx * dt; b.y += b.vy * dt; b.vx *= .94; b.vy *= .94; b.t -= dt; } bits = bits.filter(b => b.t > 0); if (lost) { lost += dt; return; } t += dt; noted -= dt; me.safe -= dt;
      let mx = i.right - i.left, my = i.back - i.up_; if (!mx && !my && (i.moved || i.down)) { const d = Math.hypot(i.x, i.y); if (d > .8) { mx = i.x / Math.max(d, 4); my = i.y / Math.max(d, 4); } }
      if (i.demo) { mx = -me.x * .02; my = -me.y * .02; for (const f of foes) { const dx = me.x - f.x, dy = me.y - f.y, d = Math.hypot(dx, dy); if (d < 7) { mx += dx / d / d * 1.6; my += dy / d / d * 1.6; } } for (const g of gems) { const dx = g.x - me.x, dy = g.y - me.y, d = Math.hypot(dx, dy) + 1; mx += dx / d / d * .8; my += dy / d / d * .8; } }
      const l = Math.hypot(mx, my); if (l > 1) { mx /= l; my /= l; } me.vx += (mx * 8.4 - me.vx) * (1 - Math.exp(-dt * 10)); me.vy += (my * 8.4 - me.vy) * (1 - Math.exp(-dt * 10)); me.x += me.vx * dt; me.y += me.vy * dt;
      next -= dt; if (next < 0 && foes.length < 520) { next = Math.max(.05, .7 - t * .009); const n = 1 + Math.floor(t / 14); for (let k = 0; k < n; k++) { const a = rnd(TAU), d = Math.hypot(i.vw, i.vh) / 2 + rnd(4, 1), big = t > 20 && Math.random() < .06, quick = t > 10 && Math.random() < .22; foes.push({ x: me.x + Math.cos(a) * d, y: me.y + Math.sin(a) * d, r: big ? 1.05 : quick ? .34 : .48, hp: (big ? 12 : 1) + Math.floor(t / 40), v: big ? 2 : quick ? 5.2 : 3 + rnd(.6), c: big ? C.plum : quick ? C.petrol : C.ink, flash: 0, p: rnd(TAU) }); } }
      grid.clear(); for (const f of foes) { const k = Math.floor(f.x / CELL) * 4096 + Math.floor(f.y / CELL); let c = grid.get(k); if (!c) grid.set(k, c = []); c.push(f); }
      const about = (x, y, r, fn) => { for (let a = Math.floor((x - r) / CELL); a <= Math.floor((x + r) / CELL); a++) for (let b = Math.floor((y - r) / CELL); b <= Math.floor((y + r) / CELL); b++) for (const f of grid.get(a * 4096 + b) ?? []) fn(f); };
      for (const f of foes) { const dx = me.x - f.x, dy = me.y - f.y, d = Math.hypot(dx, dy) || .1; f.x += dx / d * f.v * dt; f.y += dy / d * f.v * dt; f.flash -= dt; about(f.x, f.y, f.r + .4, o => { if (o === f) return; const ex = f.x - o.x, ey = f.y - o.y, e = Math.hypot(ex, ey) || .01, r = f.r + o.r; if (e < r) { f.x += ex / e * (r - e) * .3; f.y += ey / e * (r - e) * .3; } }); if (d < f.r + .5 && me.safe < 0) { me.hp--; me.safe = 1.1; shake = 1; beep(90, .25, .25); burst(me.x, me.y, C.orange, 16); for (const o of foes) { const ex = o.x - me.x, ey = o.y - me.y, e = Math.hypot(ex, ey) || .1; if (e < 4.5) { o.x += ex / e * 2.4; o.y += ey / e * 2.4; } } if (me.hp <= 0) { lost = .001; burst(me.x, me.y, C.orange, 60); beep(60, .35, .8); } } if (d > 60) f.dead = true; }
      fire -= dt; if (fire < 0) { let b = null, q = 13; for (const f of foes) { const d = Math.hypot(f.x - me.x, f.y - me.y); if (d < q) { q = d; b = f; } } if (b) { fire = gun.rate; me.a = Math.atan2(b.y - me.y, b.x - me.x); for (let k = 0; k < gun.n; k++) { const a = me.a + (k - (gun.n - 1) / 2) * .17; shots.push({ x: me.x + Math.cos(a) * .7, y: me.y + Math.sin(a) * .7, vx: Math.cos(a) * 24, vy: Math.sin(a) * 24, t: .7, left: gun.pierce, hit: new Set() }); } beep(720, .025, .03); } }
      for (const s of shots) { s.x += s.vx * dt; s.y += s.vy * dt; s.t -= dt; about(s.x, s.y, 1.2, f => { if (s.t > 0 && !f.dead && !s.hit.has(f) && Math.hypot(f.x - s.x, f.y - s.y) < f.r + .28) { s.hit.add(f); hurt(f, gun.hit); f.x += s.vx * .012; f.y += s.vy * .012; if (s.left-- <= 0) s.t = 0; } }); } shots = shots.filter(s => s.t > 0);
      for (let k = 0; k < gun.orbit; k++) { const a = t * 3.2 + k / gun.orbit * TAU, x = me.x + Math.cos(a) * 2.7, y = me.y + Math.sin(a) * 2.7; about(x, y, 1.3, f => { if (!f.dead && f.flash < 0 && Math.hypot(f.x - x, f.y - y) < f.r + .4) hurt(f, gun.hit); }); }
      foes = foes.filter(f => !f.dead); gems = gems.filter(g => { const dx = me.x - g.x, dy = me.y - g.y, d = Math.hypot(dx, dy); if (d < gun.pull) { g.x += dx / d * 15 * dt; g.y += dy / d * 15 * dt; } if (d > .7) return d < 60; xp += g.v; return false; });
      if (xp >= 4 + level * 5) { xp = 0; level++; const [w, f] = level === 2 ? GAIN[0] : pick(GAIN); f(); note = w; noted = 1.8; beep(520, .2, .12); beep(780, .2, .24); for (const f of foes) { const d = Math.hypot(f.x - me.x, f.y - me.y); if (d < 5) hurt(f, 2); } }
      if (i.demo && t > 75) lost = 3;
    },
    draw(g, i) {
      g.save(); g.translate(-me.x + rnd(shake, -shake) * .4, -me.y + rnd(shake, -shake) * .4); g.fillStyle = '#d9d3c6'; for (let y = Math.floor((me.y - i.vh / 2) / 3) * 3; y < me.y + i.vh / 2 + 3; y += 3) for (let x = Math.floor((me.x - i.vw / 2) / 3) * 3; x < me.x + i.vw / 2 + 3; x += 3) { g.fillRect(x - .18, y - .03, .36, .06); g.fillRect(x - .03, y - .18, .06, .36); }
      g.fillStyle = C.petrol; for (const q of gems) { g.beginPath(); const s = q.v > 1 ? .3 : .17; g.moveTo(q.x, q.y - s); g.lineTo(q.x + s, q.y); g.lineTo(q.x, q.y + s); g.lineTo(q.x - s, q.y); g.fill(); }
      for (const f of foes) { g.fillStyle = f.flash > 0 ? C.white : f.c; const s = f.r * (1 + Math.sin(t * 9 + f.p) * .06); disc(g, f.x, f.y, s); const a = Math.atan2(me.y - f.y, me.x - f.x); g.fillStyle = f.flash > 0 ? C.ink : C.white; for (const e of [-.5, .5]) disc(g, f.x + Math.cos(a + e) * f.r * .55, f.y + Math.sin(a + e) * f.r * .55, f.r * .17); }
      g.strokeStyle = C.orange; g.lineCap = 'round'; g.lineWidth = .26; g.beginPath(); for (const s of shots) { g.moveTo(s.x, s.y); g.lineTo(s.x - s.vx * .02, s.y - s.vy * .02); } g.stroke(); g.fillStyle = C.orange; for (let k = 0; k < gun.orbit; k++) { const a = t * 3.2 + k / gun.orbit * TAU; disc(g, me.x + Math.cos(a) * 2.7, me.y + Math.sin(a) * 2.7, .34); }
      if (!lost && (me.safe < 0 || Math.sin(t * 40) > 0)) { g.save(); g.translate(me.x, me.y); g.rotate(me.a); g.fillStyle = C.orange; disc(g, 0, 0, .58); g.fillRect(.2, -.17, .68, .34); g.fillStyle = C.bone; disc(g, 0, 0, .2); g.restore(); } for (const b of bits) { g.fillStyle = b.c; disc(g, b.x, b.y, b.t * .42); } g.restore();
      const y = i.vh / 2 - 1; g.fillStyle = '#15151518'; g.fillRect(-5, y, 10, .22); g.fillStyle = C.petrol; g.fillRect(-5, y, 10 * xp / (4 + level * 5), .22); for (let k = 0; k < 5; k++) { g.fillStyle = k < me.hp ? C.orange : '#15151518'; disc(g, -1.4 + k * .7, y - .7, .22); } if (noted > 0) { g.fillStyle = C.ink; g.globalAlpha = clamp(noted * 2, 0, 1); put(g, note, 0, -i.vh * .24 - (1.8 - noted) * .4, 1.3); g.globalAlpha = 1; }
    },
    score: () => kills, over: () => lost,
  };
}

// ---- Sixteen: a drum machine
function sixteen() {
  const ROWS = [['Kick', C.orange], ['Snare', C.peach], ['Hat', C.bone], ['Clap', '#e0566f'], ['Bass', C.lilac], ['Bass+', C.lilac], ['Bell', C.sky], ['Bell+', C.sky]], N = 16, on = ROWS.map(() => Array(N).fill(0)); [[0, [0, 4, 8, 12]], [1, [4, 12]], [2, [2, 6, 10, 14, 15]], [4, [0, 3, 8, 11]], [5, [6, 14]], [6, [2, 9]], [7, [5, 12]]].forEach(([r, s]) => s.forEach(k => { on[r][k] = 1; }));
  let t = 0, at = -1, lit = ROWS.map(() => Array(N).fill(0)), paint = null, stop = false, turn_ = 0; const W = 1.5, X = -N / 2 * W, Y = -ROWS.length / 2 * W, HZ = { 4: 55, 5: 82.4, 6: 659, 7: 988 };
  const play = r => { if (r === 0) window.drum?.('kick'); else if (r === 1) window.drum?.('snare'); else if (r === 2) window.drum?.('hat'); else if (r === 3) window.drum?.('clap'); else beep(HZ[r], r < 6 ? .28 : .1, r < 6 ? .2 : .4); };
  return {
    view: [28, 17], back: C.ink,
    step(dt, i) {
      if (i.demo && Math.random() < dt * .8) { const r = Math.floor(rnd(8)), k = Math.floor(rnd(N)); if (r) on[r][k] ^= 1; }
      if (i.hit) { const c = Math.floor((i.x - X) / W), r = Math.floor((i.y - Y) / W); if (c >= 0 && c < N && r >= 0 && r < 8) { paint = on[r][c] ? 0 : 1; } } if (!i.down) paint = null; if (paint !== null) { const c = Math.floor((i.x - X) / W), r = Math.floor((i.y - Y) / W); if (c >= 0 && c < N && r >= 0 && r < 8 && on[r][c] !== paint) { on[r][c] = paint; if (paint) { lit[r][c] = 1; if (stop) play(r); } } }
      if (i.space) stop = !stop; if (stop) return; t += dt * (window.TEMPO ?? 122) / 122; const k = Math.floor(t * 122 / 60 * 4 - (Math.floor(t * 122 / 60 * 4) % 2 ? .16 : 0)) % N; if (k !== at) { at = k; ROWS.forEach((_, r) => { if (on[r][k]) { lit[r][k] = 1; play(r); } }); }
      for (const r of lit) for (let k = 0; k < N; k++) r[k] *= Math.exp(-dt * 7);
    },
    draw(g) {
      for (let r = 0; r < 8; r++) for (let k = 0; k < N; k++) { const l = lit[r][k], s = W * (.40 + l * .09), x = X + (k + .5) * W, y = Y + (r + .5) * W; g.fillStyle = on[r][k] ? ROWS[r][1] : k === at ? '#4a4a4e' : k % 8 < 4 ? '#29292c' : '#222225'; g.beginPath(); g.roundRect(x - s, y - s, s * 2, s * 2, on[r][k] ? .28 + l * .3 : .22); g.fill(); if (l > .05) { g.globalAlpha = l * .7; g.fillStyle = C.white; g.fill(); g.globalAlpha = 1; } }
      g.fillStyle = '#8a8a88'; ROWS.forEach(([n], r) => put(g, n, X - .4, Y + (r + .5) * W + .2, .52, 'right'));
    },
    score: () => '', over: () => 0,
  };
}

window.GAMES = [
  { id: 'plop', warm: 900, name: 'Plop', make: plop, kind: 'Game', line: 'Drop matching balls together to make a bigger one. Mind the rim.', keys: 'Aim with the mouse and click to drop', touch: 'Drag to aim and release to drop' },
  { id: 'swarm', warm: 2100, name: 'Swarm', make: swarm, kind: 'Game', line: 'Dodge the swarm and collect gems. Your gun fires on its own.', keys: 'Move with the mouse or WASD', touch: 'Touch and hold to steer' },
  { id: 'swing', warm: 300, name: 'Swing', make: swing, kind: 'Game', line: 'Catch the next hook before you fall.', keys: 'Hold to swing. Release to fly.', touch: 'Hold to swing. Release to fly.' },
  { id: 'overhang', warm: 560, name: 'Overhang', make: overhang, kind: 'Game', line: 'Stack the slabs. Each overhang breaks off, leaving a smaller target.', keys: 'Click or press Space to drop', touch: 'Tap to drop' },
  { id: 'sand', warm: 800, name: 'Sandbox', make: sand, kind: 'Toy', line: 'Build a dam, plant a seed or set the oil on fire.', keys: 'Choose a material and drag to draw', touch: 'Choose a material and drag to draw' },
  { id: 'drift', warm: 700, name: 'Drift', make: drift, kind: 'Game', line: 'Finish a lap, then race your ghost.', keys: 'Steer with the arrow keys', touch: 'Hold left or right' },
  { id: 'long', warm: 900, name: 'Long', make: long, kind: 'Game', line: 'Grow long enough to cut off another snake. Watch your head.', keys: 'Steer with the mouse. Hold to sprint.', touch: 'Touch and hold to steer' },
  { id: 'sixteen', warm: 60, name: 'Sixteen', make: sixteen, kind: 'Tool', line: 'Edit the beat while it loops.', keys: 'Draw on the grid, space to stop', touch: 'Draw on the grid' },
];
}

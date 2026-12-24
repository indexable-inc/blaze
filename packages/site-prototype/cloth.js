// A sheet pinned to the page. Threads hold their length in many small steps (XPBD), the sheet never passes through itself,
// and where a thread is pulled too far the weave opens along its threads. The page is z = 0, and the sheet may hang over it.
{
const c = document.querySelector('#cloth canvas'), box = c.parentNode, G = Stage.GL(c, true);
if (G) {
const { gl } = G, small = Math.min(innerWidth, screen.width) < 700, NX = small ? 44 : 54, NY = small ? 39 : 48, N = NX * NY, M = N * 2, W = 1.81, S = W / (NX - 1), LONG = S * (NY - 1), TOP = .80, LEAN = [.52, -.50], Z = .90;
const H = 1 / 720, GRAV = 6.5, FAST = .30 * S, THICK = .86 * S, GRIP = .085 * S, LIMIT = 1.40, SKIN = .8 * S, FLOOR = -3.1, RUB = .10;
const p = new Float32Array(M * 3), q = new Float32Array(M * 3), nor = new Float32Array(M * 3), push = new Float32Array(M * 3), uv = new Float32Array(M * 2), w = new Float32Array(M), pit = new Float32Array(M), raw = new Float32Array(M), rim = new Uint8Array(M), from = new Int32Array(M);
const TN = (NX - 1) * (NY - 1) * 2, T = new Uint16Array(TN * 3), EM = TN * 3, Ea = new Uint16Array(EM), Eb = new Uint16Array(EM), El = new Float32Array(EM), Ek = new Float32Array(EM), Ba = new Uint16Array(EM), Bb = new Uint16Array(EM), Bl = new Float32Array(EM); let nv = 0, ne = 0, nb = 0, torn = false, rush = 0, rip = 0, now = 0, gone = 0, busy = 0;
const Ta = new Int8Array(M), Tb = new Int8Array(M), La = new Float32Array(M), Lb = new Float32Array(M), tired = new Uint8Array(EM); let far = false, gx = 0, gy = 0;
let pins = [], hold = [], grip = null, carry = null;
const rest = (a, b) => Math.hypot(uv[a * 2] - uv[b * 2], uv[a * 2 + 1] - uv[b * 2 + 1]), dice = n => { const s = Math.sin(n * 127.1 + 11.7) * 43758.5453; return s - Math.floor(s); };

// ---- What holds it
function pinUp(n) {
  for (const o of hold) w[o.i] = 1; hold = []; pins = []; const wide = n === 1 ? 3 : 2;
  for (let k = 0; k < n; k++) { const f = n === 1 ? .5 : k / (n - 1), at = Math.round(f * (NX - 1)), o = { at, x: (f - .5) * W * (n === 1 ? 1 : .90), y: TOP, z: .07 }; pins.push(o); for (let j = 0; j < 2; j++) for (let i = Math.max(0, at - wide); i <= Math.min(NX - 1, at + wide); i++) { const id = j * NX + i; if (w[id]) { w[id] = 0; hold.push({ i: id, o, x: (i - at) * S * .96, y: -j * S }); } } }
  if (ne) tether();
}
function hang(n) {
  torn = false; grip = carry = null; gone = 0; nv = N; w.fill(1); raw.fill(0); q.fill(0); push.fill(0); hold = []; let t = 0;
  for (let i = 0; i < N; i++) { const x = i % NX, y = Math.floor(i / NX); from[i] = i; uv[i * 2] = x * S; uv[i * 2 + 1] = y * S; rim[i] = (x === 0) | (x === NX - 1) << 1 | (y === 0) << 2 | (y === NY - 1) << 3; p[i * 3] = (x / (NX - 1) - .5) * W * .91; p[i * 3 + 1] = TOP - y * S * .985; p[i * 3 + 2] = .09 + .035 * Math.sin(x * S * 15) + y * S * .02; }
  for (let y = 0; y < NY - 1; y++) for (let x = 0; x < NX - 1; x++) { const i = y * NX + x, r = i + 1, d = i + NX, e = d + 1; T.set((x + y) & 1 ? [i, d, r, r, d, e] : [i, d, e, i, e, r], t); t += 6; }
  q.set(p); pinUp(n); weave();
}

// ---- The weave: which threads there are, found again from the triangles after each tear
const HN = 1 << 16, key = new Int32Array(HN), val = new Int32Array(HN), quads = gl.createBuffer();
function weave() {
  key.fill(-1); ne = nb = 0; const third = [], seen = []; raw.fill(0, 0, nv);
  for (let t = 0; t < TN; t++) for (let k = 0; k < 3; k++) {
    const i = T[t * 3 + k], j = T[t * 3 + (k + 1) % 3], o = T[t * 3 + (k + 2) % 3], a = Math.min(i, j), b = Math.max(i, j), id = a * M + b; let s = (Math.imul(a, 73856093) ^ Math.imul(b, 19349663)) & HN - 1; while (key[s] !== -1 && key[s] !== id) s = s + 1 & HN - 1;
    if (key[s] === -1) { key[s] = id; val[s] = ne; Ea[ne] = a; Eb[ne] = b; El[ne] = rest(a, b); const du = Math.abs(uv[a * 2] - uv[b * 2]), dv = Math.abs(uv[a * 2 + 1] - uv[b * 2 + 1]); Ek[ne] = du < 1e-5 || dv < 1e-5 ? .96 : .34; third[ne] = o; seen[ne] = 1; ne++; }
    else { const e = val[s]; seen[e]++; Ba[nb] = third[e]; Bb[nb] = o; Bl[nb++] = rest(third[e], o); }
  }
  for (let e = 0; e < ne; e++) if (seen[e] === 1 && !(rim[Ea[e]] & rim[Eb[e]])) raw[Ea[e]] = raw[Eb[e]] = 1;
  tired.fill(0); tether();
  gl.bindVertexArray(null); gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, quads); gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, T, gl.DYNAMIC_DRAW);
}

// Each point knows the two pins it hangs from and how much cloth lies between, so the sheet cannot sag like rubber
const way = new Float32Array(M);
function tether() {
  Ta.fill(-1); Tb.fill(-1); pins.forEach((o, k) => { way.fill(1e3, 0, nv); way[o.at] = 0; for (let r = 0, more = true; more && r < 60; r++) { more = false; for (let m = 0; m < ne; m++) { const e = r & 1 ? ne - 1 - m : m, a = Ea[e], b = Eb[e], l = El[e]; if (way[a] + l < way[b] - 1e-6) { way[b] = way[a] + l; more = true; } else if (way[b] + l < way[a] - 1e-6) { way[a] = way[b] + l; more = true; } } }
    for (let i = 0; i < nv; i++) { const d = way[i]; if (d > 900) continue; if (Ta[i] < 0 || d < La[i]) { Tb[i] = Ta[i]; Lb[i] = La[i]; Ta[i] = k; La[i] = d; } else if (Tb[i] < 0 || d < Lb[i]) { Tb[i] = k; Lb[i] = d; } } });
}

// ---- Tearing: the point at the end of the most stretched thread becomes two, and the triangles around it take sides
const first = new Int32Array(M + 1), list = new Int32Array(TN * 3), done = new Uint8Array(M);
function around() { first.fill(0); for (let k = 0; k < TN * 3; k++) first[T[k] + 1]++; for (let i = 0; i < M; i++) first[i + 1] += first[i]; const at = first.slice(); for (let k = 0; k < TN * 3; k++) list[at[T[k]]++] = k; }
function twin(v, corners) { const n = nv++; for (let k = 0; k < 3; k++) { p[n * 3 + k] = p[v * 3 + k]; q[n * 3 + k] = q[v * 3 + k]; push[n * 3 + k] = push[v * 3 + k]; } uv[n * 2] = uv[v * 2]; uv[n * 2 + 1] = uv[v * 2 + 1]; w[n] = 1; rim[n] = rim[v]; from[n] = from[v]; for (const k of corners) T[k] = n; return n; }
function split(v, u) {
  if (done[v] || nv >= M - 8) return false; const dx = p[u * 3] - p[v * 3], dy = p[u * 3 + 1] - p[v * 3 + 1], dz = p[u * 3 + 2] - p[v * 3 + 2], side = [];
  for (let m = first[v]; m < first[v + 1]; m++) { const t = Math.floor(list[m] / 3) * 3; let s = 0; for (let k = 0; k < 3; k++) { const a = T[t + k] * 3; s += (p[a] - p[v * 3]) * dx + (p[a + 1] - p[v * 3 + 1]) * dy + (p[a + 2] - p[v * 3 + 2]) * dz; } if (s > 0) side.push(list[m]); }
  if (!side.length || side.length === first[v + 1] - first[v]) return false; for (let m = first[v]; m < first[v + 1]; m++) { const t = Math.floor(list[m] / 3) * 3; for (let k = 0; k < 3; k++) done[T[t + k]] = 1; } done[twin(v, side)] = 1; return true;
}
// Two pieces that only share a point come apart there
function part(v) {
  const all = []; for (let m = first[v]; m < first[v + 1]; m++) all.push(list[m]); if (all.length < 2) return; const go = [all.pop()]; const ends = k => { const t = Math.floor(k / 3) * 3; return [T[t + (k + 1) % 3], T[t + (k + 2) % 3]]; };
  for (let g = 0; g < go.length; g++) { const e = ends(go[g]); for (let i = all.length - 1; i >= 0; i--) { const f = ends(all[i]); if (f.includes(e[0]) || f.includes(e[1])) go.push(...all.splice(i, 1)); } }
  if (all.length && nv < M - 8) twin(v, w[v] ? all : (p[ends(all[0])[0] * 3 + 1] < p[v * 3 + 1] ? all : go));
}
let most = 0;
function tear() {
  const bad = []; most = 0; for (let e = 0; e < ne; e++) { const a = Ea[e], b = Eb[e], x = p[a * 3] - p[b * 3], y = p[a * 3 + 1] - p[b * 3 + 1], z = p[a * 3 + 2] - p[b * 3 + 2], s = Math.sqrt(x * x + y * y + z * z) / El[e]; if (Ek[e] > .5 && s > most) most = s; if (s < 1.2) continue; const k = s / (LIMIT * (Ek[e] > .5 ? 1 : 1.3) * (.92 + .2 * dice(from[a] * 1.31 + from[b] * .77)) * (raw[a] || raw[b] ? .84 : 1)); if (k <= 1) tired[e] = 0; else if (raw[a] || raw[b] || ++tired[e] > 7) bad.push([k, e]); }
  if (!bad.length || !grip || !far) return; bad.sort((a, b) => b[0] - a[0]); around(); done.fill(0); let n = 0;
  for (const [, e] of bad) { const a = Ea[e], b = Eb[e], [v, u] = raw[a] > raw[b] || raw[a] === raw[b] && w[a] ? [a, b] : [b, a]; if (split(v, u) || split(u, v)) if (++n >= 3) break; }
  if (n) { torn = true; around(); for (let v = 0, end = nv; v < end; v++) if (done[v]) part(v); weave(); rip = Math.min(1.2, rip + .05 * n); }
}

// ---- Cloth against cloth: points that could meet within this picture, from a grid
const GN = 1 << 13, head = new Int32Array(GN + 1), cell = new Int32Array(M), PM = 160000, Pa = new Uint16Array(PM), Pb = new Uint16Array(PM), Pd = new Float32Array(PM); let np = 0;
const hash = (x, y, z) => (Math.imul(x, 92837111) ^ Math.imul(y, 689287499) ^ Math.imul(z, 283923481)) & GN - 1;
let gap = 0, fresh = 0;
function meet() {
  gap = fresh = 0; const r = THICK + SKIN, r2 = r * r, k = 1 / r; head.fill(0); np = 0;
  for (let i = 0; i < nv; i++) head[hash(Math.floor(p[i * 3] * k), Math.floor(p[i * 3 + 1] * k), Math.floor(p[i * 3 + 2] * k))]++; for (let i = 0, s = 0; i <= GN; i++) { s += head[i]; head[i] = s; } for (let i = 0; i < nv; i++) cell[--head[hash(Math.floor(p[i * 3] * k), Math.floor(p[i * 3 + 1] * k), Math.floor(p[i * 3 + 2] * k))]] = i;
  for (let i = 0; i < nv; i++) {
    const x = p[i * 3], y = p[i * 3 + 1], z = p[i * 3 + 2], cx = Math.floor(x * k), cy = Math.floor(y * k), cz = Math.floor(z * k), U = uv[i * 2], V = uv[i * 2 + 1]; if (y < FLOOR + .4) continue;
    for (let a = cx - 1; a <= cx + 1; a++) for (let b = cy - 1; b <= cy + 1; b++) for (let d = cz - 1; d <= cz + 1; d++) { const s = hash(a, b, d); for (let m = head[s], end = head[s + 1]; m < end; m++) {
      const j = cell[m]; if (j <= i) continue; const X = p[j * 3] - x, Y = p[j * 3 + 1] - y, Q = p[j * 3 + 2] - z; if (X * X + Y * Y + Q * Q > r2) continue; if (Math.floor(p[j * 3] * k) !== a || Math.floor(p[j * 3 + 1] * k) !== b || Math.floor(p[j * 3 + 2] * k) !== d) continue;
      const du = uv[j * 2] - U, dv = uv[j * 2 + 1] - V, l = Math.sqrt(du * du + dv * dv); if (l < THICK * 1.3) continue; if (np < PM) { Pa[np] = i; Pb[np] = j; Pd[np++] = THICK; } } }
  }
}

// ---- Wind on each side of the sheet, by how much of it the sheet catches
const old = new Float32Array(M * 3), vel = new Float32Array(M * 3); // how the sheet moves from picture to picture: the threads' own trembling is not in it
function blow(dt) {
  const v = Stage.still.matches ? 0 : Stage.knobs['cloth.wind'], air = 1.5; for (let i = 0; i < nv; i++) {
    const a = i * 3, x = p[a], y = p[a + 1], z = p[a + 2], t = now, g = .55 + .45 * Math.sin(t * .9 + x * 1.1) * Math.sin(t * .53 + 1.3) + .30 * Math.sin(t * 2.3 - x * 2.6 + y * 1.7), s = v * .30 * Math.max(0, g), wx = s * (.55 + .5 * Math.sin(t * .7 + y * 2.)), wy = s * .22 * Math.sin(t * 1.9 + x * 3.1), wz = s * (.85 + .75 * Math.sin(t * 2.9 - x * 3.3 + y * 2.2));
    const X = wx - vel[a], Y = wy - vel[a + 1], Q = wz - vel[a + 2], f = (X * nor[a] + Y * nor[a + 1] + Q * nor[a + 2]) * air * (1 + .25 * v * .3); push[a] = (nor[a] * f + X * .16) * H * H; push[a + 1] = (nor[a + 1] * f + Y * .16 - GRAV) * H * H; push[a + 2] = (nor[a + 2] * f + Q * .16 - .5) * H * H;
  }
}
let odd = 0;
function step(steps) {
  if (!steps) return; now += steps * H; blow(); old.set(p); const had = nv; meet(); far = false;
  if (grip) { const X = hand.x / Z - gx, Y = hand.y / Z - gy, l = Math.hypot(X, Y), k = l ? Math.min(.5, 2.6 * steps * H / l) : 0; gx += X * k; gy += Y * k; const g = grip[0].me; far = pins.some((o, k) => k === Ta[g] && Math.hypot(gx - o.x, gy - o.y) > La[g] * 1.04 + .03 || k === Tb[g] && Math.hypot(gx - o.x, gy - o.y) > Lb[g] * 1.04 + .03); }
  for (let n = 0; n < steps; n++) {
    if (gap > SKIN && fresh > 3) meet(); fresh++; let quick = 0; odd ^= 1; for (let a = 0, i = 0; i < nv; i++, a += 3) { if (!w[i]) { q[a] = p[a]; q[a + 1] = p[a + 1]; q[a + 2] = p[a + 2]; continue; } let x = (p[a] - q[a]) * .9996, y = (p[a + 1] - q[a + 1]) * .9996, z = (p[a + 2] - q[a + 2]) * .9996; const s = Math.sqrt(x * x + y * y + z * z); if (s > quick) quick = s; if (s > FAST) { const k = FAST / s; x *= k; y *= k; z *= k; } q[a] = p[a]; q[a + 1] = p[a + 1]; q[a + 2] = p[a + 2]; p[a] += x + push[a]; p[a + 1] += y + push[a + 1]; p[a + 2] += z + push[a + 2]; } gap += Math.min(quick, FAST) * 2;
    for (const h of hold) { if (w[h.i]) continue; const a = h.i * 3, o = h.o, X = o.x + h.x - p[a], Y = o.y + h.y - p[a + 1], Q = o.z - p[a + 2], l = Math.hypot(X, Y, Q), k = l ? Math.min(.10, FAST * .8 / l) : 0; p[a] += X * k; p[a + 1] += Y * k; p[a + 2] += Q * k; }
    if (grip) for (const g of grip) { const a = g.i * 3, X = gx + g.x - p[a], Y = gy + g.y - p[a + 1], Q = .30 + g.z - p[a + 2], l = Math.hypot(X, Y, Q) || 1e-9, k = Math.min(.22, GRIP / l) * w[g.i]; p[a] += X * k; p[a + 1] += Y * k; p[a + 2] += Q * k; for (let j = 0; j < 3; j++) q[a + j] += (p[a + j] - q[a + j]) * .06; }
    for (let m = 0; m < ne; m++) { const e = odd ? m : ne - 1 - m, a = Ea[e], b = Eb[e], wa = w[a], wb = w[b], s = wa + wb; if (s === 0) continue; const A = a * 3, B = b * 3, x = p[B] - p[A], y = p[B + 1] - p[A + 1], z = p[B + 2] - p[A + 2], l = Math.sqrt(x * x + y * y + z * z) + 1e-9, f = (l - El[e]) / l / s * Ek[e], fa = f * wa, fb = f * wb; p[A] += x * fa; p[A + 1] += y * fa; p[A + 2] += z * fa; p[B] -= x * fb; p[B + 1] -= y * fb; p[B + 2] -= z * fb; }
    // Threads rub against each other: neighbours lose the difference between their speeds, and the sheet as a whole keeps its swing
    if (odd) for (let e = 0; e < ne; e++) { const a = Ea[e], b = Eb[e], wa = w[a] * RUB, wb = w[b] * RUB; if (wa + wb === 0) continue; const A = a * 3, B = b * 3; for (let k = 0; k < 3; k++) { const d = p[B + k] - q[B + k] - p[A + k] + q[A + k]; q[A + k] -= d * wa; q[B + k] += d * wb; } }
    if (!far && !odd) for (let i = 0, a = 0; i < nv; i++, a += 3) { if (!w[i]) continue; for (let s = 0; s < 2; s++) { const k = s ? Tb[i] : Ta[i]; if (k < 0) continue; const o = pins[k], L = (s ? Lb[i] : La[i]) * 1.015 + .004, x = p[a] - o.x, y = p[a + 1] - o.y, z = p[a + 2] - o.z, d2 = x * x + y * y + z * z; if (d2 <= L * L) continue; const f = (L / Math.sqrt(d2) - 1) * .35; p[a] += x * f; p[a + 1] += y * f; p[a + 2] += z * f; } }
    if (odd) for (let e = 0; e < nb; e++) { const a = Ba[e], b = Bb[e], s = w[a] + w[b]; if (s === 0) continue; const A = a * 3, B = b * 3, x = p[B] - p[A], y = p[B + 1] - p[A + 1], z = p[B + 2] - p[A + 2], l = Math.sqrt(x * x + y * y + z * z) + 1e-9, d = l - Bl[e]; if (d > 0) continue; const f = d / l / s * .055, fa = f * w[a], fb = f * w[b]; p[A] += x * fa; p[A + 1] += y * fa; p[A + 2] += z * fa; p[B] -= x * fb; p[B + 1] -= y * fb; p[B + 2] -= z * fb; }
    for (let e = 0; e < np; e++) { const A = Pa[e] * 3, B = Pb[e] * 3, x = p[B] - p[A]; if (x > THICK || x < -THICK) continue; const y = p[B + 1] - p[A + 1], z = p[B + 2] - p[A + 2], l2 = x * x + y * y + z * z; if (l2 > THICK * THICK || l2 === 0) continue; const wa = w[Pa[e]], wb = w[Pb[e]], s = wa + wb; if (s === 0) continue; const l = Math.sqrt(l2), f = (THICK - l) / l / s; p[A] -= x * f * wa; p[A + 1] -= y * f * wa; p[A + 2] -= z * f * wa; p[B] += x * f * wb; p[B + 1] += y * f * wb; p[B + 2] += z * f * wb;
      for (let k = 0; k < 3; k++) { const va = p[A + k] - q[A + k], vb = p[B + k] - q[B + k], d = (vb - va) * .06; q[A + k] -= d * wa; q[B + k] += d * wb; } }
    for (let i = 0, a = 0; i < nv; i++, a += 3) { if (p[a + 2] < .02) { p[a + 2] = .02; q[a] += (p[a] - q[a]) * .12; q[a + 1] += (p[a + 1] - q[a + 1]) * .12; } else if (p[a + 2] > 1.1) p[a + 2] = 1.1; if (p[a + 1] < FLOOR) { p[a + 1] = q[a + 1] = FLOOR; q[a] = p[a]; q[a + 2] = p[a + 2]; } }
  }
  let s = 0; for (let i = 0, t = 1 / (steps * H); i < had * 3; i += 3) { vel[i] = (p[i] - old[i]) * t; vel[i + 1] = (p[i + 1] - old[i + 1]) * t; vel[i + 2] = (p[i + 2] - old[i + 2]) * t; s += Math.hypot(vel[i], vel[i + 1], vel[i + 2]); } tear();
  // Only what you can see moving is heard
  rush += (Math.min(1.4, Math.max(0, s / had - .20) * .9) - rush) * .3;
}

// ---- The hand
const near = (x, y) => { let b = -1, d = .13; for (let i = 0; i < nv; i++) { const k = 1 / (1 - p[i * 3 + 2] * .16), e = Math.hypot(p[i * 3] * k - x, p[i * 3 + 1] * k - y) - p[i * 3 + 2] * .15; if (e < d) { d = e; b = i; } } return b; }, knob = (x, y) => pins.find(o => Math.hypot(o.x - x, o.y - y) < .075);
const hand = Stage.hand(box, {
  down(h) { busy = now + 4; const o = knob(h.x / Z, h.y / Z); if (o) { carry = o; Sound.play('strike', 'wood', .3, .9); } else { const g = near(h.x / Z, h.y / Z); if (g >= 0) { rush += .25; grip = []; gx = p[g * 3]; gy = p[g * 3 + 1]; for (let i = 0; i < nv; i++) if (rest(i, g) < .085 && Math.hypot(p[i * 3] - p[g * 3], p[i * 3 + 1] - p[g * 3 + 1], p[i * 3 + 2] - p[g * 3 + 2]) < .12) grip.push({ i, me: g, x: (p[i * 3] - p[g * 3]) * .8, y: (p[i * 3 + 1] - p[g * 3 + 1]) * .8, z: (p[i * 3 + 2] - p[g * 3 + 2]) * .8 }); } } box.style.cursor = grip || carry ? 'grabbing' : ''; },
  up() { if (carry) Sound.play('strike', 'wood', .4, .7); grip = carry = null; busy = now + 4; box.style.cursor = 'grab'; },
  move(h) { busy = now + 4; if (carry) { const a = box.clientWidth / box.clientHeight / Z - .06; carry.x = Math.max(-a, Math.min(a, h.x / Z)); carry.y = Math.max(-.6, Math.min(1.02, h.y / Z)); for (let r = 0; r < 4; r++) for (const o of pins) { if (o === carry) continue; const x = carry.x - o.x, y = carry.y - o.y, l = Math.hypot(x, y), L = Math.abs(o.at - carry.at) * S * .985; if (l > L) { carry.x = o.x + x * L / l; carry.y = o.y + y * L / l; } } return; } if (grip) return; const X = h.x / Z, Y = h.y / Z; box.style.cursor = knob(X, Y) || near(X, Y) >= 0 ? 'grab' : ''; const v = Math.min(.06, Math.hypot(h.dx, h.dy)); for (let i = 0; i < nv; i++) { const e = Math.hypot(p[i * 3] - X, p[i * 3 + 1] - Y); if (e < .24 && w[i]) { const k = (1 - e / .24) * .035; q[i * 3] -= h.dx * k; q[i * 3 + 1] -= h.dy * k; q[i * 3 + 2] -= v * k * .9; } } } });
Stage.hold(box, (x, y) => knob(x / Z, y / Z) || near(x / Z, y / Z) >= 0);

// ---- What the light needs: which way each point looks, and how deep it lies
const flat = new Float32Array(M), more = new Float32Array(M), many = new Float32Array(M);
function dress() {
  nor.fill(0, 0, nv * 3); for (let t = 0; t < TN * 3; t += 3) { const a = T[t] * 3, b = T[t + 1] * 3, d = T[t + 2] * 3, x = p[b] - p[a], y = p[b + 1] - p[a + 1], z = p[b + 2] - p[a + 2], X = p[d] - p[a], Y = p[d + 1] - p[a + 1], Q = p[d + 2] - p[a + 2], i = y * Q - z * Y, j = z * X - x * Q, k = x * Y - y * X; nor[a] += i; nor[a + 1] += j; nor[a + 2] += k; nor[b] += i; nor[b + 1] += j; nor[b + 2] += k; nor[d] += i; nor[d + 1] += j; nor[d + 2] += k; }
  for (let i = 0; i < nv * 3; i += 3) { const l = Math.sqrt(nor[i] * nor[i] + nor[i + 1] * nor[i + 1] + nor[i + 2] * nor[i + 2]) || 1; nor[i] /= l; nor[i + 1] /= l; nor[i + 2] /= l; flat[i / 3] = p[i + 2]; }
  for (let r = 0; r < 7; r++) { more.fill(0, 0, nv); many.fill(0, 0, nv); for (let e = 0; e < ne; e++) { const a = Ea[e], b = Eb[e]; more[a] += flat[b]; more[b] += flat[a]; many[a]++; many[b]++; } for (let i = 0; i < nv; i++) if (many[i]) flat[i] = more[i] / many[i]; } for (let i = 0; i < nv; i++) pit[i] = flat[i] - p[i * 3 + 2];
}

// ---- Its picture. The canvas reaches past its place on the page, and further while the sheet does.
const VIEW = `uniform vec4 at;vec4 see(vec3 p){float k=1./(1.-p.z*.16);return vec4(p.xy*k*at.xy+at.zw,-p.z*.8,1);}vec2 fall(vec3 p){return (p.xy+p.z*vec2(${LEAN[0]},${LEAN[1].toFixed(2)}))*at.xy+at.zw;}`;
const cloth = G.prog(`uniform sampler2D up;uniform vec2 px;in vec3 n,g;in vec2 u,s;in float pit,cut;uniform float night;out vec4 o;float r1(float x){return fract(sin(x*91.7)*43758.5);}
void main(){vec2 ed=u*vec2(228.,201.);if(cut>.02&&fwidth(cut)>1e-5){vec2 th=floor(ed);float e=max(r1(th.x+3.),r1(th.y+71.));if(cut>.62+.38*e)discard;}
 vec3 m=normalize(n);if(!gl_FrontFacing)m=-m;if(m.z<0.)m.z*=.3;m=normalize(m);vec3 f=m,l=normalize(vec3(-.52,.50,1.));vec2 t=ed*3.14159;float far=max(fwidth(t.x),fwidth(t.y)),fine=smoothstep(2.2,.7,far);
 float warp=sin(t.x),weft=sin(t.y),up_=sign(sin(t.x*.5+1.57)*sin(t.y*.5+1.57)+1e-4),th=mix(abs(weft),abs(warp),up_*.5+.5);float slub=r1(floor(ed.x))*.5+r1(floor(ed.y)+40.)*.5;m=normalize(m+vec3(up_>0.?cos(t.x)*.15:0.,up_<0.?-cos(t.y)*.15:0.,0.)*fine);
 float y=u.y;vec3 k=vec3(.905,.875,.81)*(1.-(slub-.5)*.075);float w=fwidth(y)*.7,band=smoothstep(.795-w,.795+w,y)*smoothstep(.875+w,.875-w,y),line=smoothstep(.76-w,.76+w,y)*smoothstep(.772+w,.772-w,y)+smoothstep(.898-w,.898+w,y)*smoothstep(.910+w,.910-w,y)+smoothstep(.09-w,.09+w,y)*smoothstep(.102+w,.102-w,y);k=mix(k,vec3(.055,.27,.33),band);k=mix(k,vec3(1.,.40,.02),min(line,1.));if(!gl_FrontFacing)k=mix(k,vec3(.8),.12);
 vec2 e=min(u,1.-u);float hem=min(e.x,e.y),wh=fwidth(hem);k*=1.-.16*smoothstep(.0015+wh,.0,abs(hem-.014));k*=1.+.03*step(hem,.014);
 // Folds throw their shadow on the sheet itself: s is where the light through this point meets the page
 float sun=0.;float a0=fract(sin(dot(gl_FragCoord.xy,vec2(12.9,78.2)))*43758.5)*6.283;for(int i=0;i<10;i++){float a=a0+float(i)*2.4,r=sqrt((float(i)+.5)/10.)*3.6;float h=texture(up,s+vec2(cos(a),sin(a))*r*px).g;sun+=1.-smoothstep(.030,.075,h-g.z);}sun/=10.;
 float d=dot(m,l),lit=max(d*.90+.10,0.)*sun,back=max(-d,0.)*.35*sun;float ao=exp(-max(pit,0.)*15.)*(1.+clamp(-pit,0.,.03)*3.);ao*=mix(.80,1.,sun);float sheen=pow(1.-abs(m.z),3.)*.18;
 vec3 r=k*(mix(vec3(.23,.22,.21),vec3(.33,.36,.41),f.y*.5+.5)*ao+vec3(1.04,.985,.91)*(lit*mix(.6,1.,ao)+back)*.84)+sheen*lit*k;r*=1.-(1.-th)*.20*fine;r*=mix(1.,.86,night);o=vec4(pow(r,vec3(.88)),1.);}`,
 VIEW + `in vec3 P,Q;in vec2 V;in float D,R;out vec3 n,g;out vec2 u,s;out float pit,cut;void main(){n=Q;g=P;u=V/vec2(${W},${LONG.toFixed(5)});pit=D;cut=R;s=fall(P+Q*.004)*.5+.5;gl_Position=see(P);}`);
const cast = G.prog(`in float z;out vec4 o;void main(){o=vec4(1,z,0,1);}`, VIEW + `in vec3 P;out float z;void main(){z=P.z;gl_Position=vec4(fall(P),0,1);}`);
const soft = G.prog(`uniform sampler2D t;uniform vec2 by;in vec2 v;out vec4 o;void main(){vec2 s=vec2(0);float k=0.;for(int i=-9;i<=9;i++){float w=exp(-float(i*i)/28.);vec2 c=texture(t,v+by*float(i)).rg;s+=c*w;k+=w;}o=vec4(s/k,0,1);}`);
// Sharp where the sheet lies on the page, wide where it hangs away from it
const lay = G.prog(`uniform sampler2D t,f;uniform float night;in vec2 v;out vec4 o;void main(){vec2 a=texture(t,v).rg,b=texture(f,v).rg;float h=b.g/max(b.r,.02),s=mix(a.r,b.r,smoothstep(.03,.34,h));vec2 e=min(v,1.-v);s*=smoothstep(0.,.05,min(e.x,e.y));o=vec4(0,0,0,s*mix(.42,.62,night)*mix(1.,.72,smoothstep(.1,.9,h)));}`);
const dots = G.prog(`uniform vec3 col;out vec4 o;void main(){vec2 p=gl_PointCoord*2.-1.;float r=dot(p,p);if(r>1.)discard;vec3 n=vec3(p.x,-p.y,sqrt(1.-r));float d=max(dot(n,normalize(vec3(-.52,.5,1.))),0.);o=vec4(col*(.32+d*.8)+pow(max(dot(n,normalize(vec3(-.3,.3,1.))),0.),60.)*.8,1.)*smoothstep(1.,.86,r);}`, VIEW + `uniform float s;uniform vec3 me;void main(){gl_Position=see(me);gl_Position.z=-.95;gl_PointSize=s;}`);
const feed = (prog, l) => { const v = gl.createVertexArray(); gl.bindVertexArray(v); for (const [name, b, n] of l) { const at = gl.getAttribLocation(prog.p, name); if (at < 0) continue; gl.bindBuffer(gl.ARRAY_BUFFER, b); gl.enableVertexAttribArray(at); gl.vertexAttribPointer(at, n, gl.FLOAT, false, 0, 0); } gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, quads); gl.bindVertexArray(null); return v; };
const own = [[p, 3], [nor, 3], [uv, 2], [pit, 1], [raw, 1]], B = own.map(([a]) => { const b = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, b); gl.bufferData(gl.ARRAY_BUFFER, a, gl.DYNAMIC_DRAW); return b; }), va = feed(cloth, [['P', B[0], 3], ['Q', B[1], 3], ['V', B[2], 2], ['D', B[3], 1], ['R', B[4], 1]]), vs = feed(cast, [['P', B[0], 3]]), empty = gl.createVertexArray();
let wide = false, calm = 0, place = '', dark = null; const NEAR = .16, FARR = .66;
function room(dt) {
  const w_ = box.clientWidth, h = box.clientHeight, a = w_ / h; let x0 = 9, x1 = -9, y0 = 9, y1 = -9; for (let i = 0; i < nv * 3; i += 3) { const y = p[i + 1]; if (y < FLOOR + .3) continue; const z = p[i + 2], k = 1 / (1 - z * .16), x = p[i]; x0 = Math.min(x0, x * k); x1 = Math.max(x1, x * k, x + z * LEAN[0]); y0 = Math.min(y0, y * k, y + z * LEAN[1]); y1 = Math.max(y1, y * k); }
  const g = .09, out = x0 * Z - g < -a - NEAR * 2 || x1 * Z + g > a + NEAR * 2 || y0 * Z - g < -1 - NEAR * 2 || y1 * Z + g > 1 + NEAR * 2; calm = out || grip ? 0 : calm + dt; wide = out || wide && calm < .8;
  const m = Math.round((wide ? FARR : NEAR) * h), W_ = w_ + m * 2, H_ = h + m * 2, was = [m, W_, H_].join(); if (was !== place) { place = was; c.style.cssText = `left:${-m}px;top:${-m}px;width:${W_}px;height:${H_}px`; if (dark) for (const t of dark) t.free(); const k = Math.min(1, 1500 / Math.max(W_, H_)), x = Math.round(W_ * k), y = Math.round(H_ * k); dark = [G.half(x, y), ...[0, 1, 2, 3].map(() => G.half(x >> 1, y >> 1))]; }
  const z = Stage.size(c, Math.min(2, Math.sqrt(5.5e6 / (W_ * H_)))); return { ...z, u: h * z.d, at: [Z * h / W_, Z * h / H_, 0, 0] };
}
// Once nothing of it is left to see, a new one is hung
function missed(dt) { let n = 0; const a = box.clientWidth / box.clientHeight + FARR * 2; for (let i = 0; i < nv * 3; i += 3) if (p[i + 1] * Z > -1.25 && Math.abs(p[i] * Z) < a) n++; gone = n < nv * .22 && !grip && !carry ? gone + dt : 0; if (gone > 1.3) hang(Stage.knobs['cloth.pins']); }

hang(Stage.knobs['cloth.pins']); Stage.acts['cloth.pins'] = n => { if (torn) hang(n); else pinUp(n); Sound.play('strike', 'wood', .4, .7); }; Stage.acts['cloth.again'] = () => hang(Stage.knobs['cloth.pins']);
// It has come to rest before anybody sees it, worked out while the page has nothing else to do
let early = 110; const idle = window.requestIdleCallback ?? (f => setTimeout(f, 30)), settle = () => { if (early <= 0) return; early--; step(14); dress(); idle(settle); }; idle(settle);
let left = 0; window.Cloth = { p, get n() { return nv; }, get most() { return most; }, get wide() { return wide; }, get pairs() { return np; }, step, dress, cost: 0 };
Stage.add('cloth', { p, get torn() { return torn; }, turn(v) { if (!v) { Sound.bed('cloth', 0); Sound.bed('tear', 0); grip = carry = null; if (torn) hang(Stage.knobs['cloth.pins']); } }, frame(dt) {
  const night = +Stage.dark.matches, t0 = performance.now(); while (early > 0 && performance.now() - t0 < 9) { early--; step(14); dress(); } if (!Stage.still.matches || hand.in || now < busy) { left = Math.min(left + dt, .036); const n = Math.min(14, Math.floor(left / H)); left -= n * H; step(n); } missed(dt); dress(); Cloth.cost += (performance.now() - t0 - Cloth.cost) * .05;
  const z = room(dt), view = { at: z.at }; own.forEach(([a, n], i) => { gl.bindBuffer(gl.ARRAY_BUFFER, B[i]); gl.bufferSubData(gl.ARRAY_BUFFER, 0, a, 0, nv * n); });
  const [up, a, b, d, e] = dark, blur = (from_, to, x, y) => { G.to(to); G.use(soft, { t: from_, by: [x / to.w, y / to.h] }); G.full(); }; gl.disable(gl.DEPTH_TEST); gl.enable(gl.BLEND); gl.blendEquation(gl.MAX); gl.clearColor(0, 0, 0, 0); G.to(up); gl.clear(gl.COLOR_BUFFER_BIT); G.use(cast, view); gl.bindVertexArray(vs); gl.drawElements(gl.TRIANGLES, TN * 3, gl.UNSIGNED_SHORT, 0); gl.blendEquation(gl.FUNC_ADD); gl.disable(gl.BLEND);
  const k = z.u / z.d / 592 * (a.w / (c.clientWidth / 2)); blur(up, a, .55 * k, 0); blur(a, b, 0, .55 * k); blur(b, d, 2.0 * k, 0); blur(d, e, 0, 2.0 * k);
  rip *= Math.exp(-dt * 16); Sound.bed('cloth', rush * (.35 + .65 * Stage.close(box))); Sound.bed('tear', rip);
  G.to(null); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT); G.use(lay, { t: b, f: e, night }); G.full(); gl.enable(gl.DEPTH_TEST); G.use(cloth, { ...view, night, up, px: [1.5 / up.w, 1.5 / up.h] }); gl.bindVertexArray(va); gl.drawElements(gl.TRIANGLES, TN * 3, gl.UNSIGNED_SHORT, 0);
  gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA); gl.bindVertexArray(empty); for (const o of pins) { G.use(dots, { ...view, s: z.u * .030, me: [o.x, o.y, .12], col: [1, .40, .03] }); gl.drawArrays(gl.POINTS, 0, 1); }
} });
}
}

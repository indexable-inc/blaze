// The sound of the page. Nothing is recorded: each sound is worked out from what made it.
//   strike  a solid thing is hit, and rings in its own modes
//   bubble  air closes in under water. Its size gives its pitch (Minnaert), and it rises as it goes
//   bed     what goes on for a while: water, cloth, rolling, air through blades
//   drum    the drum machine, to the sample
// All of it stands in one room. It runs in an audio worklet, and in a test without a browser.
{
const TAU = Math.PI * 2, NM = 6, NV = 72, NB = 72;
let seed = 0x2545F491; const noise = () => { seed ^= seed << 13; seed ^= seed >>> 17; seed ^= seed << 5; return (seed | 0) / 2147483648; }, chance = () => (noise() + 1) / 2;
// hz, how the modes lie, how long each rings, how loud each is, how much of the hit is heard, how much of the room
const STUFF = {
  glass: { hz: 2900, at: [1, 1.52, 1.97, 2.44, 3.02, 3.71], t: [.030, .024, .018, .014, .010, .008], g: [1, .8, .6, .5, .35, .25], hit: .30, room: .10 },
  stone: { hz: 230, at: [1, 1.83, 2.91, 4.37, 6.2, 8.9], t: [.055, .042, .030, .020, .013, .008], g: [1, .75, .55, .35, .22, .14], hit: .25, room: .16 },
  wood: { hz: 420, at: [1, 2.57, 4.65, 6.98, 9.1, 11.6], t: [.075, .040, .022, .014, .010, .007], g: [1, .55, .34, .2, .12, .08], hit: .20, room: .18 },
  metal: { hz: 610, at: [1, 1.594, 2.136, 2.653, 3.598, 4.903], t: [1.9, 1.5, 1.15, .85, .5, .3], g: [.8, 1, .7, .55, .36, .22], hit: .07, room: .30 },
  key: { hz: 1150, at: [1, 1.71, 2.63, 3.9, 5.2, 7.1], t: [.016, .012, .009, .006, .004, .003], g: [1, .8, .7, .5, .4, .3], hit: .50, room: .07 },
  tick: { hz: 2300, at: [1, 2.31, 3.6], t: [.009, .006, .004], g: [1, .5, .3], hit: .22, room: .05 },
};
class Band { // a state variable filter that stays sound while it is being turned
  constructor() { this.a = this.b = 0; this.set(1000, 1, 48000); } set(hz, q, sr) { const g = Math.tan(Math.PI * Math.min(hz, sr * .45) / sr), k = 1 / q; this.k = k; this.g = g; this.c = 1 / (1 + g * (g + k)); }
  go(x) { const v = (this.b * -1 + x - this.a * (this.g + this.k)) * this.c, bp = this.g * v + this.a, lp = this.g * bp + this.b; this.a = this.g * v + bp; this.b = this.g * bp + lp; this.lp = lp; this.bp = bp * this.k; this.hp = v; return lp; }
}
class Synth {
  constructor(sr) {
    this.sr = sr; this.m = new Float64Array(NV * NM * 4); this.v = Array.from({ length: NV }, () => ({ on: 0, wait: 0, n: 0, hit: 0, fall: 0, l: 0, r: 0, room: 0, f: new Band(), tail: 0 })); this.nv = 0;
    this.b = Array.from({ length: NB }, () => ({ on: 0, wait: 0, p: 0, w: 0, up: 0, a: 0, fall: 0, rise: 0, l: 0, r: 0 })); this.nb = 0; this.shots = [];
    this.beds = {}; for (const k of ['water', 'stir', 'cloth', 'roll', 'spin', 'tear', 'gale', 'surf']) this.beds[k] = { v: 0, want: 0, p: 0, wantp: 0, f: new Band(), g: new Band(), pan: 0 }; this.pink = new Float64Array(6); this.slow = 0; this.turn = 0; this.lap = 0; this.lapTo = .5;
    // The room: eight delays that feed each other
    const len = [1187, 1423, 1721, 1973, 2281, 2617, 2939, 3331].map(n => Math.round(n * sr / 48000)); this.lines = len.map(n => ({ d: new Float32Array(n), i: 0, lp: 0, g: 10 ** (-3 * n / sr / 1.35) })); this.pre = new Float32Array(Math.round(sr * .014)); this.pi = 0; this.o = new Float64Array(8); this.lo = 0;
    this.gain = 1; this.ahead = [new Float32Array(128), new Float32Array(128)]; this.ai = 0; this.dc = [0, 0, 0, 0]; this.vol = 1; this.volTo = 1; this.L = this.R = this.S = 0; this.need = 1; this.keep = 0;
  }
  pan(x) { const a = (Math.max(-1, Math.min(1, x)) * .7 + 1) * Math.PI / 4; return [Math.cos(a), Math.sin(a)]; }
  // v: how hard, 0 to 1. A harder hit is louder and brighter. size: larger is lower and rings longer.
  strike(stuff, v, size = 1, x = 0, wait = 0) {
    const s = STUFF[stuff], k = this.nv, o = this.v[k]; this.nv = (k + 1) % NV; const hz = s.hz / size * (1 + noise() * .012), top = (1600 + 15000 * v ** .7) * (stuff === 'glass' || stuff === 'tick' || stuff === 'key' ? 1 : stuff === 'metal' ? .5 : .32), amp = v ** 1.25; let longest = 0;
    for (let i = 0; i < NM; i++) { const j = (k * NM + i) * 4; this.m.fill(0, j, j + 4); if (i >= s.at.length) continue; const f = hz * s.at[i] * (1 + noise() * .004); if (f > this.sr * .45) continue; const t = s.t[i] * size ** .6, w = TAU * f / this.sr, r = Math.exp(-1 / (t * this.sr)), g = amp * s.g[i] * Math.exp(-((f / top) ** 2)) * (.75 + .25 * noise()); this.m[j] = 2 * r * Math.cos(w); this.m[j + 1] = r * r; this.m[j + 3] = -g * Math.sin(w) / r; longest = Math.max(longest, t); }
    const [l, r] = this.pan(x); o.on = 1; o.wait = Math.round(wait * this.sr); o.n = Math.round(longest * 7.5 * this.sr); o.hit = amp * s.hit; o.fall = Math.exp(-1 / ((stuff === 'stone' ? .0045 : .0016) * this.sr)); o.f.set(Math.min(top, hz * 2.6), .8, this.sr); o.l = l; o.r = r; o.room = s.room;
  }
  bubble(hz, a, x = 0, wait = 0) { const o = this.b[this.nb]; this.nb = (this.nb + 1) % NB; const d = .043 * hz + .0014 * hz ** 1.5, [l, r] = this.pan(x); o.on = 1; o.wait = Math.round(wait * this.sr); o.p = 0; o.w = TAU * hz / this.sr; o.up = 1 + .12 * d / this.sr; o.a = a; o.rise = 0; o.fall = Math.exp(-d * .42 / this.sr); o.l = l; o.r = r; }
  drop(v, x) { this.shot({ dur: .03, room: .2, x, make: () => { const f = new Band(); f.set(2600 + 2400 * v, .9, this.sr); return t => { f.go(noise()); return f.bp * Math.exp(-t / .0035) * v * .10; }; } }); const hz = 1500 - 950 * v + 500 * chance(); this.bubble(hz, .16 + .22 * v, x, .016 + chance() * .02); if (chance() < .5 + v * .5) this.bubble(hz * (1.35 + chance() * .9), .07 + .10 * v, x + noise() * .1, .05 + chance() * .06); for (let n = Math.round(v * 9); n--;) this.bubble(900 + 2800 * chance() ** 1.5, .02 + .05 * v * chance(), x + noise() * .2, .04 + chance() * .22); }
  splash(v, x) { this.shot({ dur: .9, room: .35, x, make: () => { const f = new Band(), g = new Band(); return t => { const e = (1 - Math.exp(-t / .006)) * (Math.exp(-t / .055) + .35 * Math.exp(-t / .26)); f.set(900 + 2600 * Math.exp(-t / .12), .7, this.sr); g.set(260, .8, this.sr); const n = noise(); f.go(n); g.go(n); return (f.bp * .55 + g.lp * .8 * Math.exp(-t / .07)) * e * v * .62; }; } }); for (let n = Math.round(10 + v * 34); n--;) { const t = chance(); this.bubble(320 + 2700 * chance() ** 2 + 500 * t, (.03 + .13 * chance() ** 2) * v * (1 - t * .6), x + noise() * .3, .03 + t * t * .62); } }
  thunder(v, x) { // The crack first, then the same crack again from farther along the bolt, duller each time
    const sr = this.sr, far = Array.from({ length: 16 }, (_, i) => [.02 + i * .16 + chance() * .22, (.35 + .65 * chance()) * Math.exp(-i / 6.5)]); this.shot({ dur: 5.5, room: .30, x, make: () => { const f = new Band(), g = new Band(), h = new Band(); h.set(38, .8, sr); return t => { const w = noise(); let e = 0; for (const [at, a] of far) if (t > at) e += a * Math.exp(-(t - at) / .34); f.set(110 + 520 * Math.exp(-t / .5), .7, sr); g.set(2400, .6, sr); f.go(w); g.go(w); h.go(w * e); return (f.lp * e * .95 + h.lp * 1.6 + g.bp * .5 * Math.exp(-t / .045)) * v * .62 * Math.min(1, t * 900) * Math.min(1, (5.5 - t) * 1.2); }; } }); }
  shot(o) { if (this.shots.length > 30) this.shots.shift(); const [l, r] = this.pan(o.x ?? 0); this.shots.push({ go: o.make(), wait: Math.round((o.wait ?? 0) * this.sr), n: 0, end: Math.round(o.dur * this.sr), l, r, room: o.room ?? .1 }); }
  drum(what, wait = 0, v = 1, hz = 0) {
    const sr = this.sr, B = (h, q) => { const f = new Band(); f.set(h, q, sr); return f; }, env = Math.exp;
    if (what === 'kick') this.shot({ dur: .6, room: .035, wait, make: () => { let p = 0; const f = B(3800, .7); return t => { p += TAU * (46 + 62 * env(-t / .032) + 210 * env(-t / .0055)) / sr; f.go(noise()); return (Math.tanh(Math.sin(p) * 1.9 * env(-t / .19)) * .80 + f.bp * env(-t / .0024) * .30) * v * Math.min(1, t * 2500); }; } });
    if (what === 'snare') this.shot({ dur: .5, room: .20, wait, make: () => { let p = 0, q = 0; const f = B(3300, .55), h = B(900, .7); return t => { p += TAU * (182 + 90 * env(-t / .008)) / sr; q += TAU * (331 + 60 * env(-t / .008)) / sr; f.go(noise()); h.go(f.bp + f.hp * .35); return (Math.sin(p) * .42 * env(-t / .075) + Math.sin(q) * .24 * env(-t / .045) + h.hp * .62 * (env(-t / .095) * .8 + env(-t / .012) * .5)) * v * .9; }; } });
    if (what === 'hat') this.shot({ dur: .22, room: .06, wait, x: .22, make: () => { const w = [205.3, 304.4, 369.6, 522.7, 540, 800].map(h => h * 1.92 / sr), p = w.map(() => chance()), f = B(9400, .9), g = B(7200, .7); return t => { let s = 0; for (let i = 0; i < 6; i++) { p[i] = (p[i] + w[i]) % 1; s += Math.sin(TAU * p[i] + 2.2 * Math.sin(TAU * p[(i + 1) % 6])); } f.go(s * .17 + noise() * .45); g.go(f.bp + f.hp * .3); return g.hp * env(-t / .034) * v * .62; }; } });
    if (what === 'clap') this.shot({ dur: .5, room: .30, wait, x: -.16, make: () => { const f = B(1250, 1.5), g = B(2500, 1); return t => { let e = 0; for (const d of [0, .0105, .0205]) if (t >= d) e = Math.max(e, env(-(t - d) / .0042)); if (t > .030) e = Math.max(e, env(-(t - .030) / .085) * .85); const n = noise(); f.go(n); g.go(n); return (f.bp * 1.25 + g.bp * .4) * e * v * .85; }; } });
    if (what === 'bass') this.shot({ dur: .5, room: .02, wait, make: () => { let p = 0, z = 0; const w = hz / sr, f = B(400, 1.5), blep = (p, w) => p < w ? (p /= w, p + p - p * p - 1) : p > 1 - w ? (p = (p - 1) / w, p * p + p + p + 1) : 0; return t => { p = (p + w) % 1; z += TAU * hz / sr; const saw = 2 * p - 1 - blep(p, w); f.set(130 + 1500 * env(-t / .075), 1.7, sr); f.go(saw); return Math.tanh(f.lp * .85 + Math.sin(z) * .55) * Math.min(1, t * 400) * env(-t / .17) * (t > .4 ? (.5 - t) * 10 : 1) * v * .55; }; } });
    if (what === 'bell') this.shot({ dur: 2.2, room: .42, wait, x: hz > 800 ? .3 : -.3, make: () => { let p = 0, q = 0, r = 0; return t => { p += TAU * hz / sr; q += TAU * hz * 3.503 / sr; r += TAU * hz * 1.0021 / sr; return (Math.sin(p + 1.5 * env(-t / .10) * Math.sin(q)) * env(-t / .42) + .4 * Math.sin(r) * env(-t / .8)) * Math.min(1, t * 1500) * v * .15; }; } });
  }
  // A struck bar: what the games play
  note(hz, v, long, wait = 0) { const sr = this.sr; this.shot({ dur: Math.max(.12, long * 3.2), room: .22, wait, x: noise() * .3, make: () => { let p = 0, q = 0; const T = Math.max(.03, long * .62), dull = Math.min(1, 900 / hz); return t => { p += TAU * hz / sr; q += TAU * hz * 3.98 / sr; return (Math.sin(p) * Math.exp(-t / T) + .26 * dull * Math.sin(q) * Math.exp(-t / (T * .22)) + noise() * .10 * Math.exp(-t / .0016)) * Math.min(1, t * 1800) * v * 1.15; }; } }); }
  bed(name, v, p = 0, x = 0) { const o = this.beds[name]; o.want = v; o.wantp = p; o.pan = x; }
  hear([kind, ...a]) { if (kind === 'vol') this.volTo = a[0]; else if (kind === 'hush') { for (const k in this.beds) this.beds[k].want = 0; } else this[kind]?.(...a); this.keep = 0; }

  bedsAt(ease) { // slow things, once in 32 samples
    for (const k in this.beds) { const o = this.beds[k]; o.v += (o.want - o.v) * (k === 'tear' ? ease * 3 : ease); o.p += (o.wantp - o.p) * ease; if (o.want === 0 && o.v < 1e-5) o.v = 0; }
    const { water, stir, cloth, roll, spin, tear, gale, surf } = this.beds, sr = this.sr, step = 32 / sr; this.slow += step; if (Math.abs(this.lapTo - this.lap) < .04) this.lapTo = chance(); this.lap += (this.lapTo - this.lap) * step * 1.3;
    if (gale.v) { const g = .55 + .45 * Math.sin(this.slow * .7 + 2 * Math.sin(this.slow * .31)) * Math.sin(this.slow * 1.9); this.gust = g; gale.f.set(260 + 420 * gale.v * g, 1.1, sr); gale.g.set(820 + 900 * gale.v * g, 5, sr); } if (surf.v) { this.wash = (.5 + .5 * Math.sin(this.slow * 1.05 + Math.sin(this.slow * .43) * 1.5)) ** 2; surf.f.set(240 + 900 * this.wash, .6, sr); }
    if (water.v) { water.f.set(300 + 420 * this.lap, .8, sr); water.g.set(1300 + 900 * this.lap, .6, sr); if (chance() < step * water.v * (3 + 16 * this.lap)) this.bubble(420 + 1500 * chance() ** 1.6, .022 + .05 * chance() ** 2, noise()); }
    if (stir.v) { stir.f.set(500 + 1500 * Math.min(1, stir.v), .7, sr); if (chance() < step * stir.v * 90) this.bubble(500 + 2300 * chance() ** 1.4, (.02 + .09 * chance() ** 2) * Math.min(1, stir.v), stir.pan + noise() * .15); }
    if (cloth.v) { cloth.f.set(700 + 1900 * Math.min(1, cloth.v), .6, sr); cloth.g.set(170, .7, sr); }
    if (roll.v) { roll.f.set(620 + 700 * Math.min(1, roll.v), .9, sr); roll.g.set(2300, .8, sr); }
    if (spin.v) { spin.f.set(260 + 210 * spin.v, 1.3, sr); spin.g.set(1500 + 260 * spin.v, .8, sr); } tear.f.set(3300, .7, sr); tear.g.set(1400, .8, sr);
  }
  bedNoise() {
    const { water, stir, cloth, roll, spin, tear, gale, surf } = this.beds; if (!(gale.v || surf.v || water.v || stir.v || cloth.v || roll.v || spin.v || tear.v)) return; const w = noise(), k = this.pink; k[0] = .99765 * k[0] + w * .0990460; k[1] = .96300 * k[1] + w * .2965164; k[2] = .57 * k[2] + w * 1.0526913; const n = (k[0] + k[1] + k[2] + w * .1848) * .28; let s = 0;
    if (gale.v) { gale.f.go(n); gale.g.go(n); s += (gale.f.bp * .26 + gale.g.bp * .07 * this.gust) * gale.v * (.4 + .6 * this.gust); } if (surf.v) { surf.f.go(n); s += surf.f.lp * .22 * surf.v * (.35 + .65 * this.wash); }
    if (water.v) { water.f.go(n); water.g.go(n); s += (water.f.lp * .085 * (.3 + this.lap) + water.g.bp * .035 * this.lap * this.lap) * water.v; }
    if (stir.v) { stir.f.go(n); s += stir.f.bp * .42 * Math.min(1.2, stir.v); }
    if (cloth.v) { cloth.f.go(n); cloth.g.go(n); const c = Math.min(1.4, cloth.v), fl = .7 + .3 * Math.sin(this.slow * 23 + Math.sin(this.slow * 7) * 2); s += (cloth.f.bp * .20 * c ** 1.3 + cloth.g.lp * .34 * c * c) * fl; }
    if (roll.v) { roll.f.go(n); roll.g.go(chance() < .012 ? w * 3 : 0); s += (roll.f.bp * .16 + roll.g.bp * .10) * Math.min(1.3, roll.v); }
    if (spin.v) { this.turn = (this.turn + spin.v * spin.p / TAU / this.sr) % 1; const pass = .35 + .65 * (.5 + .5 * Math.cos(this.turn * TAU)) ** 3; spin.f.go(n); spin.g.go(n); const a = Math.min(1, spin.v / 9); s += (spin.f.bp * .55 + spin.g.bp * .20) * pass * a ** 1.1; }
    if (tear.v > .001) { const c = chance() < .05 + .10 * tear.v ? w * (2 + 3 * chance()) : 0; tear.f.go(c); tear.g.go(c); s += (tear.f.bp * .42 + tear.g.bp * .40) * Math.min(1, tear.v); }
    this.L += s; this.R += s; this.S += s * .10;
  }
  fill(L, R) {
    const n = L.length, sr = this.sr; if (this.keep > sr * 4) { L.fill(0); R.fill(0); return; } let loud = 0; const ease = 1 - Math.exp(-32 / sr / .035);
    for (let t = 0; t < n; t++) {
      if (t % 32 === 0) this.bedsAt(ease); this.L = this.R = this.S = 0; this.bedNoise();
      for (let k = 0; k < NV; k++) { const o = this.v[k]; if (!o.on) continue; if (o.wait > 0) { o.wait--; continue; } let s = 0; const m = this.m; for (let j = k * NM * 4, e = j + NM * 4; j < e; j += 4) { const y = m[j] * m[j + 2] - m[j + 1] * m[j + 3]; m[j + 3] = m[j + 2]; m[j + 2] = y; s += y; } s *= .30; if (o.hit > 1e-5) { o.f.go(noise() * o.hit); s += o.f.bp; o.hit *= o.fall; } this.L += s * o.l; this.R += s * o.r; this.S += s * o.room; if (--o.n <= 0) o.on = 0; }
      for (const o of this.b) { if (!o.on) continue; if (o.wait > 0) { o.wait--; continue; } o.p += o.w; o.w *= o.up; o.rise += (1 - o.rise) * .02; o.a *= o.fall; const s = Math.sin(o.p) * o.a * o.rise; this.L += s * o.l; this.R += s * o.r; this.S += s * .22; if (o.a < 2e-5) o.on = 0; }
      for (let i = 0; i < this.shots.length; i++) { const o = this.shots[i]; if (o.wait > 0) { o.wait--; continue; } const s = o.go(o.n / sr) * 1.0; o.n++; this.L += s * o.l * 1.2; this.R += s * o.r * 1.2; this.S += s * o.room; if (o.n >= o.end) { this.shots.splice(i, 1); i--; } }
      // The room
      const inp = this.pre[this.pi]; this.lo += (this.S - this.lo) * .012; this.pre[this.pi] = this.S - this.lo; this.pi = (this.pi + 1) % this.pre.length; const o = this.o; let sum = 0; for (let i = 0; i < 8; i++) { const l = this.lines[i]; l.lp += (l.d[l.i] - l.lp) * .46; o[i] = l.lp * l.g; sum += o[i]; } sum *= .25; for (let i = 0; i < 8; i++) { const l = this.lines[i]; l.d[l.i] = o[i] - sum + inp * (i & 1 ? -.5 : .5); if (++l.i === l.d.length) l.i = 0; }
      let l = this.L + (o[0] + o[2] - o[5] + o[7]) * .9, r = this.R + (o[1] - o[3] + o[4] + o[6]) * .9; this.vol += (this.volTo - this.vol) * .0012; l *= this.vol; r *= this.vol;
      const d = this.dc; d[1] = l - d[0] + .9985 * d[1]; d[0] = l; l = d[1]; d[3] = r - d[2] + .9985 * d[3]; d[2] = r; r = d[3];
      // Never too loud: it looks 128 samples ahead and turns itself down in time
      const p = Math.max(Math.abs(l), Math.abs(r)), want = p > .82 ? .82 / p : 1; this.need = want < this.need ? want : this.need + (1 - this.need) * .00022; this.gain += (this.need - this.gain) * (this.need < this.gain ? .045 : .002); const a = this.ahead, i = this.ai; L[t] = a[0][i] * this.gain; R[t] = a[1][i] * this.gain; a[0][i] = l; a[1][i] = r; this.ai = (i + 1) & 127; if (p > loud) loud = p;
    }
    for (const x of [L, R]) for (let t = 0; t < n; t++) if (Math.abs(x[t]) > .9) x[t] = Math.sign(x[t]) * (.9 + .1 * Math.tanh((Math.abs(x[t]) - .9) * 10)); this.keep = loud > 1e-5 ? 0 : this.keep + n;
  }
}
globalThis.Synth = Synth;
if (typeof registerProcessor === 'function') registerProcessor('blaze-sound', class extends AudioWorkletProcessor {
  constructor() { super(); this.s = new Synth(sampleRate); this.port.onmessage = e => { for (const m of e.data) { if (m[0] === 'drum') m[2] = Math.max(0, m[2] - currentTime); this.s.hear(m); } }; }
  process(_, out) { const [l, r] = out[0]; this.s.fill(l, r ?? new Float32Array(l.length)); return true; }
});
}

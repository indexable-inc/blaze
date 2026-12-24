// A drum machine with real keys: they go down when you press them and light up when they play.
{
const c = document.querySelector('#audio canvas'), B = Blocks(c, 200, 5, .5);
if (B) {
const HOT = [1, .40, .02], ROWS = [['kick', HOT], ['snare', [1, .70, .50]], ['hat', [.10, .40, .50]], ['clap', [.88, .34, .44]], [55, [.70, .56, .92]], [82.4, [.70, .56, .92]], [659, [.50, .80, .87]], [988, [.50, .80, .87]]], N = 16, on = ROWS.map(() => Array(N).fill(0)), low = ROWS.map(() => Array(N).fill(0)), lit = ROWS.map(() => Array(N).fill(0));
[[0, [0, 4, 8, 12]], [1, [4, 12]], [2, [2, 6, 10, 14, 15]], [4, [0, 3, 8, 11]], [5, [6, 14]], [6, [2, 9]], [7, [5, 12]]].forEach(([r, s]) => s.forEach(k => { on[r][k] = 1; }));
let t = 0, at = -1, loud = false, paint = null, A = 1, S = .12, spot = null; let nextAt = 0, step = 0, coming = []; const play = (r, when = 0) => { const v = ROWS[r][0]; if (r < 4) Sound.play('drum', v, when, r === 2 ? (step % 4 === 2 ? .9 : .6) : .9); else Sound.play('drum', r < 6 ? 'bass' : 'bell', when, .9, v); };
const cell = h => { const k = Math.floor(h.x / S + N / 2), r = Math.floor(4 - h.y / S); return k >= 0 && k < N && r >= 0 && r < 8 ? [r, k] : null; }, press = h => { const q = spot = cell(h); if (!q || paint === null || on[q[0]][q[1]] === paint) return; on[q[0]][q[1]] = paint; Sound.play('strike', 'key', .42, paint ? 1.1 : .85, h.x / A); if (paint) lit[q[0]][q[1]] = .6; };
const listen = v => { loud = v; if (v) { nextAt = 0; step = Math.max(0, at + 1); coming = []; } document.querySelector('[data-do="audio.listen"]').textContent = v ? 'Mute' : 'Listen'; };
const h = Stage.hand(c, { down(h) { Sound.wake(); const q = cell(h); if (!q) return; if (!loud) listen(true); paint = on[q[0]][q[1]] ? 0 : 1; press(h); }, move(h) { press(h); c.style.cursor = cell(h) ? 'pointer' : ''; }, up() { paint = null; if (h.touch) spot = null; } }); Stage.hold(c, (x, y) => cell({ x, y })); Stage.acts['audio.listen'] = () => { Sound.wake(); listen(!loud); };
Stage.add('audio', { heard: () => loud, on, get loud() { return loud; }, turn(v) { if (!v && loud) listen(false); }, frame(dt) {
  const z = Stage.size(c, 2), dark = Stage.dark.matches; A = z.a; S = Math.min((2 * A - .22) / N, .21); // While it is heard, the clock of the sound card leads, and each step is sent ahead of time.
  if (loud && Sound.on) { const now = Sound.now, long = 15 / Stage.knobs['audio.tempo']; if (nextAt < now - .1) nextAt = now + .06; while (nextAt < now + .13) { const k = step % N, when = nextAt + (k % 2 ? long * .12 : 0); ROWS.forEach((_, r) => { if (on[r][k]) play(r, when); }); coming.push([k, when]); nextAt += long; step++; } while (coming.length && coming[0][1] <= now) { at = coming.shift()[0]; t = at; ROWS.forEach((_, r) => { if (on[r][at]) lit[r][at] = 1; }); } }
  else if (!Stage.still.matches) { t += dt * Stage.knobs['audio.tempo'] / 15; const k = Math.floor(t) % N; if (k !== at) { at = k; ROWS.forEach((_, r) => { if (on[r][k]) lit[r][k] = 1; }); } }
  B.clear(); const body = dark ? [.17, .17, .175] : [.86, .85, .82], key = dark ? [.33, .33, .34] : [.90, .89, .86]; B.add(0, 0, .035, N * S / 2 + .055, 4 * S + .055, .035, .03, 0, body);
  for (let r = 0; r < 8; r++) for (let k = 0; k < N; k++) { const o = on[r][k], down = h.down && spot && spot[0] === r && spot[1] === k, over = h.in && spot && spot[0] === r && spot[1] === k; low[r][k] += ((down ? 1 : o ? .42 : over ? -.12 : 0) + lit[r][k] * .3 - low[r][k]) * (1 - Math.exp(-dt * 30)); lit[r][k] *= Math.exp(-dt * 6); const w = S * .42, H = .032, col = o ? ROWS[r][1] : k === at ? key.map(v => Math.min(1, v * (dark ? 1.5 : .86))) : k % 8 < 4 ? key : key.map(v => v * .91); B.add((k + .5 - N / 2) * S, (3.5 - r) * S, .070 + H * .55 - low[r][k] * .026, w, w, H, .017, 0, col, o ? .12 + lit[r][k] * .75 : 0); }
  B.draw({ gloss: .40, floor: .02 });
} });
}
}

// The index: each tile plays by itself while it can be seen. Open one and it fills the window and is
// yours. It keeps its state when it is closed.
{
const $ = s => document.querySelector(s), play = $('#play'), word = $('#word'), score = $('#score span'), still = matchMedia('(prefers-reduced-motion: reduce)');
const keep = { get: k => { try { return JSON.parse(localStorage.getItem('blaze-play-' + k)); } catch { return null; } }, set: (k, v) => { try { localStorage.setItem('blaze-play-' + k, JSON.stringify(v)); } catch { /* private window */ } } };

// ---- Sound, only from the one that is played
let loud = false; const wake = () => Sound.wake();
window.beep = (hz, v = .2, long = .1) => { if (loud) Sound.play('note', hz, v, long); };
window.drum = what => { if (loud) Sound.play('drum', what, 0, .8); };

// ---- Tiles
const dim = h => { const n = [1, 3, 5].map(i => parseInt(h.slice(i, i + 2), 16)); return n[0] * .3 + n[1] * .59 + n[2] * .11 < 120; };
const uses = { plop: 'physics, audio', swarm: 'ecs, gpu, audio', swing: 'physics, random', overhang: 'physics, audio', sand: 'grain, random', drift: 'physics, replay', long: 'ecs, net, gpu' };
const all = GAMES.filter(g => uses[g.id]).map((g, n) => {
  const a = document.createElement('a'); a.className = 'card'; a.href = '#' + g.id; a.innerHTML = '<div class="stage"><canvas></canvas></div><div class="tell"><b></b><i></i><span></span></div>';
  a.querySelector('b').textContent = g.name; a.querySelector('i').textContent = uses[g.id]; a.querySelector('span').textContent = g.line; const canvas = a.querySelector('canvas'); canvas.setAttribute('aria-hidden', 'true'); $('#cards').append(a);
  const b = document.createElement('button'); b.textContent = g.name; b.onclick = () => go(o); $('#index').append(b);
  const o = { ...g, a, b, canvas, g: canvas.getContext('2d'), stage: a.firstChild, auto: g.make(), mine: null, seen: false, near: false, n };
  a.addEventListener('click', e => { if (e.metaKey || e.ctrlKey || e.shiftKey) return; e.preventDefault(); wake(); go(o); }); a.addEventListener('pointerenter', () => { o.near = true; }); a.addEventListener('pointerleave', () => { o.near = false; }); return o;
});
const watch = new IntersectionObserver(l => l.forEach(e => { all.find(o => o.stage === e.target).seen = e.isIntersecting; })); all.forEach(o => watch.observe(o.stage));

// ---- Opening and closing. The address says which one is open, so Back closes it.
let now = null, moving = 0, asked = false; const touchy = matchMedia('(pointer: coarse)');
const box = (c, r, round) => Object.assign(c.style, { left: r.left + 'px', top: r.top + 'px', width: r.width + 'px', height: r.height + 'px', borderRadius: round });
const full = () => ({ left: 0, top: 0, width: innerWidth, height: innerHeight });
function put(o) { // back in its tile
  o.canvas.removeAttribute('style'); o.canvas.removeAttribute('tabindex'); o.stage.append(o.canvas);
}
function open(o) {
  if (now === o) return; const from = now; if (now) put(now); now = o; clearTimeout(moving); const r = o.stage.getBoundingClientRect(), c = o.canvas;
  if (!o.mine || o.mine.over()) o.mine = o.make(); play.prepend(c); c.tabIndex = -1; document.documentElement.style.overflow = 'hidden'; play.inert = false; $('#page').inert = true;
  if (!from && !still.matches) { box(c, r, '14px'); c.getBoundingClientRect(); } play.className = 'on open' + (dim(o.mine.back) ? ' night' : ''); play.style.setProperty('--back', o.mine.back); play.setAttribute('aria-label', o.name); box(c, full(), '0');
  all.forEach(q => q.b.toggleAttribute('aria-current', q === o)); $('#again').hidden = !!o.mine.tools; hand.clear(); hint(touchy.matches ? o.touch : o.keys); c.focus({ preventScroll: true });
}
function close() {
  if (!now) return; const o = now; now = null; play.className = 'on'; score.textContent = ''; word.className = ''; $('#page').inert = false; play.inert = true; document.documentElement.style.overflow = '';
  if (still.matches) { put(o); play.className = ''; } else { box(o.canvas, o.stage.getBoundingClientRect(), '14px'); o.leaving = true; moving = setTimeout(() => { o.leaving = false; put(o); play.className = now ? play.className : ''; }, 330); } o.a.focus({ preventScroll: true });
}
const sync = () => { const o = all.find(o => '#' + o.id === location.hash); if (o) open(o); else close(); };
const go = o => { if (now === o) return; if (now) history.replaceState(history.state, '', '#' + o.id); else { asked = true; history.pushState({ asked }, '', '#' + o.id); } sync(); };
const leave = () => { if (history.state?.asked && asked) history.back(); else { history.replaceState(null, '', location.pathname + location.search); sync(); } };
addEventListener('popstate', sync); $('#close').onclick = leave;
$('#again').onclick = () => { now.mine = now.make(); hand.clear(); now.canvas.focus(); };
let quiet = 0; function hint(t) { word.className = 'on'; word.replaceChildren(Object.assign(document.createElement('span'), { textContent: t })); clearTimeout(quiet); quiet = setTimeout(() => { if (word.className === 'on') word.className = ''; }, 3200); }
addEventListener('resize', () => { if (now) box(now.canvas, full(), '0'); });

// ---- Hands
const keys = new Set(), hand = { px: 0, py: 0, down: false, hit: false, up: false, moved: false, space: false, key: 0, clear() { Object.assign(this, { down: false, hit: false, up: false, moved: false, space: false, key: 0 }); keys.clear(); } };
play.addEventListener('pointerdown', e => { if (e.target.tagName !== 'CANVAS' || e.button) return; wake(); e.target.setPointerCapture(e.pointerId); hand.px = e.clientX; hand.py = e.clientY; hand.down = hand.hit = true; });
play.addEventListener('pointermove', e => { hand.px = e.clientX; hand.py = e.clientY; if (e.pointerType === 'mouse' || hand.down) hand.moved = true; });
for (const t of ['pointerup', 'pointercancel']) play.addEventListener(t, () => { if (hand.down) { hand.down = false; hand.up = true; } });
const held = { ArrowLeft: 'left', a: 'left', ArrowRight: 'right', d: 'right', ArrowUp: 'up', w: 'up', ArrowDown: 'down', s: 'down', ' ': 'space' };
addEventListener('keydown', e => {
  if (e.metaKey || e.ctrlKey || e.altKey) return; if (!now) return;
  if (e.key === 'Escape') { leave(); return; } if (e.target.tagName === 'BUTTON') return; const k = held[e.key] ?? held[e.key.toLowerCase()]; if (k) { e.preventDefault(); wake(); keys.add(k); hand.moved = false; if (k === 'space' && !e.repeat) hand.space = true; } if (+e.key) hand.key = +e.key;
});
addEventListener('keyup', e => { const k = held[e.key] ?? held[e.key.toLowerCase()]; if (k === 'space' && keys.has(k) && now) hand.up = true; keys.delete(k); }); addEventListener('blur', () => hand.clear());

// ---- The frame
function view(o, game) {
  const c = o.canvas, w = c.clientWidth, h = c.clientHeight, d = Math.min(devicePixelRatio || 1, 2), W = Math.round(w * d), H = Math.round(h * d); if (c.width !== W || c.height !== H) { c.width = W; c.height = H; }
  const k = Math[game.fit === 'cover' ? 'max' : 'min'](w / game.view[0], h / game.view[1]); return { w, h, d, k, vw: w / k, vh: h / k };
}
function draw(o, game, v, i) { const g = o.g; g.setTransform(1, 0, 0, 1, 0, 0); g.fillStyle = game.back; g.fillRect(0, 0, o.canvas.width, o.canvas.height); g.setTransform(v.k * v.d, 0, 0, v.k * v.d, o.canvas.width / 2, o.canvas.height / 2); g.globalAlpha = 1; game.draw(g, i); }
const NONE = { x: 0, y: 0, down: false, hit: false, tap: false, up: false, moved: false, left: 0, right: 0, up_: 0, back: 0, keydown: false, space: false, key: 0 };
function mine(o, dt) {
  const m = o.mine, v = view(o, m), r = o.canvas.getBoundingClientRect(), i = { ...NONE, x: (hand.px - r.left - v.w / 2) / v.k, y: (hand.py - r.top - v.h / 2) / v.k, down: hand.down, hit: hand.hit, tap: hand.hit || hand.space, up: hand.up, moved: hand.moved, left: +keys.has('left'), right: +keys.has('right'), up_: +keys.has('up'), back: +keys.has('down'), keydown: keys.has('space'), space: hand.space, key: hand.key, vw: v.vw, vh: v.vh, demo: false };
  Object.assign(hand, { hit: false, up: false, space: false, key: 0 }); const was = m.over(); loud = true; m.step(dt, i); loud = false; draw(o, m, v, i); const s = m.score(); if (score.textContent !== String(s)) score.textContent = s;
  score.style.color = dim(m.back) ? '#fff' : '#151515'; const over = m.over(); play.classList.toggle('lost', over > .5);
  if (over && !was && typeof s === 'number') { o.best = Math.max(keep.get(o.id) ?? 0, s); o.first = s > (keep.get(o.id) ?? 0); keep.set(o.id, o.best); }
  if (over > .5) { if (word.className !== 'end') { word.className = 'end'; word.replaceChildren(Object.assign(document.createElement('em'), { textContent: s }), Object.assign(document.createElement('span'), { textContent: o.first ? 'New best' : 'Best · ' + o.best }), Object.assign(document.createElement('span'), { textContent: touchy.matches ? 'Tap to play again' : 'Click to play again' })); } if (i.tap && over > .8) { o.mine = o.make(); hand.clear(); } }
  else if (word.className === 'end') word.className = '';
}
let last = 0; const once = new WeakSet();
// A tile starts in the middle of things. If the game is lost on the way there, it starts over.
function warm(o, i) { for (let n = o.warm; n--;) { o.auto.step(.016, i); if (o.auto.over()) o.auto = o.make(); } }
function tick(ms) {
  requestAnimationFrame(tick); const dt = Math.min((ms - last) / 1000 || .016, .034); last = ms; if (document.hidden) return;
  if (now) return mine(now, dt);
  let fresh = 1; for (const o of all) {
    if (o.leaving) { const v = view(o, o.mine); draw(o, o.mine, v, { ...NONE, vw: v.vw, vh: v.vh, demo: false }); continue; } if (!o.seen) continue;
    const v = view(o, o.auto), i = { ...NONE, vw: v.vw, vh: v.vh, demo: true };
    if (!once.has(o)) { if (!fresh--) { fresh = 0; continue; } once.add(o); warm(o, i); } else if (!still.matches || o.near) o.auto.step(dt, i); if (o.auto.over() > 1.4) o.auto = o.make(); draw(o, o.auto, v, i);
  }
}
window.arcade = { all, go, leave, get now() { return now; }, hand };
document.fonts.load('100px "Blaze Mono"').catch(() => {}).finally(() => { sync(); requestAnimationFrame(tick); });
}

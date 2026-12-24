// What the language does for a program. What the compiler says here it really said: see facts.js.
{
const $ = q => document.querySelector(q), TEAL = [.10, .40, .50], HOT = [1, .40, .02], CREAM = [.90, .89, .86], still = () => Stage.still.matches, dark = () => Stage.dark.matches, tell = (el, ok, text) => { if (el.textContent === text) return; el.textContent = text; el.className = ok ? 'says yes' : 'says no'; };

// ---- An index that cannot be wrong
{
const c = $('#proof canvas'), B = Blocks(c, 80, 5, 1.7, 11), out = $('#proof .says'), N = 24, low = new Float32Array(N), lit = new Float32Array(N); let A = 1, S = .1, from = 0, to = 5, t = 1, wait = 0, last = -1, inside = false;
const x = i => (i - 11.5) * S, reach = i => (i & ~Stage.knobs['proof.mask']) === 0, fine = () => Stage.knobs['proof.mask'] < 16;
const go = i => { if (!fine() || t < 1) return; from = to; to = i & Stage.knobs['proof.mask']; t = 0; wait = .28; };
const h = Stage.hand(c, { down(h) { const i = Math.round(h.x / S + 11.5); if (i >= 0 && i < N) { inside = true; if (fine()) go(i); else Sound.play('strike', 'stone', .35, 1.2, h.x / A); } }, move(h) { c.style.cursor = 'pointer'; }, up() {} });
if (B) Stage.add('proof', { get at() { return to; }, turn(v) { if (!v) inside = false; }, frame(dt) {
  const z = Stage.size(c, 2), m = Stage.knobs['proof.mask'], ok = fine(), night = dark(); A = z.a; S = Math.min(2 * A * .97 / N, .62);
  if (m !== last) { last = m; tell(out, ok, ok ? 'The largest possible index is ' + m + '. Blaze can omit the bounds check.' : 'Index ' + m + ' is out of bounds. Use a mask of 15 or less.'); }
  if (ok) { t = Math.min(1, t + dt / .30); if (t === 1) { if ((to & m) !== to) go(to); wait -= dt; if (wait < 0 && !still()) go(Math.floor(Math.random() * N)); } }
  B.clear(); const w = S * .44, H = S * .26, key = night ? [.33, .33, .34] : CREAM;
  for (let i = 0; i < N; i++) { const r = reach(i), here = i === to && t > .96 && ok; low[i] += ((here ? 1 : 0) - low[i]) * (1 - Math.exp(-dt * 26)); lit[i] *= Math.exp(-dt * 5); if (i < 16) B.add(x(i), 0, H - low[i] * H * .7, w, S * .60, H, S * .09, 0, r ? TEAL.map((v, k) => v + (night ? .06 : 0) + lit[i] * .25) : key, lit[i] * .5); else if (r) B.add(x(i), 0, .012, w, S * .60, .012, .012, 0, HOT, .25); }
  const u = t * t * (3 - 2 * t), R = S * .30, px = ok ? x(from) + (x(to) - x(from)) * u : x(15), pz = 2 * H + R - (ok ? low[to] * H * 1.4 * (t > .9 ? 1 : 0) : 0) + Math.sin(Math.PI * t) * Math.min(.55, .16 + Math.abs(to - from) * .02) * (ok ? 1 : 0); B.add(px, 0, pz, R, R, R, R, 0, HOT);
  if (ok && t === 1 && lit[to] < .02 && wait > .2) { lit[to] = 1; if (inside || h.in) Sound.play('strike', 'wood', .34, 1.5 - to * .05, px / A); }
  B.draw({ gloss: .4, floor: .02 });
} });
}

// ---- A promise that is tested before it is believed
{
const op = $('#promise [data-set]'), all = op.dataset.set.split(' '), out = $('#promise .says'), say = () => { const n = Stage.knobs['promise.n'], a = FACTS.promise[op.textContent + n]; tell(out, a === null, a === null ? 'For every allowed x, the result is larger than x.' : 'error: ' + a); }; let was = '';
const turn = d => { op.textContent = all[(all.indexOf(op.textContent) + d + all.length) % all.length]; Sound.play('strike', 'key', .4, 1.2); say(); }; op.onclick = () => turn(1); op.onkeydown = e => { const d = { ArrowUp: 1, ArrowRight: 1, Enter: 1, ' ': 1, ArrowDown: -1, ArrowLeft: -1 }[e.key]; if (d) { e.preventDefault(); turn(d); } };
new MutationObserver(() => { const k = $('#promise pre').textContent; if (k !== was) { was = k; say(); } }).observe($('#promise pre'), { childList: true, characterData: true, subtree: true }); say();
}

// ---- A value that has to be finished
{
const lines = [...document.querySelectorAll('#finish s')], out = $('#finish .says'), code = $('#finish pre'), say = () => { const k = lines.reduce((a, l, i) => a | (l.classList.contains('gone') ? 1 << i : 0), 0), a = FACTS.finish[k]; tell(out, !a, a ? 'error: ' + a.say.split('. ')[0].replace(/\.$/, '') + '.' : 'Every path finishes the transfer exactly once.'); };
for (const l of lines) { const flip = () => { const gone = l.classList.toggle('gone'); l.ariaPressed = String(!gone); Sound.play('strike', gone ? 'wood' : 'key', .4, gone ? .8 : 1.2); say(); }; l.tabIndex = 0; l.role = 'button'; l.ariaPressed = 'true'; l.onclick = flip; l.onkeydown = e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); flip(); } }; } say();
}

// ---- Who has to act on each line of a signature
{
const lines = [...document.querySelectorAll('#signature [data-who]')], out = $('#signature .says'), code = $('#signature pre'); let k = 0; const show = i => { k = (i + lines.length) % lines.length; lines.forEach((l, j) => l.classList.toggle('on', j === k)); out.textContent = lines[k].dataset.who; };
lines.forEach((l, i) => { l.onpointerenter = l.onclick = () => show(i); }); code.onkeydown = e => { const d = { ArrowDown: 1, ArrowUp: -1 }[e.key]; if (d) { e.preventDefault(); show(k + d); } }; show(0);
}

// ---- An error is handled or passed on, and the type says which
{
const l = $('#errors s'), more = $('#errors u'), out = $('#errors .says'), say = () => { const gone = l.classList.contains('gone'); more.textContent = gone ? 'Missing | ' : ''; out.className = 'says yes'; out.textContent = gone ? 'The caller must now handle Missing as well as BadConfig.' : 'The caller only needs to handle BadConfig.'; }, flip = () => { const gone = l.classList.toggle('gone'); l.ariaPressed = String(!gone); Sound.play('strike', gone ? 'wood' : 'key', .4, gone ? .8 : 1.2); say(); };
l.tabIndex = 0; l.role = 'button'; l.ariaPressed = 'true'; l.onclick = flip; l.onkeydown = e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); flip(); } }; say();
}

// ---- A package gets what it is handed
{
const c = $('#grants canvas'), B = Blocks(c, 60, 5, .5, 11), tags = [...document.querySelectorAll('#grants .tags button')], on = [1, 0, 0, 0], at = [1, 0, 0, 0], names = ['photos', 'home', 'net', 'mic'], types = ['Dir', 'Dir', 'Net', 'Mic']; let A = 1, over = -1;
const TRIES = [['Read your photos', [0]], ['Read your home folder', [1]], ['Record audio', [3]], ['Send data online', [2]]], list = $('#grants ul'), code = $('#grants pre'), out = $('#grants .says'); for (const [t] of TRIES) { const li = document.createElement('li'); li.append(t, document.createElement('span')); list.append(li); }
const say = () => { const has = names.filter((_, i) => on[i]); code.textContent = `fn main()${has.length ? '\n    using ' + names.map((n, i) => on[i] ? n + ': ' + types[i] : '').filter(Boolean).join(', ') : ''}\n{\n    thumbs::make(${has.join(', ')})\n}`; Stage.ink(code); TRIES.forEach(([, need], i) => { const ok = need.every(k => on[k]); list.children[i].className = ok ? '' : 'cut'; list.children[i].lastChild.textContent = ok ? 'allowed' : 'blocked'; }); tags.forEach((b, i) => { b.ariaPressed = String(!!on[i]); });
  const bad = on[2] && (on[1] || on[3]), much = on[1] || on[2] || on[3]; tell(out, !bad, !on[0] ? 'Enable Photos to make thumbnails.' : bad ? on[1] ? 'The package could upload files from your home folder.' : 'The package could stream microphone audio.' : much ? 'Only Photos is necessary. Try switching the other permissions off.' : 'The package can make thumbnails. All three extra requests are blocked.'); };
const flip = i => { on[i] ^= 1; Sound.play('strike', 'key', .75, on[i] ? 1.5 : 1.8, (i - 1.5) / 2); Sound.play('strike', 'wood', .3, on[i] ? .9 : 1.1, (i - 1.5) / 2, .03); say(); }; tags.forEach((b, i) => { b.onclick = () => flip(i); });
const cell = h => { const i = Math.floor(h.x / (A / 2) + 2); return i >= 0 && i < 4 && Math.abs(h.x - (i - 1.5) * A / 2) < .75 && Math.abs(h.y) < .5 ? i : -1; }; Stage.hand(c, { down(h) { const i = cell(h); if (i >= 0) flip(i); }, move(h) { over = cell(h); c.style.cursor = over >= 0 ? 'pointer' : ''; }, up() {} });
if (B) Stage.add('grants', { on, flip, frame(dt) { const z = Stage.size(c, 2), night = dark(), s = Math.min(1, A / 2 / 1.5); A = z.a; B.clear();
  for (let i = 0; i < 4; i++) { at[i] += (on[i] - at[i]) * (still() ? 1 : 1 - Math.exp(-dt * 20)); const x = (i - 1.5) * A / 2, hot = i && at[i] > .5, body = night ? [.20, .20, .205] : [.84, .83, .80], fill = hot ? HOT : TEAL, m = at[i]; const frame = night ? [.27, .27, .275] : CREAM, W = .66 * s, T = .40 * s, e = .075 * s; for (const d of [-1, 1]) { B.add(x, d * (T - e), .12 * s, W, e, .12 * s, .05 * s, 0, frame); B.add(x + d * (W - e), 0, .12 * s, e, T, .12 * s, .05 * s, 0, frame); } B.add(x, 0, .02 * s, W - e, T - e, .02 * s, .01, 0, body.map((v, k) => v * .72 * (1 - m) + fill[k] * m)); B.add(x + (m * 2 - 1) * .27 * s, 0, .15 * s, .29 * s, .29 * s, .12 * s, .10 * s, 0, night ? [.72, .72, .71] : [.96, .95, .93]); for (const d of [-1, 0, 1]) B.add(x + ((m * 2 - 1) * .27 + d * .07) * s, 0, .268 * s, .014 * s, .15 * s, .012 * s, .01 * s, 0, night ? [.50, .50, .50] : [.78, .77, .74]); }
  B.draw({ gloss: .5, floor: .02 }); } }); say();
}

// ---- From saving the file to the answer. These numbers are examples: put the measured ones here.
{
const RACE = [['Incremental build', .1, 1.0], ['Full build', 1.0, 1.0]], PACE = 1.5, c = $('#speed canvas'), B = Blocks(c, 120, 5, .5, 14), says = [...document.querySelectorAll('#speed .lane span')]; let t = -1, A = 1, rang = [0, 0], seen = false; const over = () => t > (RACE[1][1] + RACE[1][2]) * PACE + .2, again = () => { t = 0; rang = [0, 0]; }; Stage.acts['speed.again'] = again; Stage.hand(c, { down() { if (over()) again(); }, move() {}, up() {} });
if (B) Stage.add('speed', { turn(v) { seen = v; if (!v) t = -1; }, frame(dt) { const z = Stage.size(c, 2), night = dark(); A = z.a; if (t < 0 && Stage.close(c) > .6) { again(); if (still()) t = 99; } if (t >= 0) t += dt; B.clear();
  RACE.forEach(([, build, run], k) => { const y = k ? -.62 : .36, R = .13, x0 = -A + .30, x1 = A - .30, s = Math.max(0, t) / PACE, going = Math.max(0, Math.min(1, (s - build) / run)), board = night ? [.24, .24, .245] : CREAM; B.add(0, y, .03, A - .06, .23, .03, .03, 0, board); B.add(0, y, .062, A - .16, .055, .004, .004, 0, night ? [.13, .13, .135] : [.70, .69, .66]);
    const g = s < build ? 0 : Math.min(1, (s - build) * 9); B.add(x0 + .24, y, .15 - g * .16, .022, .20, .13, .02, 0, k ? [.45, .45, .45] : TEAL); for (let i = 0; i < 8; i++) if (s / build > i / 8 && s < build + .12) B.add(x0 - .12, y, .08 + i * .03, .05, .10, .013, .01, 0, k ? [.45, .45, .45] : TEAL);
    if (!rang[k] && s > build && t < 90) { rang[k] = 1; Sound.play('strike', 'wood', .5, 1, -.8); } if (rang[k] === 1 && going === 1) { rang[k] = 2; Sound.play('strike', 'metal', k ? .10 : .22, k ? .8 : .5, .8); } B.add(x0 + (x1 - x0) * going, y, .06 + R, R, R, R, R, 0, k ? (night ? [.6, .6, .6] : [.42, .42, .42]) : HOT); B.add(x1 + .17, y, .13, .02, .20, .13, .02, 0, k ? [.45, .45, .45] : TEAL);
    says[k].textContent = s < build ? 'building' : going < 1 ? 'running' : (build + run).toFixed(1) + ' s'; }); B.draw({ gloss: .5, floor: .02 }); } });
}

// ---- A project that answers questions
{
const F = ['name', 'lines', 'functions', 'tests', 'unsafe'], DATA = ROWS.map(r => Object.fromEntries(F.map((f, i) => [f, r[i]]))), box = $('#ask input'), out = $('#answer'), kept = {}, past = []; let n = 0, back = 0;
const near = (w, all) => { let best = null, least = 3; for (const a of all) { const d = Array.from({ length: a.length + 1 }, (_, i) => i); for (let i = 1; i <= w.length; i++) { let q = d[0]; d[0] = i; for (let j = 1; j <= a.length; j++) { const v = Math.min(d[j] + 1, d[j - 1] + 1, q + (w[i - 1] !== a[j - 1])); q = d[j]; d[j] = v; } } if (d[a.length] < least) { least = d[a.length]; best = a; } } return best; };
class Wrong extends Error { constructor(text, at, long, fix) { super(text); this.at = at; this.long = long; this.fix = fix; } }
const TEXT = { contains: (a, b) => a.includes(b), starts_with: (a, b) => a.startsWith(b), ends_with: (a, b) => a.endsWith(b), len: a => a.length }, STEPS = ['where', 'sort', 'take', 'count', 'sum'];
function read(src) { // the words, then the steps. Nothing that is typed here is run by the browser.
  const w = []; for (const m of src.matchAll(/\s*(?:("(?:[^"])*")|(\d+(?:\.\d+)?)([kM]?)|([A-Za-z_]\w*)|(&&|\|\||==|!=|<=|>=|[-+*\/<>!().,])|(\S))/g)) { const at = m.index + m[0].length - m[0].trimStart().length; if (m[6]) throw new Wrong(`${m[6]} is not valid in a query`, at, 1); w.push(m[1] ? { s: m[1].slice(1, -1), at } : m[2] ? { n: m[2] * ({ k: 1e3, M: 1e6 }[m[3]] ?? 1), at } : m[4] ? { id: m[4], at } : { op: m[5], at }); }
  let i = 0; const end = { op: 'the end', at: src.length }, now = () => w[i] ?? end, is = o => now().op === o && !!w[i], want = o => { if (!is(o)) throw new Wrong(`expected ${o}`, now().at, 1, now() === end && o === ')' ? [src.length, 0, ')'] : null); return w[i++]; }, name = (all, what) => { const t = now(); if (!t.id || !all.includes(t.id)) { const b = t.id && near(t.id, all); throw new Wrong(t.id ? `no ${what} \`${t.id}\`` : `expected a ${what}`, t.at, t.id?.length ?? 1, b ? [t.at, t.id.length, b] : null); } i++; return t.id; };
  const RANK = { '||': 1, '&&': 2, '==': 3, '!=': 3, '<': 3, '<=': 3, '>': 3, '>=': 3, '+': 4, '-': 4, '*': 5, '/': 5 }, DO = { '||': (a, b) => a || b, '&&': (a, b) => a && b, '==': (a, b) => a === b, '!=': (a, b) => a !== b, '<': (a, b) => a < b, '<=': (a, b) => a <= b, '>': (a, b) => a > b, '>=': (a, b) => a >= b, '+': (a, b) => a + b, '-': (a, b) => a - b, '*': (a, b) => a * b, '/': (a, b) => a / b }, used = new Set();
  const one = () => { const t = now(); let f, kind; if (is('!')) { i++; const a = one(); return { kind: 'bool', f: r => !a.f(r) }; } if (is('-')) { i++; const a = one(); if (a.kind !== 'number') throw new Wrong('use a minus sign before a number', t.at, 1); return { kind: 'number', f: r => -a.f(r) }; } if (is('(')) { i++; const a = any(0); want(')'); return a; } if (t.n !== undefined) { i++; return { kind: 'number', f: () => t.n }; } if (t.s !== undefined) { i++; f = () => t.s; kind = 'text'; } else if (is('.')) { i++; const k = name(F, 'field'); used.add(k); f = r => r[k]; kind = k === 'name' ? 'text' : 'number'; } else throw new Wrong(t === end ? 'expected a value or field at the end' : 'expected a field, such as .lines', t.at, t.id?.length ?? 1, F.includes(t.id) ? [t.at, 0, '.'] : null);
    while (is('.')) { i++; if (kind !== 'text') throw new Wrong('only text fields support these methods', now().at, 1); const k = name(Object.keys(TEXT), 'method'), g = f; want('('); let b = null; if (k !== 'len') b = any(0); want(')'); f = r => TEXT[k](g(r), b?.f(r)); kind = k === 'len' ? 'number' : 'bool'; } return { f, kind }; };
  const any = least => { let a = one(); while (RANK[now().op] > least) { const o = w[i++], b = any(RANK[o.op]), k = RANK[o.op], need = k < 3 ? 'bool' : k > 3 ? 'number' : a.kind, l = a; if (a.kind !== need || b.kind !== need) throw new Wrong(k < 3 ? `${o.op} joins two conditions` : `cannot apply ${o.op} to ${a.kind} and ${b.kind}`, o.at, o.op.length); a = { kind: k > 3 ? 'number' : 'bool', f: r => DO[o.op](l.f(r), b.f(r)) }; } return a; };
  const from = name(['packages', ...Object.keys(kept)], 'table'); let rows = from === 'packages' ? DATA : kept[from], left = rows; if (!Array.isArray(rows)) throw new Wrong(`${from} is a number`, 0, from.length);
  while (w[i]) { if (!Array.isArray(left)) throw new Wrong('the previous step returned a number. Apply row operations before count or sum', now().at, 1); want('.'); const at = now().at, k = name(STEPS, 'step'); want('('); if (k === 'count') left = left.length; else { const a = any(0); if (k === 'where') { if (a.kind !== 'bool') throw new Wrong('where needs a condition, such as .tests > 10', at, 5); left = left.filter(a.f); } else if (k === 'sort') left = [...left].sort((p, q) => { const u = a.f(p), v = a.f(q); return u < v ? -1 : u > v ? 1 : 0; }); else if (a.kind !== 'number') throw new Wrong(`${k} needs a number`, at, k.length); else if (k === 'take') left = left.slice(0, Math.max(0, a.f({}) || 0)); else left = left.reduce((s, r) => s + a.f(r), 0); } want(')'); }
  return { value: left, used };
}
const add = (el, tag, text, cls) => { const x = document.createElement(tag); x.textContent = text; if (cls) x.className = cls; el.append(x); return x; }, num = v => typeof v === 'number' ? Math.round(v).toLocaleString('en-US').replaceAll(',', '\u2009') : v;
function run(loud = true) { const src = box.value.trim(); Stage.prompt(); if (!src) return; out.textContent = ''; try { const { value } = read(src), r = 'r' + ++n; kept[r] = value; past.push(src); back = past.length; if (loud) Sound.play('strike', 'key', .5, 1.4);
    if (!Array.isArray(value)) { const p = add(out, 'p', '', 'one'); add(p, 'i', r + '  '); p.append(num(value)); return; } const t = add(out, 'table', ''), h = add(add(t, 'thead', ''), 'tr', ''); F.forEach(f => add(h, 'th', f)); const b = add(t, 'tbody', ''); value.slice(0, 7).forEach(o => { const tr = add(b, 'tr', ''); F.forEach(f => add(tr, 'td', num(o[f]))); }); const p = add(out, 'p', '', 'one'); add(p, 'i', r + (value.length > 7 ? `  and ${value.length - 7} more. ` : value.length ? '  ' : '  no rows. ')); const go = add(p, 'button', `Count rows in ${r}`); go.onclick = () => { box.value = r + '.count()'; box.focus(); box.setSelectionRange(3, r.length + 8); run(); };
  } catch (e) { if (!(e instanceof Wrong)) throw e; if (loud) Sound.play('strike', 'wood', .5, .7); const p = add(out, 'p', 'error: ' + e.message + '. ', 'says no'); if (e.fix) { const [at, long, put] = e.fix, next = src.slice(0, at) + put + src.slice(at + long), b = add(p, 'button', long ? `Use \`${put}\`` : `Add \`${put}\``); b.onclick = () => { box.value = next; run(); box.focus(); }; } } }
$('#ask form').onsubmit = e => { e.preventDefault(); run(); }; box.onkeydown = e => { const d = { ArrowUp: -1, ArrowDown: 1 }[e.key]; if (!d || !past.length) return; e.preventDefault(); back = Math.max(0, Math.min(past.length, back + d)); box.value = past[back] ?? ''; Stage.prompt(); }; for (const b of document.querySelectorAll('#ask .tries button')) b.onclick = () => { box.value = b.textContent; run(); }; run(false); window.askRows = s => { try { const v = read(s).value; return Array.isArray(v) ? v.map(r => r.name) : v; } catch (e) { return e.message + (e.fix ? ' -> ' + e.fix[2] : ''); } };
}
}

// What every live package on the page shares: when it runs, its pointer, its numbers, its GPU.
{
const still = matchMedia('(prefers-reduced-motion: reduce)'), dark = matchMedia('(prefers-color-scheme: dark)'), all = [], knobs = {}, acts = {};
const watch = new IntersectionObserver(l => l.forEach(e => { const o = all.find(o => o.el === e.target); if (o.seen !== e.isIntersecting) { o.seen = e.isIntersecting; o.turn?.(o.seen); } }), { rootMargin: '40px' });
let last = 0, quiet = false; function tick(ms) { requestAnimationFrame(tick); const dt = Math.min((ms - last) / 1000 || .016, .034); last = ms; if (document.hidden) return; if (window.arcade?.now) { if (!quiet) { quiet = true; Sound.hush(); } return; } quiet = false; for (const o of all) if (o.seen && o.frame) { Sound.through(o.heard?.() ? 1 : o === pressed ? 1 : Math.max(0, Math.min(1, 5 - (ms - (o.touched ?? -1e9)) / 1000))); o.frame(dt, ms / 1000); } Sound.through(1); }
// Nothing is heard until it is pressed, and it is quiet again five seconds after it is let go.
let pressed = null; const mine = e => all.find(o => o.el.closest('section')?.contains(e.target)), rest = () => { if (pressed) pressed.touched = performance.now(); pressed = null; };
addEventListener('pointerdown', e => { rest(); pressed = mine(e) ?? null; }, true); for (const k of ['pointerup', 'pointercancel', 'blur']) addEventListener(k, rest, true); addEventListener('keydown', e => { const o = mine(e); if (o) o.touched = performance.now(); }, true);
requestAnimationFrame(tick);
// A pointer over a stage, from -1 to 1 across its height; y goes up.
function hand(el, on = {}) {
  const h = { x: 0, y: 0, dx: 0, dy: 0, in: false, down: false }; const at = e => { const r = el.getBoundingClientRect(), x = (e.clientX - r.left - r.width / 2) / (r.height / 2), y = -(e.clientY - r.top - r.height / 2) / (r.height / 2); h.dx = x - h.x; h.dy = y - h.y; h.x = x; h.y = y; };
  el.addEventListener('pointerdown', e => { if (e.button) return; at(e); h.in = h.down = true; h.touch = e.pointerType !== 'mouse'; el.setPointerCapture(e.pointerId); on.down?.(h, e); });
  el.addEventListener('pointermove', e => { const was = h.in; at(e); h.in = true; if (!was) h.dx = h.dy = 0; on.move?.(h, e); });
  const up = e => { if (h.down) { h.down = false; on.up?.(h, e); } if (e.pointerType !== 'mouse') h.in = false; }; el.addEventListener('pointerup', up); el.addEventListener('pointercancel', up); el.addEventListener('pointerleave', () => { h.in = h.down && h.in; }); return h;
}
// On a phone a finger that lands on a thing moves it, and anywhere else it scrolls the page.
const hold = (el, test) => el.addEventListener('touchstart', e => { const t = e.touches[0], r = el.getBoundingClientRect(); if (e.touches.length === 1 && test((t.clientX - r.left - r.width / 2) / (r.height / 2), -(t.clientY - r.top - r.height / 2) / (r.height / 2))) e.preventDefault(); }, { passive: false });
// Two fingers sideways on a trackpad. Up and down stays the page's, unless the swipe began sideways.
function swipe(el, go) { let last = 0, ours = false; el.addEventListener('wheel', e => { if (e.ctrlKey) return; const t = performance.now(); if (t - last > 180) ours = Math.abs(e.deltaX) > Math.abs(e.deltaY); last = t; if (!ours) return; e.preventDefault(); const k = (e.deltaMode ? 16 : 1) / (el.clientHeight / 2); go(-e.deltaX * k, e.deltaY * k, e); }, { passive: false }); }
function size(c, most = 2) { const d = Math.min(devicePixelRatio || 1, most), w = Math.max(2, Math.round(c.clientWidth * d)), h = Math.max(2, Math.round(c.clientHeight * d)), changed = c.width !== w || c.height !== h; if (changed) { c.width = w; c.height = h; } return { w, h, d, a: w / h, changed }; }

function GL(canvas, antialias = false) {
  const gl = canvas.getContext('webgl2', { alpha: true, premultipliedAlpha: true, antialias, powerPreference: 'high-performance' }); if (!gl || !gl.getExtension('EXT_color_buffer_float')) { canvas.parentNode.innerHTML = '<p>This demo needs WebGL 2 with floating-point colour buffers.</p>'; return null; } gl.getExtension('OES_texture_float_linear');
  const part = (t, src) => { const s = gl.createShader(t); gl.shaderSource(s, '#version 300 es\nprecision highp float;precision highp int;\n' + src); gl.compileShader(s); if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw Error(canvas.getAttribute('aria-label') + ': ' + gl.getShaderInfoLog(s)); return s; };
  const FULL = 'out vec2 v;void main(){v=vec2(gl_VertexID<<1&2,gl_VertexID&2);gl_Position=vec4(v*2.-1.,0,1);}', none = gl.createVertexArray();
  const G = {
    gl, prog(fs, vs = FULL) { const p = gl.createProgram(); gl.attachShader(p, part(gl.VERTEX_SHADER, vs)); gl.attachShader(p, part(gl.FRAGMENT_SHADER, fs)); gl.linkProgram(p); if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw Error(gl.getProgramInfoLog(p)); const at = {}, n = gl.getProgramParameter(p, gl.ACTIVE_UNIFORMS); for (let i = 0; i < n; i++) { const u = gl.getActiveUniform(p, i); at[u.name] = [gl.getUniformLocation(p, u.name), u.type]; } return { p, at }; },
    use(p, set = {}) { gl.useProgram(p.p); let unit = 0; for (const k in set) { const u = p.at[k]; if (!u) continue; const v = set[k]; if (u[1] === gl.SAMPLER_2D) { gl.activeTexture(gl.TEXTURE0 + unit); gl.bindTexture(gl.TEXTURE_2D, v.t); gl.uniform1i(u[0], unit++); } else if (u[1] === gl.FLOAT_MAT3) gl.uniformMatrix3fv(u[0], false, v); else if (typeof v === 'number') gl.uniform1f(u[0], v); else gl['uniform' + v.length + 'fv'](u[0], v); } },
    tex(w, h, inner, format, type, filter = gl.LINEAR) { const t = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, t); gl.texImage2D(gl.TEXTURE_2D, 0, inner, w, h, 0, format, type, null); for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, filter], [gl.TEXTURE_MAG_FILTER, filter], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE]]) gl.texParameteri(gl.TEXTURE_2D, k, v); const f = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, f); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, t, 0); return { t, f, w, h, free() { gl.deleteTexture(t); gl.deleteFramebuffer(f); } }; },
    half(w, h) { return G.tex(w, h, gl.RGBA16F, gl.RGBA, gl.HALF_FLOAT); },
    to(t) { gl.bindFramebuffer(gl.FRAMEBUFFER, t ? t.f : null); gl.viewport(0, 0, t ? t.w : canvas.width, t ? t.h : canvas.height); },
    full() { gl.bindVertexArray(none); gl.drawArrays(gl.TRIANGLES, 0, 3); },
  }; return G;
}
// How near a stage is to the middle of the window: what goes on by itself is heard from there.
const close_ = el => { const r = el.getBoundingClientRect(), d = Math.abs(r.top + r.height / 2 - innerHeight / 2) / innerHeight; return Math.max(0, Math.min(1, 1.5 - d * 2)); };
// A line of code that can be taken out and put back: it turns into a comment, and what it did stops.
function part(at, says) {
  const on = {}, tell = document.querySelector(at + ' .says'); document.querySelectorAll(at + ' [data-part]').forEach(el => { const id = el.dataset.part; on[id] = true; el.tabIndex = 0; el.setAttribute('role', 'switch'); el.setAttribute('aria-checked', 'true');
    const flip = e => { if (e.target.closest('[data-of]')) return; on[id] = !on[id]; el.setAttribute('aria-checked', on[id]); if (on[id]) el.firstChild.remove(); else el.prepend('// '); tell.textContent = on[id] ? '' : says[id]; };
    el.addEventListener('click', flip); el.addEventListener('keydown', e => { if (e.target === el && (e.key === 'Enter' || e.key === ' ')) { e.preventDefault(); flip(e); } }); }); return on;
}
window.Stage = { part, close: close_, still, dark, hand, hold, swipe, size, GL, knobs, acts, add(id, o) { o.el = document.querySelector('#' + id + ' .stage'); o.seen = false; all.push(o); watch.observe(o.el); return o; } };

// ---- A number in the code changes the thing beside it
document.querySelectorAll('pre b[data-of]').forEach(b => {
  const { of, min, max, step } = b.dataset, places = (step.split('.')[1] ?? '').length; let v = +b.textContent, from = 0, x0 = 0; Object.assign(b, { tabIndex: 0, role: 'slider', ariaLabel: of.split('.')[1], ariaValueMin: min, ariaValueMax: max });
  const set = n => { v = Math.max(+min, Math.min(+max, Math.round(n / step) * step)); b.textContent = v.toFixed(places); b.ariaValueNow = b.textContent; if (knobs[of] !== v) Sound.play('strike', 'tick', .22, 1.3 - .6 * (v - min) / (max - min)); knobs[of] = v; acts[of]?.(v); }; knobs[of] = v; b.ariaValueNow = v;
  b.addEventListener('pointerdown', e => { b.setPointerCapture(e.pointerId); from = v; x0 = e.clientX; b.classList.add('on'); }); b.addEventListener('pointermove', e => { if (b.classList.contains('on')) set(from + (e.clientX - x0) / 170 * (max - min)); }); for (const t of ['pointerup', 'pointercancel']) b.addEventListener(t, () => b.classList.remove('on'));
  b.addEventListener('keydown', e => { const d = { ArrowRight: 1, ArrowUp: 1, ArrowLeft: -1, ArrowDown: -1 }[e.key]; if (d) { e.preventDefault(); set(v + d * step); } });
});
document.querySelectorAll('[data-do]').forEach(b => b.addEventListener('click', () => acts[b.dataset.do]?.(b)));
const copy = async (b, text) => { try { await navigator.clipboard.writeText(text); b.textContent = 'Copied'; } catch { b.textContent = 'Select the text and copy it manually'; } setTimeout(() => { b.textContent = 'Copy'; }, 2500); };
document.querySelector('#take').onclick = e => copy(e.target, document.querySelector('#install pre').textContent);
document.querySelectorAll('.pack .code').forEach(c => { if (!c.querySelector('pre')) return; const b = document.createElement('button'); b.textContent = 'Copy'; b.onclick = () => copy(b, c.querySelector('pre').textContent); const other = c.querySelector('button'); if (other) other.style.marginLeft = '1.8em'; c.querySelector('pre').after(b); });

}

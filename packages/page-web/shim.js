// Browser boundary. Blaze supplies the markup, geometry, shader programs and all changes of state.
const problem = document.querySelector('#problem');
function report(error) {
  problem.hidden = false;
  problem.textContent = error.message;
  console.error(error);
}
const clock = () => performance.now() / 1000;
const decoder = new TextDecoder('utf-8', {fatal: true});
const still = matchMedia('(prefers-reduced-motion: reduce)');

function graphics(canvas, w, text) {
  const gl = canvas.getContext('webgl2', {alpha: true, antialias: true});
  if (!gl) throw Error('This view needs WebGL 2.');
  const program = gl.createProgram();
  for (const [kind, source] of [
    [gl.VERTEX_SHADER, text(w.vertex_shader(), w.vertex_length())],
    [gl.FRAGMENT_SHADER, text(w.fragment_shader(), w.fragment_length())]
  ]) {
    const shader = gl.createShader(kind);
    gl.shaderSource(shader, source);
    gl.compileShader(shader);
    if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) throw Error(gl.getShaderInfoLog(shader));
    gl.attachShader(program, shader);
    gl.deleteShader(shader);
  }
  gl.linkProgram(program);
  if (!gl.getProgramParameter(program, gl.LINK_STATUS)) throw Error(gl.getProgramInfoLog(program));
  gl.useProgram(program);
  gl.enable(gl.DEPTH_TEST);
  gl.depthFunc(gl.LEQUAL);
  gl.enable(gl.BLEND);
  gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
  gl.uniform1f(gl.getUniformLocation(program, 'scale'), w.scale());
  const aspect = gl.getUniformLocation(program, 'aspect');
  gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
  for (let i = 0; i < 3; i++) {
    gl.enableVertexAttribArray(i);
    gl.vertexAttribPointer(i, 4, gl.FLOAT, false, 48, 16 * i);
  }
  return t => {
    const handle = w.mesh(t, +still.matches);
    if (!handle) throw Error('The drawing could not allocate memory.');
    const start = w.draw(handle), n = w.vertex_count(handle);
    const pixel = Math.min(devicePixelRatio, 2);
    const width = Math.round(canvas.clientWidth * pixel), height = Math.round(canvas.clientHeight * pixel);
    if (canvas.width !== width || canvas.height !== height) {
      canvas.width = width;
      canvas.height = height;
    }
    gl.viewport(0, 0, width, height);
    gl.uniform1f(aspect, width / height);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(w.memory.buffer, start, n * 12), gl.STREAM_DRAW);
    gl.drawArrays(gl.TRIANGLES, 0, n);
  };
}

async function start() {
  const response = await fetch('page.wasm');
  if (!response.ok) throw Error('Cannot load the Blaze module (' + response.status + ').');
  const {instance} = await WebAssembly.instantiate(await response.arrayBuffer());
  const w = instance.exports;
  const text = (ptr, len) => decoder.decode(new Uint8Array(w.memory.buffer, ptr, len));
  const views = new Map();
  const watch = new IntersectionObserver(entries => {
    for (const entry of entries) {
      const view = views.get(entry.target);
      view.visible = entry.isIntersecting;
      view.dirty = true;
    }
  });
  for (const el of document.querySelectorAll('[data-view]')) {
    const id = +el.dataset.view;
    let paint;
    if (el instanceof HTMLCanvasElement) {
      try { paint = graphics(el, w, text); }
      catch (e) { el.replaceWith(document.createTextNode(e.message)); report(e); continue; }
    } else {
      let last;
      paint = t => {
        const ptr = w.view(id, t);
        if (!ptr) throw Error('The view exceeded its output buffer.');
        const markup = text(ptr, w.length());
        if (markup !== last) el.innerHTML = last = markup;
      };
    }
    const view = {paint, dirty:true, last:0, visible:false, id, fps:+el.dataset.fps};
    views.set(el, view);
    watch.observe(el);
    if (el.hasAttribute('data-pointer')) {
      for (const [name, kind] of [['pointermove',0],['pointerdown',1],['pointerup',2],['pointercancel',2]]) {
        el.addEventListener(name, e => {
          if (!e.isPrimary) return;
          if (kind === 1) el.setPointerCapture(e.pointerId);
          const r = el.getBoundingClientRect();
          w.pointer(id, kind, (e.clientX-r.left)/r.width, (e.clientY-r.top)/r.height, r.width/r.height, clock());
          view.dirty = true;
        });
      }
    }
  }
  function refresh() { for (const v of views.values()) v.dirty = true; }
  function send(el) {
    const {control, source, value} = el.dataset;
    const input = source ? document.querySelector('[data-control="'+source+'"]') : el;
    const output = el.parentNode.querySelector('output');
    if (output && el.matches('input[type=range]')) output.value = el.value;
    w.control(+control, +(value ?? input.value), clock());
    refresh();
  }
  document.addEventListener('input', e => {
    if (e.target.matches('input[type=search]')) {
      const bytes = new TextEncoder().encode(e.target.value);
      if (!bytes.length) w.search_byte(0, 256);
      bytes.forEach((byte, i) => w.search_byte(i, byte));
      refresh();
    }
    if (e.target.matches('input[data-control]')) send(e.target);
  });
  document.addEventListener('click', e => {
    const el = e.target.closest('[data-control]:not(input)');
    if (el) send(el);
  });
  document.addEventListener('keydown', e => {
    if (e.key !== 'Enter' && e.key !== ' ') return;
    if (!e.target.matches('[role=button][data-control]')) return;
    e.preventDefault();
    const {control, value} = e.target.dataset;
    send(e.target);
    requestAnimationFrame(() => document.querySelector('[data-control="'+control+'"][data-value="'+value+'"]')?.focus({preventScroll:true}));
  });
  addEventListener('resize', refresh);
  still.addEventListener('change', refresh);
  function tick(ms) {
    for (const v of views.values()) {
      if (!v.visible || (!v.dirty && (!v.fps || ms-v.last < 1000/v.fps || !w.animated(v.id, +still.matches)))) continue;
      try { v.paint(ms/1000); }
      catch (e) { report(e); v.visible = false; }
      v.last = ms;
      v.dirty = false;
    }
    requestAnimationFrame(tick);
  }
  requestAnimationFrame(tick);
}
start().catch(report);

// Browser adapter for page-hill. The caller updates the controls and supplies frame times in seconds.
export async function mountHill(root, url, report) {
  const find = selector => root.querySelector(selector);
  const canvas = find('canvas'), slope = find('.slope'), says = find('.says');
  const a = find('[data-of="hill.a"]'), b = find('[data-of="hill.b"]');
  const [first, second, mode] = root.querySelectorAll('[data-set]');
  const dark = matchMedia('(prefers-color-scheme: dark)'), still = matchMedia('(prefers-reduced-motion: reduce)');
  const response = await fetch(url);
  if (!response.ok) throw Error('Cannot load the hillside (' + response.status + ')');
  const {instance: {exports: w}} = await WebAssembly.instantiate(await response.arrayBuffer());
  const decoder = new TextDecoder();
  const text = (p, n) => decoder.decode(new Uint8Array(w.memory.buffer, p, n));
  const choice = el => +(el.dataset.choice ?? 0);
  function frame(dt, time) {
    return w.frame(dt, time, +a.getAttribute('aria-valuenow'), +b.getAttribute('aria-valuenow'),
      choice(first), choice(second), canvas.clientWidth, canvas.clientHeight, devicePixelRatio,
      +dark.matches, +still.matches, choice(mode));
  }
  function label(el, kind) {
    const ptr = w.label(kind);
    if (!ptr) throw Error('The hillside label did not fit.');
    const length = w.length();
    if (!length) return;
    const value = text(ptr, length);
    if (el.textContent !== value) el.textContent = value;
  }

  const gl = canvas.getContext('webgl2', {alpha: true, premultipliedAlpha: true, antialias: true, powerPreference: 'high-performance'});
  function bind() {
    if (gl && gl.getExtension('EXT_color_buffer_float')) return renderer(canvas, gl, w, text);
    label(says, 2);
    return null;
  }
  let paint = bind();
  canvas.addEventListener('webglcontextlost', event => { event.preventDefault(); paint = null; });
  canvas.addEventListener('webglcontextrestored', () => { paint = bind(); });
  if (paint) pointers(canvas, w);
  return (dt, time) => {
    const p = frame(dt, time);
    report?.(w.pouring());
    label(slope, 0);
    if (!paint) return;
    label(says, 1);
    paint(p);
  };
}

function renderer(canvas, gl, w, text) {
  const part = i => text(w.shader(i), w.bytes(i)), common = part(0);
  function program(id) {
    const p = gl.createProgram();
    for (const [type, source] of [[gl.VERTEX_SHADER, part(id)], [gl.FRAGMENT_SHADER, part(id + 1)]]) {
      const shader = gl.createShader(type);
      gl.shaderSource(shader, common + source);
      gl.compileShader(shader);
      if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) throw Error(gl.getShaderInfoLog(shader));
      gl.attachShader(p, shader);
      gl.deleteShader(shader);
    }
    gl.linkProgram(p);
    if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw Error(gl.getProgramInfoLog(p));
    const uniforms = ['wave', 'camera', 'clockData', 'pour'].map(name => gl.getUniformLocation(p, name));
    const start = gl.getUniformLocation(p, 'start');
    return (data, initial = false) => {
      gl.useProgram(p);
      uniforms.forEach((loc, i) => { if (loc) gl.uniform4fv(loc, data, i * 4, 4); });
      if (start) gl.uniform1i(start, +initial);
    };
  }
  const advance = program(1), shadow = program(3), surface = program(5), sides = program(7), points = program(9);
  const width = w.begin_textures();
  function target() {
    const texture = gl.createTexture(), buffer = gl.createFramebuffer();
    gl.bindTexture(gl.TEXTURE_2D, texture);
    gl.texStorage2D(gl.TEXTURE_2D, 1, gl.RGBA32F, width, width);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
    gl.bindFramebuffer(gl.FRAMEBUFFER, buffer);
    gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, texture, 0);
    if (gl.checkFramebufferStatus(gl.FRAMEBUFFER) !== gl.FRAMEBUFFER_COMPLETE) throw Error('Cannot allocate the grain texture.');
    return {texture, buffer};
  }
  let current = target(), next = target();
  return p => {
    const uniforms = new Float32Array(w.memory.buffer, p, 25);
    const [x,y,step,plane,top,walls,count,rows,initial] = uniforms.subarray(16);
    if (canvas.width !== x) canvas.width = x;
    if (canvas.height !== y) canvas.height = y;
    gl.disable(gl.BLEND);
    gl.disable(gl.DEPTH_TEST);
    gl.bindTexture(gl.TEXTURE_2D, current.texture);
    const start = performance.now(), data = w.simulate();
    if (data) {
      w.budget(performance.now() - start);
      gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, width, rows, gl.RGBA, gl.FLOAT,
        new Float32Array(w.memory.buffer, data, count * 4));
    } else {
      gl.bindFramebuffer(gl.FRAMEBUFFER, next.buffer);
      gl.viewport(0, 0, width, width);
      advance(uniforms, initial);
      gl.drawArrays(gl.TRIANGLES, 0, step);
      [current, next] = [next, current];
      gl.bindTexture(gl.TEXTURE_2D, current.texture);
    }
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    gl.viewport(0, 0, x, y);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    shadow(uniforms);
    gl.drawArrays(gl.TRIANGLES, 0, plane);
    gl.disable(gl.BLEND);
    gl.enable(gl.DEPTH_TEST);
    surface(uniforms);
    gl.drawArrays(gl.TRIANGLES, 0, top);
    sides(uniforms);
    gl.drawArrays(gl.TRIANGLES, 0, walls);
    gl.enable(gl.BLEND);
    gl.depthMask(false);
    points(uniforms);
    gl.drawArrays(gl.POINTS, 0, count);
    gl.depthMask(true);
  };
}

function pointers(canvas, w) {
  function touch(event, e) {
    const r = canvas.getBoundingClientRect();
    return w.touch(event, e.clientX, e.clientY, r.left, r.top, r.width, r.height);
  }
  canvas.addEventListener('touchstart', e => {
    if (e.touches.length === 1 && touch(0, e.touches[0])) e.preventDefault();
  }, {passive: false});
  canvas.addEventListener('pointerdown', e => {
    if (!e.isPrimary || e.button) return;
    canvas.setPointerCapture(e.pointerId);
    touch(1, e);
  });
  canvas.addEventListener('pointermove', e => {
    if (e.isPrimary) canvas.style.cursor = touch(2, e) ? 'crosshair' : 'grab';
  });
  for (const event of ['pointerup', 'pointercancel', 'lostpointercapture']) {
    canvas.addEventListener(event, e => { if (e.isPrimary) touch(3, e); });
  }
}

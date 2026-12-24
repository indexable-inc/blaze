// Browser adapter for page-hill. The caller updates the controls and supplies frame times in seconds.
export async function mountHill(root, url) {
  const find = selector => root.querySelector(selector);
  const canvas = find('canvas'), slope = find('.slope'), says = find('.says');
  const a = find('[data-of="hill.a"]'), b = find('[data-of="hill.b"]');
  const first = find('[data-set="sin cos"]'), second = find('[data-set="cos sin"]');
  const mode = find('[data-set="gpu cpu"]');
  const dark = matchMedia('(prefers-color-scheme: dark)'), still = matchMedia('(prefers-reduced-motion: reduce)');
  const response = await fetch(url);
  if (!response.ok) throw Error('Cannot load the hillside (' + response.status + ')');
  const {instance: {exports: w}} = await WebAssembly.instantiate(await response.arrayBuffer());
  const decoder = new TextDecoder();
  const text = (p, n) => decoder.decode(new Uint8Array(w.memory.buffer, p, n));
  const controls = () => [+a.textContent, +b.textContent, +(first.textContent === 'cos'), +(second.textContent === 'cos')];
  function label(el, kind, args) {
    const ptr = w.label(kind, ...args);
    if (!ptr) throw Error('The hillside label did not fit.');
    const value = text(ptr, w.length());
    if (el.textContent !== value) el.textContent = value;
  }
  label(slope, 0, controls());

  const gl = canvas.getContext('webgl2', {alpha: true, premultipliedAlpha: true, antialias: true, powerPreference: 'high-performance'});
  if (!gl || !gl.getExtension('EXT_color_buffer_float')) {
    says.textContent = 'This demo needs WebGL 2 with floating-point colour buffers.';
    return () => label(slope, 0, controls());
  }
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
  const width = w.width(), cells = w.cells();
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
  let current = target(), next = target(), initial = true;
  function touch(event, e) {
    const r = canvas.getBoundingClientRect();
    return w.touch(event, (2 * (e.clientX - r.left) - r.width) / r.height, 1 - 2 * (e.clientY - r.top) / r.height);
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

  let last = '', lastCount = -1;
  return (dt, time) => {
    const d = Math.min(devicePixelRatio || 1, 2);
    const x = Math.max(2, Math.round(canvas.clientWidth * d)), y = Math.max(2, Math.round(canvas.clientHeight * d));
    if (canvas.width !== x) canvas.width = x;
    if (canvas.height !== y) canvas.height = y;
    const args = controls(), cpu = mode.textContent === 'cpu', key = args.join() + cpu;
    if (key !== last) label(slope, 0, args);
    if (key !== last || (cpu && time - lastCount >= .5)) {
      label(says, cpu ? 2 : 1, args);
      lastCount = time;
      last = key;
    }
    const p = w.frame(dt, time % 97, ...args, x / y, d, +dark.matches, +still.matches, +cpu);
    const uniforms = new Float32Array(w.memory.buffer, p, 16);
    gl.disable(gl.BLEND);
    gl.disable(gl.DEPTH_TEST);
    gl.bindTexture(gl.TEXTURE_2D, current.texture);
    const count = cpu ? w.count() : width * width;
    if (cpu) {
      const start = performance.now(), data = w.simulate();
      w.budget(performance.now() - start);
      gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, width, count / width, gl.RGBA, gl.FLOAT,
        new Float32Array(w.memory.buffer, data, count * 4));
    } else {
      gl.bindFramebuffer(gl.FRAMEBUFFER, next.buffer);
      gl.viewport(0, 0, width, width);
      advance(uniforms, initial);
      gl.drawArrays(gl.TRIANGLES, 0, 3);
      [current, next] = [next, current];
      initial = false;
      gl.bindTexture(gl.TEXTURE_2D, current.texture);
    }
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    gl.viewport(0, 0, x, y);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    shadow(uniforms);
    gl.drawArrays(gl.TRIANGLES, 0, 6);
    gl.disable(gl.BLEND);
    gl.enable(gl.DEPTH_TEST);
    surface(uniforms);
    gl.drawArrays(gl.TRIANGLES, 0, cells * cells * 6);
    sides(uniforms);
    gl.drawArrays(gl.TRIANGLES, 0, cells * 4 * 6);
    gl.enable(gl.BLEND);
    gl.depthMask(false);
    points(uniforms);
    gl.drawArrays(gl.POINTS, 0, count);
    gl.depthMask(true);
  };
}

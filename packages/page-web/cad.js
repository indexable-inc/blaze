// The field, camera, and rotation live in page-cad. This adapter draws a
// full-screen triangle and averages samples only while the model is still.
export function cadGraphics(canvas, w, text) {
  const gl = canvas.getContext('webgl2', {alpha: true, antialias: false, premultipliedAlpha: true});
  if (!gl) throw Error('The impeller needs WebGL 2.');
  const still = matchMedia('(prefers-reduced-motion: reduce)');
  const dark = matchMedia('(prefers-color-scheme: dark)');
  function read(id, t = 0) {
    const ptr = w.view(id, t);
    if (!ptr) throw Error('The impeller could not prepare a frame.');
    return text(ptr, w.length());
  }
  function program(vertex, fragment) {
    const p = gl.createProgram();
    for (const [kind, source] of [[gl.VERTEX_SHADER, vertex], [gl.FRAGMENT_SHADER, fragment]]) {
      const shader = gl.createShader(kind);
      gl.shaderSource(shader, source);
      gl.compileShader(shader);
      if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) throw Error(gl.getShaderInfoLog(shader));
      gl.attachShader(p, shader);
      gl.deleteShader(shader);
    }
    gl.linkProgram(p);
    if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw Error(gl.getProgramInfoLog(p));
    return p;
  }

  function renderer() {
    const vertex = read(800);
    const look = program(vertex, read(801)), paste = program(vertex, read(802));
    const field = gl.getUniformLocation(look, 'model[0]');
    const resolution = gl.getUniformLocation(look, 'res');
    const night = gl.getUniformLocation(look, 'night');
    const pass = gl.getUniformLocation(look, 'passIndex');
    const fp = gl.getExtension('EXT_color_buffer_float');
    const target = gl.createFramebuffer(), color = gl.createTexture();
    gl.bindTexture(gl.TEXTURE_2D, color);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
    gl.bindFramebuffer(gl.FRAMEBUFFER, target);
    gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, color, 0);
    let width, height, previous, theme, count = 0;
    return t => {
      const dpr = Math.min(devicePixelRatio || 1, 2);
      const x = Math.max(2, Math.round(canvas.clientWidth * dpr));
      const y = Math.max(2, Math.round(canvas.clientHeight * dpr));
      if (width !== x || height !== y) {
        canvas.width = width = x;
        canvas.height = height = y;
        gl.viewport(0, 0, x, y);
        gl.bindFramebuffer(gl.FRAMEBUFFER, target);
        gl.texImage2D(gl.TEXTURE_2D, 0, fp ? gl.RGBA16F : gl.RGBA8, x, y, 0,
                      gl.RGBA, fp ? gl.HALF_FLOAT : gl.UNSIGNED_BYTE, null);
        if (gl.checkFramebufferStatus(gl.FRAMEBUFFER) !== gl.FRAMEBUFFER_COMPLETE) {
          throw Error('The browser could not allocate an impeller drawing surface.');
        }
        count = 0;
      }
      const frame = read(still.matches ? 803 : 8, t);
      if (previous !== frame || theme !== dark.matches) {
        previous = frame;
        theme = dark.matches;
        count = 0;
      }
      if (count >= 24) return;
      count++;
      gl.bindFramebuffer(gl.FRAMEBUFFER, target);
      gl.useProgram(look);
      if (count === 1) {
        gl.uniform1fv(field, JSON.parse(frame));
        gl.uniform2f(resolution, width, height);
        gl.uniform1f(night, +theme);
      }
      gl.uniform1i(pass, count);
      gl.enable(gl.BLEND);
      gl.blendColor(0, 0, 0, 1 / count);
      gl.blendFunc(gl.CONSTANT_ALPHA, gl.ONE_MINUS_CONSTANT_ALPHA);
      gl.drawArrays(gl.TRIANGLES, 0, 3);
      gl.disable(gl.BLEND);
      gl.bindFramebuffer(gl.FRAMEBUFFER, null);
      gl.useProgram(paste);
      gl.drawArrays(gl.TRIANGLES, 0, 3);
    };
  }

  let paint = renderer();
  canvas.addEventListener('webglcontextlost', event => event.preventDefault());
  canvas.addEventListener('webglcontextrestored', () => { paint = renderer(); });
  canvas.style.cursor = 'grab';
  canvas.addEventListener('pointerdown', () => { canvas.style.cursor = 'grabbing'; });
  canvas.addEventListener('lostpointercapture', () => { canvas.style.cursor = 'grab'; });
  // Let vertical scrolling and pinch zoom reach the page.
  let last = -Infinity, horizontal = false;
  canvas.addEventListener('wheel', event => {
    if (event.ctrlKey) return;
    const now = performance.now();
    if (now - last > 180) horizontal = Math.abs(event.deltaX) > Math.abs(event.deltaY);
    last = now;
    if (!horizontal) return;
    event.preventDefault();
    const r = canvas.getBoundingClientRect();
    const dx = -event.deltaX * (event.deltaMode ? 16 : 1) * 2 / r.height;
    w.pointer(8, 3, dx, (event.clientY - r.top) / r.height, 1, now / 1000);
  }, {passive: false});
  return t => { if (!gl.isContextLost()) paint(t); };
}

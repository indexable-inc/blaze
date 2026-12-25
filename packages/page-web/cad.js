// Bind page-cad's shader sources, frame commands and wheel events to WebGL 2.
export function cadGraphics(canvas, w, text, patch, invalidate) {
  const gl = canvas.getContext('webgl2', {alpha: true, antialias: false, premultipliedAlpha: true});
  const still = matchMedia('(prefers-reduced-motion: reduce)');
  const dark = matchMedia('(prefers-color-scheme: dark)');
  function read(ptr) {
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
    const vertex = read(w.view(800));
    const look = program(vertex, read(w.view(801))), paste = program(vertex, read(w.view(802)));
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
    let fresh = true;
    return t => {
      const source = read(w.cad_frame(t, canvas.clientWidth, canvas.clientHeight, devicePixelRatio,
                                      +dark.matches, +still.matches, +fresh));
      if (!source) return;
      const frame = JSON.parse(source);
      if (frame.size) {
        const [x, y] = frame.size;
        canvas.width = x;
        canvas.height = y;
        gl.viewport(0, 0, x, y);
        gl.bindFramebuffer(gl.FRAMEBUFFER, target);
        gl.texImage2D(gl.TEXTURE_2D, 0, fp ? gl.RGBA16F : gl.RGBA8, x, y, 0,
                      gl.RGBA, fp ? gl.HALF_FLOAT : gl.UNSIGNED_BYTE, null);
        if (gl.checkFramebufferStatus(gl.FRAMEBUFFER) !== gl.FRAMEBUFFER_COMPLETE) {
          paint = null;
          return;
        }
        fresh = false;
      }
      gl.bindFramebuffer(gl.FRAMEBUFFER, target);
      gl.useProgram(look);
      if (frame.model) {
        gl.uniform1fv(field, frame.model);
        gl.uniform2f(resolution, canvas.width, canvas.height);
        gl.uniform1f(night, frame.night);
      }
      gl.uniform1i(pass, frame.pass);
      gl.enable(gl.BLEND);
      gl.blendColor(0, 0, 0, frame.weight);
      gl.blendFunc(gl.CONSTANT_ALPHA, gl.ONE_MINUS_CONSTANT_ALPHA);
      gl.drawArrays(gl.TRIANGLES, 0, 3);
      gl.disable(gl.BLEND);
      gl.bindFramebuffer(gl.FRAMEBUFFER, null);
      gl.useProgram(paste);
      gl.drawArrays(gl.TRIANGLES, 0, 3);
    };
  }

  let paint, overlay;
  function restore() {
    try { paint = gl && renderer(); }
    catch (error) { console.warn(error); paint = null; }
    invalidate();
  }
  canvas.addEventListener('webglcontextlost', event => {
    event.preventDefault();
    paint = null;
    invalidate();
  });
  canvas.addEventListener('webglcontextrestored', restore);
  restore();
  canvas.addEventListener('wheel', event => {
    const r = canvas.getBoundingClientRect();
    if (w.cad_wheel(performance.now(), event.deltaX, event.deltaY, event.deltaMode,
                    +event.ctrlKey, event.clientY - r.top, r.height)) event.preventDefault();
  }, {passive: false});
  return t => {
    if (paint && !gl.isContextLost()) {
      paint(t);
      if (paint) {
        overlay?.remove();
        overlay = null;
        return;
      }
    }
    const source = read(w.cad_picture(t, +still.matches));
    if (!source) return;
    if (!overlay) {
      overlay = document.createElement('span');
      overlay.style.display = 'contents';
      canvas.after(overlay);
    }
    patch(source, overlay);
  };
}

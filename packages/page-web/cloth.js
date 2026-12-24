// WebGL 2 adapter. Blaze owns the mesh, projection, lighting and interaction.
export function graphics(canvas, w, text) {
  const box = canvas.parentElement, still = matchMedia('(prefers-reduced-motion: reduce)');
  const dark = matchMedia('(prefers-color-scheme: dark)');
  const gl = canvas.getContext('webgl2', {alpha:true, antialias:true, powerPreference:'high-performance'});
  if (!gl) throw Error('This view needs WebGL 2.');
  const format = gl.getExtension('EXT_color_buffer_float') ? gl.RGBA16F : gl.RGBA8;
  const program = gl.createProgram();
  for (const [type, source] of [
    [gl.VERTEX_SHADER, text(w.vertex_shader(), w.vertex_length())],
    [gl.FRAGMENT_SHADER, text(w.fragment_shader(), w.fragment_length())]
  ]) {
    const shader = gl.createShader(type);
    gl.shaderSource(shader, source);
    gl.compileShader(shader);
    if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) throw Error(gl.getShaderInfoLog(shader));
    gl.attachShader(program, shader);
    gl.deleteShader(shader);
  }
  gl.linkProgram(program);
  if (!gl.getProgramParameter(program, gl.LINK_STATUS)) throw Error(gl.getProgramInfoLog(program));
  gl.useProgram(program);
  gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
  for (let i = 0; i < 3; i++) {
    gl.enableVertexAttribArray(i);
    gl.vertexAttribPointer(i, 4, gl.FLOAT, false, 48, 16*i);
  }
  const uniform = name => gl.getUniformLocation(program, name);
  const phase = uniform('phase'), by = uniform('by'), at = uniform('at'), night = uniform('night');
  gl.uniform1i(uniform('soft'), 1);
  gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
  gl.depthFunc(gl.LEQUAL);

  function target(width, height) {
    const texture = gl.createTexture(), fb = gl.createFramebuffer();
    gl.bindTexture(gl.TEXTURE_2D, texture);
    gl.texStorage2D(gl.TEXTURE_2D, 1, format, width, height);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
    gl.bindFramebuffer(gl.FRAMEBUFFER, fb);
    gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, texture, 0);
    if (gl.checkFramebufferStatus(gl.FRAMEBUFFER) !== gl.FRAMEBUFFER_COMPLETE) throw Error('WebGL could not create a shadow buffer.');
    return {texture, fb, width, height};
  }

  function pass(id, dst, src, count, second = src) {
    gl.bindFramebuffer(gl.FRAMEBUFFER, dst?.fb ?? null);
    gl.viewport(0, 0, dst?.width ?? canvas.width, dst?.height ?? canvas.height);
    gl.activeTexture(gl.TEXTURE1);
    gl.bindTexture(gl.TEXTURE_2D, second.texture);
    gl.activeTexture(gl.TEXTURE0);
    gl.bindTexture(gl.TEXTURE_2D, src.texture);
    gl.uniform1i(phase,id);
    if (id === 0 || id === 5) gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.drawArrays(gl.TRIANGLES,0,count);
  }

  let buffers = [], last = 0;
  return t => {
    const width = box.clientWidth, height = box.clientHeight;
    if (!width || !height) return;
    const h = w.mesh(t, +still.matches, +(Math.min(innerWidth, screen.width) < 700));
    if (!h) throw Error('The drawing could not allocate memory.');
    const m = Math.round(w.room(h,t-last,width/height)*height);
    last = t;
    const x = width + m*2, y = height + m*2;
    const d = Math.min(devicePixelRatio, 2, Math.sqrt(5500000 / (x*y)));
    const pixelX = Math.round(x*d), pixelY = Math.round(y*d);
    if (!buffers.length || canvas.width !== pixelX || canvas.height !== pixelY ||
        canvas.clientWidth !== x || canvas.clientHeight !== y) {
      canvas.style.cssText = `position:absolute;pointer-events:none;max-width:none;left:${-m}px;top:${-m}px;width:${x}px;height:${y}px`;
      canvas.width = pixelX;
      canvas.height = pixelY;
      for (const {texture,fb} of buffers) { gl.deleteTexture(texture); gl.deleteFramebuffer(fb); }
      const k = Math.min(1, 1500 / Math.max(x,y));
      const a = Math.max(2,Math.round(x*k)), b = Math.max(2,Math.round(y*k));
      buffers = [target(a,b),target(a>>1,b>>1),target(a>>1,b>>1),target(a>>1,b>>1)];
    }
    const start = w.draw(h), n = w.vertex_count(h);
    gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(w.memory.buffer,start,n*12), gl.STREAM_DRAW);
    gl.uniform2f(at, w.scale()*height/x, w.scale()*height/y);
    gl.uniform1f(night,+dark.matches);
    const [up,tmp,sharp,soft] = buffers;
    gl.disable(gl.DEPTH_TEST);
    gl.enable(gl.BLEND);
    gl.blendEquation(gl.MAX);
    pass(0,up,tmp,w.triangle_count(h)*3);
    gl.blendEquation(gl.FUNC_ADD);
    gl.disable(gl.BLEND);
    const k = height/592 * (tmp.width/(x/2));
    for (const [id,src,dst,dx,dy] of [[1,up,tmp,.55,0],[2,tmp,sharp,0,.55],[3,sharp,tmp,2,0],[4,tmp,soft,0,2]]) {
      gl.uniform2f(by,dx*k/dst.width,dy*k/dst.height);
      pass(id,dst,src,3);
    }
    pass(5,null,sharp,3,soft);
    gl.enable(gl.DEPTH_TEST);
    gl.enable(gl.BLEND);
    pass(6,null,up,n);
  };
}

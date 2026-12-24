// Browser binding for the render graph returned by Blaze. Programs, targets, pass order,
// geometry, uniforms and which textures to carry across frames all come from the module.
export function ocean(canvas, wasm, text, patch, invalidate) {
  const gl = canvas.getContext('webgl2', {antialias:true, powerPreference:'high-performance'});
  if (!gl || !gl.getExtension('EXT_color_buffer_float')) throw Error('This view requires WebGL 2 and floating-point targets.');
  gl.getExtension('OES_texture_float_linear');
  const anisotropy = gl.getExtension('EXT_texture_filter_anisotropic');
  const decoder = new TextDecoder('utf-8', {fatal:true});
  const night = matchMedia('(prefers-color-scheme: dark)');
  const still = matchMedia('(prefers-reduced-motion: reduce)');
  // A scroll can change the camera's viewport position without crossing an
  // intersection boundary. A paused scene has no other frame scheduled.
  addEventListener('scroll', () => { if (still.matches) invalidate(); }, {passive:true});
  let mouse = 0;
  canvas.addEventListener('pointermove', e => {
    const rect = canvas.getBoundingClientRect();
    mouse = (e.clientX - rect.left - rect.width/2) * 2 / rect.height;
  });
  const packet = t => {
    const rect = canvas.getBoundingClientRect();
    const scroll = (2*rect.top + rect.height - innerHeight) / innerHeight;
    const flags = +night.matches | (+still.matches << 1);
    const ptr = wasm.sea(t,canvas.width,canvas.height,flags,scroll,mouse,Number(canvas.dataset.camera || 0));
    if (!ptr) throw Error('Render packet does not fit in the frame.');
    return JSON.parse(decoder.decode(new Uint8Array(wasm.memory.buffer,ptr,wasm.length())));
  };
  const graph = packet(-1);
  const programs = {}, targets = {}, meshes = {};
  function shader(type, source) {
    const handle = gl.createShader(type);
    const body = source.split(' ').map(key => graph.sources[key]).join('\n');
    gl.shaderSource(handle, '#version 300 es\nprecision highp float;precision highp int;\n'+body);
    gl.compileShader(handle);
    if (!gl.getShaderParameter(handle,gl.COMPILE_STATUS)) throw Error(source+' '+gl.getShaderInfoLog(handle));
    return handle;
  }
  for (const [name, [vs,fs]] of Object.entries(graph.programs)) {
    const p = gl.createProgram();
    for (const [type,source] of [[gl.VERTEX_SHADER,vs],[gl.FRAGMENT_SHADER,fs]]) {
      const s = shader(type, source);
      gl.attachShader(p,s);
      gl.deleteShader(s);
    }
    gl.linkProgram(p);
    if (!gl.getProgramParameter(p,gl.LINK_STATUS)) throw Error(name+' '+gl.getProgramInfoLog(p));
    const bindings = [];
    for (let i=0;i<gl.getProgramParameter(p,gl.ACTIVE_UNIFORMS);i++) {
      const u = gl.getActiveUniform(p,i);
      bindings.push([u.name.replace(/\[0\]$/, ''),gl.getUniformLocation(p,u.name),u.type,u.size]);
    }
    programs[name] = {p,bindings};
  }

  function texture(name,w,h,format,flags) {
    const depth = format==='DEPTH_COMPONENT24', array = format==='ARRAY';
    const target = array ? gl.TEXTURE_2D_ARRAY : gl.TEXTURE_2D;
    const tiled = array || flags==='repeat', mips = tiled || flags==='horizon';
    const filter = format==='RGBA32F' ? gl.NEAREST : gl.LINEAR;
    const tex = gl.createTexture();
    gl.bindTexture(target,tex);
    const levels = mips ? 1 + Math.floor(Math.log2(Math.max(w,h))) : 1;
    if (array) gl.texStorage3D(target,levels,gl.RGBA16F,w,h,3);
    else gl.texStorage2D(target,levels,gl[format],w,h);
    gl.texParameteri(target,gl.TEXTURE_MIN_FILTER,mips ? gl.LINEAR_MIPMAP_LINEAR : filter);
    gl.texParameteri(target,gl.TEXTURE_MAG_FILTER,filter);
    gl.texParameteri(target,gl.TEXTURE_WRAP_S,mips ? gl.REPEAT : gl.CLAMP_TO_EDGE);
    gl.texParameteri(target,gl.TEXTURE_WRAP_T,tiled ? gl.REPEAT : gl.CLAMP_TO_EDGE);
    if (depth) gl.texParameteri(target,gl.TEXTURE_COMPARE_MODE,gl.COMPARE_REF_TO_TEXTURE);
    if (tiled && anisotropy) gl.texParameterf(target,anisotropy.TEXTURE_MAX_ANISOTROPY_EXT,8);
    return targets[name] = {tex,target,w,h};
  }
  function allocate([name,x,y,format,other,flags]) {
    const resize = flags==='depth' || flags==='resize';
    const w = resize ? Math.max(32,Math.floor(canvas.width/x)) : x;
    const h = resize ? Math.max(32,Math.floor(canvas.height/y)) : y;
    const old = targets[name];
    if (old && (!resize || old.w===w && old.h===h)) return;
    if (old) {
      gl.deleteTexture(old.tex);
      gl.deleteFramebuffer(old.frame);
      if (old.depth) gl.deleteRenderbuffer(old.depth);
    }
    const a = texture(name,w,h,format,flags);
    const b = other && texture(other,w,h,format,flags);
    a.frame = gl.createFramebuffer();
    gl.bindFramebuffer(gl.FRAMEBUFFER,a.frame);
    if (format==='DEPTH_COMPONENT24') {
      gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,a.target,a.tex,0);
      gl.drawBuffers([gl.NONE]);
      gl.readBuffer(gl.NONE);
    } else if (format==='ARRAY') {
      for (let layer=0;layer<3;layer++) {
        gl.framebufferTextureLayer(gl.FRAMEBUFFER,gl.COLOR_ATTACHMENT0,a.tex,0,layer);
        gl.clearBufferfv(gl.COLOR,0,[0,0,0,1]);
      }
    } else {
      gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.COLOR_ATTACHMENT0,a.target,a.tex,0);
      if (b) {
        gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.COLOR_ATTACHMENT1,b.target,b.tex,0);
        gl.drawBuffers([gl.COLOR_ATTACHMENT0,gl.COLOR_ATTACHMENT1]);
      }
    }
    if (flags==='depth') {
      a.depth = gl.createRenderbuffer();
      gl.bindRenderbuffer(gl.RENDERBUFFER,a.depth);
      gl.renderbufferStorage(gl.RENDERBUFFER,gl.DEPTH_COMPONENT24,w,h);
      gl.framebufferRenderbuffer(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.RENDERBUFFER,a.depth);
    }
  }
  function bind(name,layer) {
    const obj = targets[name];
    gl.bindFramebuffer(gl.FRAMEBUFFER,obj?.frame ?? null);
    gl.viewport(0,0,obj?.w ?? canvas.width,obj?.h ?? canvas.height);
    if (layer!==undefined) {
      gl.framebufferTextureLayer(gl.FRAMEBUFFER,gl.COLOR_ATTACHMENT0,obj.tex,0,layer);
      gl.framebufferTextureLayer(gl.FRAMEBUFFER,gl.COLOR_ATTACHMENT1,targets.slope.tex,0,layer);
      gl.drawBuffers([gl.COLOR_ATTACHMENT0,gl.COLOR_ATTACHMENT1]);
    }
  }
  const bytes = (ptr,n) => new Uint8Array(wasm.memory.buffer,ptr,n*4);
  function attributes(sizes,first,instanced) {
    const stride = sizes.reduce((a,b) => a+b)*4;
    let offset = 0;
    sizes.forEach((n,i) => {
      gl.enableVertexAttribArray(i+first);
      gl.vertexAttribPointer(i+first,n,gl.FLOAT,false,stride,offset);
      if (instanced) gl.vertexAttribDivisor(i+first,1);
      offset += n*4;
    });
  }
  function mesh(ptr,n,sizes) {
    const vao = gl.createVertexArray();
    gl.bindVertexArray(vao);
    gl.bindBuffer(gl.ARRAY_BUFFER,gl.createBuffer());
    gl.bufferData(gl.ARRAY_BUFFER,bytes(ptr,n),gl.STATIC_DRAW);
    attributes(sizes,0,false);
    return vao;
  }
  const solid = wasm.solid(), vertices = wasm.vertices();
  meshes.lines = meshes.solid = mesh(wasm.ship(),vertices*14,[3,3,2,2,4]);
  meshes.instances = mesh(wasm.capsule(),540*4,[4]);
  const instances = gl.createBuffer();
  gl.bindBuffer(gl.ARRAY_BUFFER,instances);
  attributes([4,4,4,4],1,true);
  gl.bindVertexArray(null);
  gl.depthFunc(gl.LEQUAL);

  // Queue tiny float targets. If all three buffers are in flight, skip a
  // sample rather than forcing the graphics driver to finish the previous frame.
  const pending = [], idle = [];
  function read(name,callback,length) {
    if (pending.length === 3) return;
    const {w,h} = targets[name];
    const slot = idle.pop() ?? {buffer:gl.createBuffer()};
    bind(name);
    gl.bindBuffer(gl.PIXEL_PACK_BUFFER,slot.buffer);
    if (slot.data?.length !== w*h*4) {
      slot.data = new Float32Array(w*h*4);
      gl.bufferData(gl.PIXEL_PACK_BUFFER,slot.data.byteLength,gl.STREAM_COPY);
    }
    gl.readPixels(0,0,w,h,gl.RGBA,gl.FLOAT,0);
    gl.bindBuffer(gl.PIXEL_PACK_BUFFER,null);
    slot.fence = gl.fenceSync(gl.SYNC_GPU_COMMANDS_COMPLETE,0);
    slot.send = wasm[callback];
    slot.length = length;
    pending.push(slot);
  }
  function collect() {
    while (pending.length) {
      const slot = pending[0];
      const status = gl.clientWaitSync(slot.fence,0,0);
      if (status === gl.TIMEOUT_EXPIRED) return;
      gl.deleteSync(slot.fence);
      if (status !== gl.WAIT_FAILED) {
        gl.bindBuffer(gl.COPY_READ_BUFFER,slot.buffer);
        gl.getBufferSubData(gl.COPY_READ_BUFFER,0,slot.data);
        gl.bindBuffer(gl.COPY_READ_BUFFER,null);
        slot.send(...slot.data.subarray(0,slot.length));
      }
      idle.push(pending.shift());
    }
  }

  function run(steps,frame,count) {
    for (const step of steps) {
      const [op,a,b,c={},kind,layer] = step;
      switch (op) {
        case 'group': run(graph[a],{...frame,...b},count); break;
        case 'draw': {
          if (kind==='points' && !frame.points) break;
          bind(b,layer);
          const {p,bindings} = programs[a];
          gl.useProgram(p);
          let unit = 0;
          for (const [name,loc,type,size] of bindings) {
            const value = c[name] ?? frame[name];
            if (value===undefined) throw Error(a+' is missing uniform '+name);
            switch (type) {
              case gl.FLOAT: size===1 ? gl.uniform1f(loc,value) : gl.uniform1fv(loc,value); break;
              case gl.INT: gl.uniform1i(loc,value); break;
              case gl.FLOAT_VEC2: gl.uniform2fv(loc,value); break;
              case gl.FLOAT_VEC3: gl.uniform3fv(loc,value); break;
              case gl.FLOAT_VEC4: gl.uniform4fv(loc,value); break;
              case gl.FLOAT_MAT3: gl.uniformMatrix3fv(loc,false,value); break;
              default: {
                const {target,tex} = targets[value];
                gl.activeTexture(gl.TEXTURE0+unit);
                gl.bindTexture(target,tex);
                gl.uniform1i(loc,unit++);
              }
            }
          }
          gl.bindVertexArray(meshes[kind] ?? null);
          if (kind==='instances') gl.drawArraysInstanced(gl.TRIANGLES,0,540,count);
          else if (kind==='solid' || kind==='lines') {
            gl.drawArrays(gl.TRIANGLES,0,solid);
            if (kind==='lines') gl.drawArrays(gl.LINES,solid,vertices-solid);
          } else if (kind==='grid') gl.drawArrays(gl.TRIANGLE_STRIP,0,frame.strip);
          else if (kind==='points') gl.drawArrays(gl.POINTS,0,frame.points);
          else gl.drawArrays(gl.TRIANGLES,0,3);
          break;
        }
        case 'read': read(a,b,c); break;
        case 'clear': bind(a); gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT); break;
        case 'swap': [targets[a],targets[b]] = [targets[b],targets[a]]; break;
        case 'depth':
          a ? gl.enable(gl.DEPTH_TEST) : gl.disable(gl.DEPTH_TEST);
          gl.depthMask(a);
          break;
        case 'offset':
          if (a) { gl.enable(gl.POLYGON_OFFSET_FILL); gl.polygonOffset(a,b); }
          else gl.disable(gl.POLYGON_OFFSET_FILL);
          break;
        case 'color': gl.colorMask(a,a,a,true); break;
        case 'depthMask': gl.depthMask(a); break;
        case 'blend':
          if (!a) gl.disable(gl.BLEND);
          else {
            gl.enable(gl.BLEND);
            if (kind) gl.blendFuncSeparate(gl[a],gl[b],gl[c],gl[kind]);
            else gl.blendFunc(gl[a],gl[b]);
          }
          break;
        case 'mips':
          for (const id of step.slice(1)) {
            const {tex,target} = targets[id];
            gl.bindTexture(target,tex);
            gl.generateMipmap(target);
          }
          break;
      }
    }
  }
  let first = true;
  return t => {
    const scale = Math.min(1.6,devicePixelRatio);
    const w = Math.round(canvas.clientWidth*scale), h = Math.round(canvas.clientHeight*scale);
    if (!w || !h || gl.isContextLost()) return;
    if (canvas.width!==w) canvas.width=w;
    if (canvas.height!==h) canvas.height=h;
    graph.targets.forEach(allocate);
    collect();
    const frame = packet(t);
    if (first) { run(graph.once,frame,0); first = false; }
    if (frame.panel) patch(text(wasm.view(frame.panel,t,w,h)));
    const count = wasm.limb_count(frame.pose);
    gl.bindBuffer(gl.ARRAY_BUFFER,instances);
    gl.bufferData(gl.ARRAY_BUFFER,bytes(wasm.limbs(frame.pose),count*16),gl.DYNAMIC_DRAW);
    run(graph.passes,frame,count);
  };
}

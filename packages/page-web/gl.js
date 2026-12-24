// Browser binding for the render graph returned by Blaze. Programs, targets, pass order,
// geometry, uniforms and which textures to carry across frames all come from the module.
export function ocean(canvas, wasm, text, patch, invalidate) {
  const gl = canvas.getContext('webgl2', {antialias:true, powerPreference:'high-performance'});
  if (!gl) throw Error('This view requires WebGL 2.');
  const decoder = new TextDecoder('utf-8', {fatal:true});
  const night = matchMedia('(prefers-color-scheme: dark)');
  const still = matchMedia('(prefers-reduced-motion: reduce)');
  // A scroll can change the camera's viewport position without crossing an
  // intersection boundary. A paused scene has no other frame scheduled.
  addEventListener('scroll', () => { if (still.matches) invalidate(); }, {passive:true});
  let draw, mouse = NaN;
  canvas.addEventListener('pointermove', e => { mouse = e.clientX; });
  canvas.addEventListener('webglcontextlost', event => { event.preventDefault(); draw = null; });
  canvas.addEventListener('webglcontextrestored', invalidate);
  const packet = (t,limit) => {
    const r = canvas.getBoundingClientRect();
    const ptr = wasm.sea(t,canvas.clientWidth,canvas.clientHeight,+night.matches,+still.matches,mouse,
      Number(canvas.dataset.camera || 0),devicePixelRatio,limit,r.left,r.top,r.width,r.height,innerHeight);
    if (!ptr) throw Error('Render packet does not fit in the frame.');
    return JSON.parse(decoder.decode(new Uint8Array(wasm.memory.buffer,ptr,wasm.length())));
  };
  return t => {
    if (!canvas.clientWidth || !canvas.clientHeight || gl.isContextLost()) return;
    draw ??= renderer(gl, wasm, text, patch, packet);
    draw(t);
  };
}

// All WebGL handles belong to one lifetime of the context.
function renderer(gl, wasm, text, patch, packet) {
  if (!gl.getExtension('EXT_color_buffer_float')) throw Error('This view requires floating-point targets.');
  gl.getExtension('OES_texture_float_linear');
  const anisotropy = gl.getExtension('EXT_texture_filter_anisotropic');
  const canvas = gl.canvas, limit = gl.getParameter(gl.MAX_RENDERBUFFER_SIZE);
  const graph = packet(-1,limit);
  const programs = {}, targets = {}, paired = {}, meshes = {};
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

  function texture(name,w,h,format,sampler,layers,levels) {
    const target = layers ? gl.TEXTURE_2D_ARRAY : gl.TEXTURE_2D;
    const [min,mag,s,t,ratio,compare] = graph.samplers[sampler];
    const tex = gl.createTexture();
    gl.bindTexture(target,tex);
    if (layers) gl.texStorage3D(target,levels,gl[format],w,h,layers);
    else gl.texStorage2D(target,levels,gl[format],w,h);
    gl.texParameteri(target,gl.TEXTURE_MIN_FILTER,gl[min]);
    gl.texParameteri(target,gl.TEXTURE_MAG_FILTER,gl[mag]);
    gl.texParameteri(target,gl.TEXTURE_WRAP_S,gl[s]);
    gl.texParameteri(target,gl.TEXTURE_WRAP_T,gl[t]);
    if (compare) gl.texParameteri(target,gl.TEXTURE_COMPARE_MODE,gl[compare]);
    if (ratio && anisotropy) gl.texParameterf(target,anisotropy.TEXTURE_MAX_ANISOTROPY_EXT,ratio);
    return targets[name] = {tex,target,w,h};
  }
  function allocate([name,[w,h,format,sampler,other,layers=0,levels=1,depth=false]]) {
    const old = targets[name];
    if (old && old.w===w && old.h===h) return;
    if (old) {
      gl.deleteTexture(old.tex);
      if (other) gl.deleteTexture(targets[other].tex);
      gl.deleteFramebuffer(old.frame);
      if (old.depth) gl.deleteRenderbuffer(old.depth);
    }
    const a = texture(name,w,h,format,sampler,layers,levels);
    const b = other && texture(other,w,h,format,sampler,layers,levels);
    if (other) paired[name] = other;
    a.frame = gl.createFramebuffer();
    gl.bindFramebuffer(gl.FRAMEBUFFER,a.frame);
    if (format==='DEPTH_COMPONENT24') {
      gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,a.target,a.tex,0);
      gl.drawBuffers([gl.NONE]);
      gl.readBuffer(gl.NONE);
    } else if (layers) {
      for (let layer=0;layer<layers;layer++) {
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
    if (depth) {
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
      // The other attachment belongs to the output slot, even when two textures swap.
      gl.framebufferTextureLayer(gl.FRAMEBUFFER,gl.COLOR_ATTACHMENT1,targets[paired[name]].tex,0,layer);
      gl.drawBuffers([gl.COLOR_ATTACHMENT0,gl.COLOR_ATTACHMENT1]);
    }
  }
  const bytes = (ptr,n) => new Uint8Array(wasm.memory.buffer,ptr,n*4);
  const stride = sizes => sizes.reduce((a,b) => a+b);
  function attributes(sizes,first,instanced) {
    const row = stride(sizes)*4;
    let offset = 0;
    sizes.forEach((n,i) => {
      gl.enableVertexAttribArray(i+first);
      gl.vertexAttribPointer(i+first,n,gl.FLOAT,false,row,offset);
      if (instanced) gl.vertexAttribDivisor(i+first,1);
      offset += n*4;
    });
  }
  const dynamic = [];
  for (const [name,[n,sizes,layout,source,total]] of Object.entries(graph.buffers)) {
    const vao = gl.createVertexArray();
    gl.bindVertexArray(vao);
    gl.bindBuffer(gl.ARRAY_BUFFER,gl.createBuffer());
    gl.bufferData(gl.ARRAY_BUFFER,bytes(wasm[name](),n*stride(sizes)),gl.STATIC_DRAW);
    attributes(sizes,0,false);
    const mesh = meshes[name] = {vao};
    if (layout) {
      const buffer = gl.createBuffer();
      gl.bindBuffer(gl.ARRAY_BUFFER,buffer);
      attributes(layout,sizes.length,true);
      dynamic.push(t => {
        mesh.instances = wasm[total](t);
        gl.bindBuffer(gl.ARRAY_BUFFER,buffer);
        gl.bufferData(gl.ARRAY_BUFFER,bytes(wasm[source](t),mesh.instances*stride(layout)),gl.DYNAMIC_DRAW);
      });
    }
  }
  gl.bindVertexArray(null);
  gl.depthFunc(gl.LEQUAL);
  Object.entries(graph.targets).forEach(allocate);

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

  function run(steps,frame) {
    for (const step of steps) {
      const [op,a,b,c={},kind,layer] = step;
      switch (op) {
        case 'group': run(graph[a],{...frame,...b}); break;
        case 'draw': {
          const ranges = graph.geometry[kind ?? 'screen'];
          if (!ranges.some(([, , ,n]) => typeof n==='number' ? n : frame[n])) break;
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
          for (const [name,mode,start,n] of ranges) {
            const mesh = meshes[name], count = typeof n==='number' ? n : frame[n];
            gl.bindVertexArray(mesh?.vao ?? null);
            if (mesh?.instances !== undefined) gl.drawArraysInstanced(gl[mode],start,count,mesh.instances);
            else gl.drawArrays(gl[mode],start,count);
          }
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
    collect();
    const frame = packet(t,limit), [w,h] = frame.view;
    if (canvas.width!==w) canvas.width=w;
    if (canvas.height!==h) canvas.height=h;
    Object.entries(frame.targets).forEach(allocate);
    if (first) { run(graph.once,frame); first = false; }
    if (frame.panel) patch(text(wasm.view(frame.panel,t,w,h)));
    for (const upload of dynamic) upload(frame.pose);
    run(graph.passes,frame);
  };
}

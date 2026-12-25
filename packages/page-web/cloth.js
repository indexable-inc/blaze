// Browser graphics bindings. Blaze supplies the mesh, uniforms, passes and shaders.
import {device} from './device.js';

export function graphics(canvas, w, text, patch, invalidate) {
  const box = canvas.parentElement, still = matchMedia('(prefers-reduced-motion: reduce)');
  const dark = matchMedia('(prefers-color-scheme: dark)');
  let render, error, last = 0;
  function open() {
    device().then(gpu => webgpu(canvas,w,text,gpu)).catch(reason => {
      console.warn('Cloth is using WebGL 2.',reason);
      return webgl(canvas,w,text);
    }).then(view => {
      render = view;
      view.lost?.then(() => { render = undefined; open(); });
    }, e => { error = e; }).finally(invalidate);
  }
  open();
  return t => {
    if (error) throw error;
    if (!render) return;
    const width = box.clientWidth, height = box.clientHeight;
    if (!width || !height) return;
    const h = w.mesh(t, +still.matches, w.coarse(innerWidth,screen.width));
    if (!h) throw Error('The drawing could not allocate memory.');
    const ptr = w.cloth_layout(h,t-last,width,height,devicePixelRatio);
    if (!ptr) throw Error('Invalid cloth viewport.');
    const [m,x,y,pixelX,pixelY,a,b,u,v] = new Float32Array(w.memory.buffer,ptr,9);
    last = t;
    const start = w.draw(h), n = w.vertex_count(h), plan = w.cloth_passes(h,+dark.matches);
    const passes = new Float32Array(w.memory.buffer,plan,7*12);
    if (!render.ready || canvas.width !== pixelX || canvas.height !== pixelY ||
        canvas.clientWidth !== x || canvas.clientHeight !== y) {
      canvas.style.cssText = `position:absolute;pointer-events:none;max-width:none;left:${-m}px;top:${-m}px;width:${x}px;height:${y}px`;
      canvas.width = pixelX;
      canvas.height = pixelY;
      render.resize([[a,b],[u,v],[u,v],[u,v]],passes);
      render.ready = true;
    }
    render.draw(new Float32Array(w.memory.buffer,start,n*12),passes);
  };
}

async function webgpu(canvas,w,text,gpu) {
  const format = navigator.gpu.getPreferredCanvasFormat();
  const module = gpu.createShaderModule({label:'Cloth',code:text(w.cloth_wgsl())});
  const vertex = {module,entryPoint:'vertex',buffers:[{arrayStride:48,
    attributes:[0,1,2].map(shaderLocation => ({shaderLocation,format:'float32x4',offset:16*shaderLocation}))}]};
  const maximum = {operation:'max',srcFactor:'one',dstFactor:'one'};
  const over = {srcFactor:'one',dstFactor:'one-minus-src-alpha'};
  const pipeline = (label,screen,blend,depth) => gpu.createRenderPipelineAsync({
    label,layout:'auto',vertex,
    fragment:{module,entryPoint:'fragment',targets:[{
      format:screen ? format : 'rgba16float', blend:blend && {color:blend,alpha:blend}
    }]},
    multisample:{count:screen ? 4 : 1},
    depthStencil:depth ? {format:'depth24plus',depthWriteEnabled:true,depthCompare:'less-equal'} : undefined
  });
  // Do not bind the canvas until all pipelines are available. A canvas
  // with a WebGPU context cannot subsequently acquire a WebGL context.
  const pipelines = await Promise.all([
    pipeline('Cloth cast',false,maximum),pipeline('Cloth blur',false),
    pipeline('Cloth wall',true),pipeline('Cloth surface',true,over,true)
  ]);
  const ctx = canvas.getContext('webgpu');
  if (!ctx) throw Error('Cannot open the WebGPU cloth surface.');
  ctx.configure({device:gpu,format,alphaMode:'premultiplied'});
  const sampler = gpu.createSampler({minFilter:'linear',magFilter:'linear'});
  const steps = [];
  let targets = [], vertices;
  return {
    lost:gpu.lost,
    resize(sizes,plan) {
      for (const t of targets) t.destroy();
      const screen = format => gpu.createTexture({size:[canvas.width,canvas.height],format,
        sampleCount:4,usage:GPUTextureUsage.RENDER_ATTACHMENT});
      targets = sizes.map(size => gpu.createTexture({size,format:'rgba16float',
        usage:GPUTextureUsage.RENDER_ATTACHMENT|GPUTextureUsage.TEXTURE_BINDING}));
      targets.push(screen(format),screen('depth24plus'));
      const views = targets.map(t => t.createView());
      for (let offset=0;offset<plan.length;offset+=12) {
        const step = steps[offset/12] ??= {uniform:gpu.createBuffer({
          size:32,usage:GPUBufferUsage.UNIFORM|GPUBufferUsage.COPY_DST
        })};
        step.pipeline = pipelines[plan[offset+7]];
        step.group = gpu.createBindGroup({layout:step.pipeline.getBindGroupLayout(0),entries:[
          {binding:0,resource:{buffer:step.uniform}},
          {binding:1,resource:views[plan[offset+10]]},
          {binding:2,resource:views[plan[offset+11]]},
          {binding:3,resource:sampler}
        ]});
        step.view = views[plan[offset+9]];
        step.depth = step.pipeline === pipelines[3] ? views[5] : undefined;
      }
    },
    draw(data,plan) {
      if (!vertices || vertices.size < data.byteLength) {
        vertices?.destroy();
        vertices = gpu.createBuffer({size:data.byteLength,usage:GPUBufferUsage.VERTEX|GPUBufferUsage.COPY_DST});
      }
      gpu.queue.writeBuffer(vertices,0,data);
      const encoder = gpu.createCommandEncoder();
      for (const [i,step] of steps.entries()) {
        gpu.queue.writeBuffer(step.uniform,0,plan,i*12,8);
        const pass = encoder.beginRenderPass({
          colorAttachments:[{view:step.view,loadOp:step.depth?'load':'clear',storeOp:'store',
            resolveTarget:step.depth ? ctx.getCurrentTexture().createView() : undefined}],
          depthStencilAttachment:step.depth && {view:step.depth,depthClearValue:1,
            depthLoadOp:'clear',depthStoreOp:'discard'}
        });
        pass.setPipeline(step.pipeline);
        pass.setBindGroup(0,step.group);
        pass.setVertexBuffer(0,vertices);
        pass.draw(plan[i*12+8]);
        pass.end();
      }
      gpu.queue.submit([encoder.finish()]);
    }
  };
}

function webgl(canvas,w,text) {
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

  let targets = [];
  return {
    resize(sizes) {
      for (const {texture,fb} of targets) { gl.deleteTexture(texture); gl.deleteFramebuffer(fb); }
      targets = sizes.map(size => target(...size));
    },
    draw(data,plan) {
      gl.bufferData(gl.ARRAY_BUFFER,data,gl.STREAM_DRAW);
      gl.uniform1f(night,plan[1]);
      gl.uniform2f(at,plan[2],plan[3]);
      for (let i=0;i<plan.length;i+=12) {
        const kind = plan[i+7], dst = targets[plan[i+9]];
        gl.bindFramebuffer(gl.FRAMEBUFFER,dst?.fb ?? null);
        gl.viewport(0,0,dst?.width ?? canvas.width,dst?.height ?? canvas.height);
        gl.activeTexture(gl.TEXTURE1);
        gl.bindTexture(gl.TEXTURE_2D,targets[plan[i+11]].texture);
        gl.activeTexture(gl.TEXTURE0);
        gl.bindTexture(gl.TEXTURE_2D,targets[plan[i+10]].texture);
        gl.uniform1i(phase,plan[i]);
        gl.uniform2f(by,plan[i+4],plan[i+5]);
        if (kind === 3) gl.enable(gl.DEPTH_TEST); else gl.disable(gl.DEPTH_TEST);
        if (kind === 0 || kind === 3) gl.enable(gl.BLEND); else gl.disable(gl.BLEND);
        gl.blendEquation(kind === 0 ? gl.MAX : gl.FUNC_ADD);
        if (kind === 0 || kind === 2) gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
        gl.drawArrays(gl.TRIANGLES,0,plan[i+8]);
      }
    }
  };
}

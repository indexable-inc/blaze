// Browser graphics bindings. Blaze supplies the mesh, uniforms, passes and shaders.
import {device, unavailable} from './device.js';

export function graphics(canvas, w, text, patch, invalidate) {
  const box = canvas.parentElement, still = matchMedia('(prefers-reduced-motion: reduce)');
  const dark = matchMedia('(prefers-color-scheme: dark)');
  let render, last = 0;
  async function open() {
    try {
      const gpu = await device();
      render = await webgpu(canvas,w,text,gpu);
      gpu.lost.then(() => { render = undefined; open(); });
      invalidate();
    } catch (error) {
      unavailable(canvas,error);
    }
  }
  open();
  return t => {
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

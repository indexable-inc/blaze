// Browser adapter for page-hill. The caller updates the controls and supplies frame times in seconds.
import {device, unavailable} from './device.js';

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

  let paint;
  async function bind() {
    try {
      const gpu = await device();
      const ptr = w.shader();
      if (!ptr) throw Error('The hillside shader did not fit.');
      paint = await webgpu(canvas,gpu,w,text(ptr,w.length()));
      gpu.lost.then(() => { paint = null; return bind(); });
    } catch (error) {
      unavailable(canvas,error);
      says.hidden = true;
    }
  }
  await bind();
  if (paint) pointers(canvas, w);
  return (dt, time) => {
    const p = frame(dt, time);
    report?.(w.pouring());
    label(slope, 0);
    if (!paint) return;
    label(says, 1);
    const data = new Float32Array(w.memory.buffer,p,23);
    if (canvas.width !== data[16]) canvas.width = data[16];
    if (canvas.height !== data[17]) canvas.height = data[17];
    const start = performance.now(), cpu = w.simulate();
    if (cpu) w.budget(performance.now()-start);
    paint(data,cpu ? new Float32Array(w.memory.buffer,cpu,data[21]*4) : null);
  };
}

// Compute and render use the same grain buffer in separate passes.
async function webgpu(canvas,gpu,w,code) {
  const module = gpu.createShaderModule({code});
  const format = navigator.gpu.getPreferredCanvasFormat(), depth = 'depth24plus', samples = 4;
  const alpha = {srcFactor:'one',dstFactor:'one-minus-src-alpha'};
  const blend = {color:alpha,alpha};
  function render(vertex,fragment,transparent=false,topology='triangle-list',depthCompare='less') {
    return gpu.createRenderPipelineAsync({
      layout:'auto', vertex:{module,entryPoint:vertex},
      fragment:{module,entryPoint:fragment,targets:[{format,blend:transparent ? blend : undefined}]},
      primitive:{topology},
      depthStencil:{format:depth,depthWriteEnabled:!transparent,depthCompare},
      multisample:{count:samples}
    });
  }
  const [step,plane,grid,edge,point,square] = await Promise.all([
    gpu.createComputePipelineAsync({layout:'auto',compute:{module,entryPoint:'advance'}}),
    render('plane','shadow',true,'triangle-list','always'), render('grid','ground'), render('edge','wall'),
    render('point','orange',true,'point-list'), render('square','orange',true)
  ]);
  const frame = gpu.createBuffer({size:96,usage:GPUBufferUsage.UNIFORM|GPUBufferUsage.COPY_DST});
  const count = w.begin_grains(), groups = w.workgroups();
  const grains = gpu.createBuffer({size:count*16,usage:GPUBufferUsage.STORAGE|GPUBufferUsage.COPY_DST});
  function bind(pipeline,binding) {
    const entries = [{binding:0,resource:{buffer:frame}}];
    if (binding) entries.push({binding,resource:{buffer:grains}});
    const group = gpu.createBindGroup({layout:pipeline.getBindGroupLayout(0),entries});
    return (pass,n) => {
      pass.setPipeline(pipeline);
      pass.setBindGroup(0,group);
      if (n !== undefined) pass.draw(n);
    };
  }
  const advance = bind(step,1), shadow = bind(plane), surface = bind(grid), sides = bind(edge);
  const points = bind(point,2), squares = bind(square,2);
  const context = canvas.getContext('webgpu');
  if (!context) throw Error('WebGPU canvas unavailable.');
  context.configure({device:gpu,format,alphaMode:'premultiplied'});
  let colour, z;
  const target = format => gpu.createTexture({format,size:[canvas.width,canvas.height],
    sampleCount:samples,usage:GPUTextureUsage.RENDER_ATTACHMENT});
  return (data,cpu) => {
    if (colour?.width !== canvas.width || colour?.height !== canvas.height) {
      colour?.destroy();
      z?.destroy();
      colour = target(format);
      z = target(depth);
    }
    gpu.queue.writeBuffer(frame,0,data);
    const encoder = gpu.createCommandEncoder();
    if (cpu) gpu.queue.writeBuffer(grains,0,cpu);
    else {
      const compute = encoder.beginComputePass();
      advance(compute);
      compute.dispatchWorkgroups(groups);
      compute.end();
    }
    const pass = encoder.beginRenderPass({
      colorAttachments:[{view:colour.createView(),resolveTarget:context.getCurrentTexture().createView(),
        clearValue:[0,0,0,0],loadOp:'clear',storeOp:'discard'}],
      depthStencilAttachment:{view:z.createView(),depthClearValue:1,depthLoadOp:'clear',depthStoreOp:'discard'}
    });
    shadow(pass,data[18]);
    surface(pass,data[19]);
    sides(pass,data[20]);
    const vertices = w.grain_vertices();
    (vertices===1 ? points : squares)(pass,data[21]*vertices);
    pass.end();
    gpu.queue.submit([encoder.finish()]);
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

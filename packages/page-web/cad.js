// Browser bindings for the WebGPU field and the static drawing supplied by Blaze.
import {device} from './device.js';

export function cadGraphics(canvas, w, text, patch, invalidate) {
  const still = matchMedia('(prefers-reduced-motion: reduce)');
  const dark = matchMedia('(prefers-color-scheme: dark)');
  function read(ptr) {
    if (!ptr) throw Error('The impeller could not prepare a frame.');
    return text(ptr, w.length());
  }
  let paint, overlay, fresh;
  function attach(view) {
    paint = view;
    fresh = true;
    invalidate();
  }
  async function open() {
    try {
      const gpu = await device();
      attach(await webgpu(gpu, canvas, read(w.view(803))));
      gpu.lost.then(() => { attach(null); open(); });
    } catch (error) {
      console.warn('Impeller WebGPU unavailable.', error);
      attach(null);
    }
  }
  open();
  dark.addEventListener('change', invalidate);
  still.addEventListener('change', invalidate);
  canvas.addEventListener('wheel', event => {
    const r = canvas.getBoundingClientRect();
    if (w.cad_wheel(performance.now(), event.deltaX, event.deltaY, event.deltaMode,
                    +event.ctrlKey, event.clientY - r.top, r.height)) event.preventDefault();
  }, {passive: false});
  return t => {
    if (paint === undefined) return;
    if (paint) {
      const commands = read(w.cad_frame(t, canvas.clientWidth, canvas.clientHeight, devicePixelRatio,
                                         +dark.matches, +still.matches, +fresh));
      if (!commands) return;
      const frame = JSON.parse(commands);
      if (frame.size) [canvas.width, canvas.height] = frame.size;
      paint(frame);
      fresh = false;
      overlay?.remove();
      overlay = null;
      return;
    }
    const svg = read(w.cad_picture(t, 1));
    if (!svg) return;
    if (!overlay) {
      overlay = document.createElement('span');
      overlay.style.display = 'contents';
      canvas.after(overlay);
    }
    patch(svg, overlay);
  };
}

async function webgpu(gpu, canvas, code) {
  const format = navigator.gpu.getPreferredCanvasFormat();
  const module = gpu.createShaderModule({code});
  const pipeline = (entryPoint, target) => gpu.createRenderPipelineAsync({
    layout:'auto', vertex:{module, entryPoint:'triangle'},
    fragment:{module, entryPoint, targets:[target]}
  });
  const mix = {srcFactor:'constant', dstFactor:'one-minus-constant'};
  const [look, paste] = await Promise.all([
    pipeline('look', {format:'rgba16float', blend:{color:mix, alpha:mix}}),
    pipeline('paste', {format})
  ]);
  const context = canvas.getContext('webgpu');
  if (!context) throw Error('No WebGPU context.');
  context.configure({device:gpu, format, alphaMode:'premultiplied'});
  const values = new Float32Array(16);
  const buffer = gpu.createBuffer({size:values.byteLength, usage:GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST});
  const group = (pipeline, binding, resource) => gpu.createBindGroup({
    layout:pipeline.getBindGroupLayout(0), entries:[{binding,resource}]
  });
  const uniforms = group(look, 1, {buffer});
  let sum, image, texture;
  return frame => {
    if (frame.size) {
      sum?.destroy();
      sum = gpu.createTexture({format:'rgba16float', size:frame.size,
        usage:GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.TEXTURE_BINDING});
      image = sum.createView();
      texture = group(paste, 0, image);
      values.set(frame.size, 8);
    }
    if (frame.model) {
      values.set(frame.model);
      values[12] = frame.night;
    }
    values.set(frame.jit, 10);
    gpu.queue.writeBuffer(buffer, 0, values);
    const encoder = gpu.createCommandEncoder();
    function draw(pipeline, binding, view, loadOp, weight) {
      const pass = encoder.beginRenderPass({colorAttachments:[{view, loadOp, storeOp:'store'}]});
      pass.setPipeline(pipeline);
      pass.setBindGroup(0, binding);
      if (weight) pass.setBlendConstant([weight, weight, weight, weight]);
      pass.draw(3);
      pass.end();
    }
    draw(look, uniforms, image, frame.pass === 1 ? 'clear' : 'load', frame.weight);
    draw(paste, texture, context.getCurrentTexture().createView(), 'clear');
    gpu.queue.submit([encoder.finish()]);
  };
}

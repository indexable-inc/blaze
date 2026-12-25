// Browser bindings for the same frame commands and field on both APIs.
import {device} from './device.js';

export function cadGraphics(canvas, w, text, patch, invalidate) {
  const still = matchMedia('(prefers-reduced-motion: reduce)');
  const dark = matchMedia('(prefers-color-scheme: dark)');
  function read(ptr) {
    if (!ptr) throw Error('The impeller could not prepare a frame.');
    return text(ptr, w.length());
  }
  const source = id => read(w.view(id));
  let paint, overlay, fresh;
  function attach(view) {
    paint = view;
    fresh = true;
    invalidate();
  }
  function fallback() {
    const gl = canvas.getContext('webgl2', {alpha:true, antialias:false, premultipliedAlpha:true});
    if (!gl) return attach(null);
    function restore() {
      try { attach(webgl(gl, canvas, source)); }
      catch (error) { console.warn(error); attach(null); }
    }
    canvas.addEventListener('webglcontextlost', event => { event.preventDefault(); attach(null); });
    canvas.addEventListener('webglcontextrestored', restore);
    restore();
  }
  async function open() {
    try {
      const gpu = await device();
      attach(await webgpu(gpu, canvas, source(803)));
      gpu.lost.then(() => { attach(null); open(); });
    } catch (error) {
      console.warn('Impeller WebGPU unavailable.', error);
      fallback();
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
      if (paint(frame)) {
        fresh = false;
        overlay?.remove();
        overlay = null;
        return;
      }
      attach(null);
    }
    const svg = read(w.cad_picture(t, +still.matches));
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
  const uniforms = group(look, 0, {buffer});
  let sum, image, texture;
  return frame => {
    if (frame.size) {
      sum?.destroy();
      sum = gpu.createTexture({format:'rgba16float', size:frame.size,
        usage:GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.TEXTURE_BINDING});
      image = sum.createView();
      texture = group(paste, 1, image);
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
    return true;
  };
}

function webgl(gl, canvas, source) {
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

  const vertex = source(800);
  const look = program(vertex, source(801)), paste = program(vertex, source(802));
  const field = gl.getUniformLocation(look, 'model[0]');
  const resolution = gl.getUniformLocation(look, 'res');
  const night = gl.getUniformLocation(look, 'night');
  const jit = gl.getUniformLocation(look, 'jit');
  const fp = gl.getExtension('EXT_color_buffer_float');
  const target = gl.createFramebuffer(), color = gl.createTexture();
  gl.bindTexture(gl.TEXTURE_2D, color);
  gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST);
  gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
  gl.bindFramebuffer(gl.FRAMEBUFFER, target);
  gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, color, 0);
  return frame => {
    if (frame.size) {
      const [x, y] = frame.size;
      gl.viewport(0, 0, x, y);
      gl.bindFramebuffer(gl.FRAMEBUFFER, target);
      gl.texImage2D(gl.TEXTURE_2D, 0, fp ? gl.RGBA16F : gl.RGBA8, x, y, 0,
                    gl.RGBA, fp ? gl.HALF_FLOAT : gl.UNSIGNED_BYTE, null);
      if (gl.checkFramebufferStatus(gl.FRAMEBUFFER) !== gl.FRAMEBUFFER_COMPLETE) {
        return false;
      }
    }
    gl.bindFramebuffer(gl.FRAMEBUFFER, target);
    gl.useProgram(look);
    if (frame.model) {
      gl.uniform1fv(field, frame.model);
      gl.uniform2f(resolution, canvas.width, canvas.height);
      gl.uniform1f(night, frame.night);
    }
    gl.uniform2fv(jit, frame.jit);
    gl.enable(gl.BLEND);
    gl.blendColor(0, 0, 0, frame.weight);
    gl.blendFunc(gl.CONSTANT_ALPHA, gl.ONE_MINUS_CONSTANT_ALPHA);
    gl.drawArrays(gl.TRIANGLES, 0, 3);
    gl.disable(gl.BLEND);
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    gl.useProgram(paste);
    gl.drawArrays(gl.TRIANGLES, 0, 3);
    return true;
  };
}

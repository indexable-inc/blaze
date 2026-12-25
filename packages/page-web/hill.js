// Browser adapter for page-hill. The caller updates the controls and supplies frame times in seconds.
import {device} from './device.js';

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

  function part(id) {
    const ptr = w.shader(id);
    if (!ptr) throw Error('The hillside shader did not fit.');
    return text(ptr,w.bytes(id));
  }
  let paint;
  async function bind() {
    try {
      const gpu = await device();
      paint = await webgpu(canvas,gpu,w,part(11));
      gpu.lost.then(() => { paint = null; return bind(); });
    } catch (error) {
      if (error.name === 'GPUPipelineError') console.warn('Hillside pipeline unavailable.',error);
      const gl = canvas.getContext('webgl2', {alpha: true, premultipliedAlpha: true, antialias: true, powerPreference: 'high-performance'});
      if (!gl || !gl.getExtension('EXT_color_buffer_float')) {
        label(says, 2);
        return;
      }
      paint = webgl(gl,w,part);
      canvas.addEventListener('webglcontextlost', event => { event.preventDefault(); paint = null; });
      canvas.addEventListener('webglcontextrestored', () => { paint = webgl(gl,w,part); });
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
    const data = new Float32Array(w.memory.buffer,p,25);
    if (canvas.width !== data[16]) canvas.width = data[16];
    if (canvas.height !== data[17]) canvas.height = data[17];
    const start = performance.now(), cpu = w.simulate();
    if (cpu) w.budget(performance.now()-start);
    paint(data,cpu ? new Float32Array(w.memory.buffer,cpu,data[22]*4) : null);
  };
}

function webgl(gl,w,part) {
  const common = part(0);
  function program(id) {
    const p = gl.createProgram();
    for (const [type, source] of [[gl.VERTEX_SHADER, part(id)], [gl.FRAGMENT_SHADER, part(id + 1)]]) {
      const shader = gl.createShader(type);
      gl.shaderSource(shader, common + source);
      gl.compileShader(shader);
      if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) throw Error(gl.getShaderInfoLog(shader));
      gl.attachShader(p, shader);
      gl.deleteShader(shader);
    }
    gl.linkProgram(p);
    if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw Error(gl.getProgramInfoLog(p));
    const uniforms = ['wave', 'camera', 'clockData', 'pour'].map(name => gl.getUniformLocation(p, name));
    const start = gl.getUniformLocation(p, 'start');
    return (data, initial = false) => {
      gl.useProgram(p);
      uniforms.forEach((loc, i) => { if (loc) gl.uniform4fv(loc, data, i * 4, 4); });
      if (start) gl.uniform1i(start, +initial);
    };
  }
  const advance = program(1), shadow = program(3), surface = program(5), sides = program(7), points = program(9);
  const width = w.begin_textures();
  function target() {
    const texture = gl.createTexture(), buffer = gl.createFramebuffer();
    gl.bindTexture(gl.TEXTURE_2D, texture);
    gl.texStorage2D(gl.TEXTURE_2D, 1, gl.RGBA32F, width, width);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
    gl.bindFramebuffer(gl.FRAMEBUFFER, buffer);
    gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, texture, 0);
    if (gl.checkFramebufferStatus(gl.FRAMEBUFFER) !== gl.FRAMEBUFFER_COMPLETE) throw Error('Cannot allocate the grain texture.');
    return {texture, buffer};
  }
  let current = target(), next = target();
  return (uniforms,data) => {
    const [x,y,step,plane,top,walls,count,rows,initial] = uniforms.subarray(16);
    gl.disable(gl.BLEND);
    gl.disable(gl.DEPTH_TEST);
    gl.bindTexture(gl.TEXTURE_2D, current.texture);
    if (data) {
      gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, width, rows, gl.RGBA, gl.FLOAT,data);
    } else {
      gl.bindFramebuffer(gl.FRAMEBUFFER, next.buffer);
      gl.viewport(0, 0, width, width);
      advance(uniforms, initial);
      gl.drawArrays(gl.TRIANGLES, 0, step);
      [current, next] = [next, current];
      gl.bindTexture(gl.TEXTURE_2D, current.texture);
    }
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    gl.viewport(0, 0, x, y);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    shadow(uniforms);
    gl.drawArrays(gl.TRIANGLES, 0, plane);
    gl.disable(gl.BLEND);
    gl.enable(gl.DEPTH_TEST);
    surface(uniforms);
    gl.drawArrays(gl.TRIANGLES, 0, top);
    sides(uniforms);
    gl.drawArrays(gl.TRIANGLES, 0, walls);
    gl.enable(gl.BLEND);
    gl.depthMask(false);
    points(uniforms);
    gl.drawArrays(gl.POINTS, 0, count);
    gl.depthMask(true);
  };
}

// Compile before claiming the canvas, leaving WebGL available on a missing
// capability. Compute and render use the same buffer in separate passes.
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
  const frame = gpu.createBuffer({size:112,usage:GPUBufferUsage.UNIFORM|GPUBufferUsage.COPY_DST});
  const width = w.begin_textures(), groups = w.workgroups();
  const grains = gpu.createBuffer({size:width*width*16,usage:GPUBufferUsage.STORAGE|GPUBufferUsage.COPY_DST});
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
    shadow(pass,data[19]);
    surface(pass,data[20]);
    sides(pass,data[21]);
    const vertices = w.grain_vertices();
    (vertices===1 ? points : squares)(pass,data[22]*vertices);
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

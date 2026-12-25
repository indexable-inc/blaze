// The browser binds the city frame prepared by Blaze to the shared device.
import {device} from './device.js';

export function cityGraphics(overlay, w, text, patch, refresh) {
  const canvas = overlay.previousElementSibling;
  const still = matchMedia('(prefers-reduced-motion: reduce)');
  const dark = matchMedia('(prefers-color-scheme: dark)');
  let render, pending, previous, ms = 0;
  function show(markup) {
    if (markup !== previous) patch(previous = markup, overlay);
  }
  function fallback() {
    render = pending = previous = null;
    canvas.style.visibility = 'hidden';
    refresh();
  }
  function reconnect(draw) {
    // The lost device and an outstanding submission can settle in either order.
    if (render !== draw) return;
    fallback();
    open();
  }
  async function open() {
    try {
      const gpu = await device();
      const code = text(w.view(870, 0, 0, 0, 0));
      const draw = await renderer(gpu, canvas, code, w);
      render = draw;
      previous = null;
      gpu.lost.then(() => reconnect(draw));
      refresh();
    } catch (error) {
      console.warn('City WebGPU unavailable.', error);
      fallback();
    }
  }
  open();
  dark.addEventListener('change', refresh);
  still.addEventListener('change', refresh);
  return t => {
    const {clientWidth:width, clientHeight:height} = overlay;
    if (!render) {
      if (render === null) show(text(w.view(4, -1, width, height, 1)));
      return;
    }
    w.city_resize(width / Math.max(1, height));
    const start = performance.now();
    const searched = w.city_search();
    if (searched) ms = performance.now() - start;
    if (searched || !previous) show(text(w.view(881, t, ms, 0, 0)));
    // A slow frame must not queue another illumination pass or block hit testing.
    if (pending) { pending.again = true; return; }
    const draw = render;
    const frame = draw(t, +dark.matches, +still.matches, width, height, devicePixelRatio || 1);
    canvas.style.visibility = '';
    pending = frame;
    frame.done.then(() => {
      if (pending !== frame) return;
      pending = null;
      if (frame.again) refresh();
    }, () => reconnect(draw));
  };
}

async function renderer(gpu, canvas, code, w) {
  const module = gpu.createShaderModule({label:'City', code});
  const format = navigator.gpu.getPreferredCanvasFormat();
  const color = 'rgba8unorm', hdr = 'rgba16float', depth = 'depth24plus';
  const instance = {arrayStride:64, stepMode:'instance', attributes:[0,1,2,3].map(shaderLocation =>
    ({shaderLocation, offset:16*shaderLocation, format:'float32x4'}))};
  const sum = {srcFactor:'one', dstFactor:'one'};
  const max = {...sum, operation:'max'};
  const blend = {srcFactor:'constant', dstFactor:'one-minus-constant'};
  const front = {srcFactor:'one', dstFactor:'one-minus-src-alpha'};
  function pipeline(vertex, fragment, outputs, compare, mix) {
    const buffers = vertex === 'mesh' || vertex === 'strip' ? [instance] : [];
    return gpu.createRenderPipelineAsync({
      label:'City '+fragment, layout:'auto',
      vertex:{module, entryPoint:vertex, buffers},
      primitive:{topology:vertex === 'strip' || vertex === 'lamp' ? 'triangle-strip' : 'triangle-list'},
      fragment:{module, entryPoint:fragment, targets:outputs.map(format => ({
        format, blend:mix && {color:mix, alpha:mix}
      }))},
      depthStencil:compare && {format:depth, depthWriteEnabled:compare === 'less', depthCompare:compare}
    });
  }
  const [land, road, splat, route, high, gather, depthOnly, city, settle, blur, over, paste, moving] =
    await Promise.all([
      pipeline('triangle','land',[color,color]),
      pipeline('strip','road',[color,color]),
      pipeline('lamp','splat',[color,color],undefined,sum),
      pipeline('strip','route',[color],undefined,max),
      pipeline('mesh','high',[hdr,color,color],'less'),
      pipeline('triangle','gather',[hdr],undefined,blend),
      pipeline('mesh','depthOnly',[],'less'),
      pipeline('mesh','city',[hdr,hdr],'equal'),
      pipeline('triangle','settle',[hdr,hdr]),
      pipeline('triangle','blur',[hdr]),
      pipeline('triangle','over',[color]),
      pipeline('triangle','paste',[format],'always'),
      pipeline('mesh','moving',[format],'less',front)
    ]);
  const context = canvas.getContext('webgpu');
  if (!context) throw Error('No WebGPU context.');
  context.configure({device:gpu, format, alphaMode:'premultiplied'});
  const sampler = gpu.createSampler({minFilter:'linear', magFilter:'linear'});
  // Each draw has a distinct, aligned snapshot until the command buffer is submitted.
  const stride = Math.max(64, gpu.limits.minUniformBufferOffsetAlignment);
  const values = new Float32Array(32*stride/4);
  const uniforms = gpu.createBuffer({size:values.byteLength, usage:GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST});
  function upload(buffer, ptr, size, usage) {
    if (!buffer || buffer.size < size) {
      buffer?.destroy();
      buffer = gpu.createBuffer({size:Math.max(64,size), usage:usage | GPUBufferUsage.COPY_DST});
    }
    if (size) gpu.queue.writeBuffer(buffer, 0, w.memory.buffer, ptr, size);
    return buffer;
  }
  const textures = [];
  function texture(size, format = hdr) {
    const usage = GPUTextureUsage.RENDER_ATTACHMENT | (format === depth ? 0 : GPUTextureUsage.TEXTURE_BINDING);
    const t = gpu.createTexture({size, format, usage});
    textures.push(t);
    return t.createView();
  }
  let objects, actors, lamps, ground, way, heights, lit, picture, history, next, film, z, topZ;
  let halo, glare, wide, glint, flare;
  function allocate(f) {
    for (const t of textures) t.destroy();
    textures.length = 0;
    const size = i => [f[i],f[i+1]];
    const pair = i => [texture(size(i)),texture(size(i))];
    [canvas.width,canvas.height] = size(19);
    ground = [texture(size(21),color), texture(size(21),color)];
    way = texture(size(19),color);
    heights = [texture(size(17)),texture(size(17),color),texture(size(17),color)];
    topZ = texture(size(17),depth);
    z = texture(size(19),depth);
    lit = texture(size(40));
    picture = pair(19);
    history = pair(19);
    next = pair(19);
    film = texture(size(19),color);
    halo = pair(42);
    glare = pair(44);
    wide = pair(46);
    glint = pair(48);
    flare = pair(50);
  }
  return (t, night, still, width, height, density) => {
    const limit = gpu.limits.maxTextureDimension2D;
    const ptr = w.city_stage(t, night, still, width, height, density, objects ? limit : -limit);
    if (!ptr) throw Error('City mesh exceeds its frame buffer.');
    const f = new Float32Array(w.memory.buffer,ptr,66);
    const [roads,tracks,count,A,,,changed,movingCount,,jx,jy,lighting,offset,cols,rows,cell] = f;
    const [resize,redraw,repeat,weight,keep,strict] = f.subarray(34);
    const bytes = 64*(roads+tracks+count);
    const start = ptr+f.byteLength;
    if (resize) {
      allocate(f);
      lamps = upload(lamps, ptr+offset, cols*rows*16, GPUBufferUsage.STORAGE);
    }
    if (changed || resize) objects = upload(objects, start, bytes, GPUBufferUsage.VERTEX);
    actors = upload(actors, start+bytes, movingCount*64, GPUBufferUsage.VERTEX);
    const encoder = gpu.createCommandEncoder({label:'City'});
    let used = 0;
    function pass(colors, depth, loadColor = false, loadDepth = false) {
      return encoder.beginRenderPass({
        colorAttachments:colors.map(view => ({view, loadOp:loadColor?'load':'clear', storeOp:'store'})),
        depthStencilAttachment:depth && {view:depth, depthLoadOp:loadDepth?'load':'clear', depthClearValue:1, depthStoreOp:'store'}
      });
    }
    function bind(p, pipeline, resources, {jit=false, above=0, pavement=0, dx=0, dy=0, cut=0, res=f[20]} = {}) {
      const entries = Object.entries(resources).map(([binding,resource]) => ({binding:+binding,resource}));
      if (pipeline !== paste) {
        values.set([A,night,cell,f[64],jit?jx:0,jit?jy:0,above,pavement,dx,dy,cut,keep,strict,cols,rows,res],used/4);
        entries.push({binding:1,resource:{buffer:uniforms,offset:used,size:64}});
        used += stride;
      }
      p.setPipeline(pipeline);
      p.setBindGroup(0,gpu.createBindGroup({layout:pipeline.getBindGroupLayout(0),entries}));
    }
    function quad(targets, pipeline, resources, params, amount=1) {
      const p = pass(targets,undefined,amount<1);
      bind(p,pipeline,resources,params);
      if (pipeline === gather) p.setBlendConstant([amount,amount,amount,amount]);
      p.draw(3);
      p.end();
    }
    function draws(p, buffer, index) {
      p.setVertexBuffer(0,buffer);
      for (const i of [index,index+3]) p.draw(f[i+2],f[i],0,f[i+1]);
    }
    function soften(src,pair,i,cut=0) {
      quad([pair[0]],blur,{2:sampler,22:src},{dx:f[i],cut});
      quad([pair[1]],blur,{2:sampler,22:pair[0]},{dy:f[i+1]});
      return pair[1];
    }
    if (resize) {
      const p = pass(ground);
      bind(p,land,{});
      p.draw(3);
      p.setVertexBuffer(0,objects);
      for (const pavement of [1,0]) {
        bind(p,road,{},{pavement});
        p.draw(4,roads);
      }
      bind(p,splat,{3:{buffer:lamps}});
      p.draw(4,cols*rows);
      p.end();
    }
    if (changed || resize) {
      const p = pass([way]);
      bind(p,route,{});
      p.setVertexBuffer(0,objects);
      p.draw(4,tracks,0,roads);
      p.end();
      const glow = soften(way,halo,23);
      const haze = soften(glow,glare,25);
      soften(haze,wide,27);
      const h = pass(heights,topZ);
      bind(h,high,{2:sampler,9:ground[0]},{above:1});
      draws(h,objects,52);
      h.end();
    }
    if (lighting) {
      const scene = {2:sampler,3:{buffer:lamps},4:heights[0],5:heights[1],6:heights[2],7:ground[1],8:halo[1]};
      quad([lit],gather,scene,{res:f[41]},weight);
      const pre = pass([],z);
      bind(pre,depthOnly,{},{jit:true});
      draws(pre,objects,52);
      pre.end();
      const p = pass(picture,z,false,true);
      bind(p,city,{...scene,9:ground[0],10:lit,11:way,12:glare[1]},{jit:true});
      draws(p,objects,52);
      p.end();
      quad(next,settle,{17:picture[0],18:picture[1],19:history[0],20:history[1]});
      [history,next] = [next,history];
    }
    if (redraw) {
      const shine = soften(history[0],glint,29,f[31]);
      const fog = soften(shine,flare,32);
      quad([film],over,{2:sampler,13:history[1],14:wide[1],15:shine,16:fog,21:history[0]});
    }
    const p = pass([context.getCurrentTexture().createView()],z);
    bind(p,paste,{0:film});
    p.draw(3);
    bind(p,moving,{2:sampler,10:lit,13:history[1]});
    draws(p,actors,58);
    p.end();
    gpu.queue.writeBuffer(uniforms,0,values.buffer,0,used);
    gpu.queue.submit([encoder.finish()]);
    return {done:gpu.queue.onSubmittedWorkDone(), again:!!repeat};
  };
}

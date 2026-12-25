// WebGPU binding for the pass list, resources and shader module emitted by Blaze.
import {device,unavailable} from './device.js';

function pinch(canvas,wasm,invalidate) {
  function send(e,kind,value) {
    const r = canvas.getBoundingClientRect();
    const x = e.clientX == null ? 0 : 2*(e.clientX-r.left)/r.width-1;
    const y = e.clientY == null ? 0 : 1-2*(e.clientY-r.top)/r.height;
    if (wasm.sea_zoom(kind,value,x,y)) {
      e.preventDefault();
      invalidate();
    }
  }
  canvas.addEventListener('wheel',e => {
    if (e.ctrlKey) send(e,0,e.deltaY);
  },{passive:false});
  ['gesturestart','gesturechange','gestureend'].forEach((type,i) => {
    canvas.addEventListener(type,e => send(e,i+1,e.scale ?? 1),{passive:false});
  });
  addEventListener('blur',() => wasm.sea_zoom(3,1,0,0));
  canvas.addEventListener('keydown',e => {
    if (e.altKey || e.ctrlKey || e.metaKey) return;
    const kind = {'+':4,'=':4,'-':5,'0':6}[e.key];
    if (kind) send(e,kind,1);
  });
}

export function ocean(canvas,wasm,text,patch,invalidate) {
  const night = matchMedia('(prefers-color-scheme: dark)');
  const still = matchMedia('(prefers-reduced-motion: reduce)');
  let mouse = NaN, draw;
  canvas.addEventListener('pointermove',e => { mouse = e.clientX; });
  if (canvas.hasAttribute('data-pinch')) pinch(canvas,wasm,invalidate);
  addEventListener('scroll',() => { if (still.matches) invalidate(); },{passive:true});
  function packet(t,limit) {
    const r = canvas.getBoundingClientRect();
    const ptr = wasm.sea(t,canvas.clientWidth,canvas.clientHeight,+night.matches,+still.matches,mouse,
      Number(canvas.dataset.camera || 0),devicePixelRatio,limit,r.left,r.top,r.width,r.height,innerHeight);
    if (!ptr) throw Error('Render packet does not fit in the frame.');
    return JSON.parse(text(ptr));
  }
  async function mount() {
    try {
      const gpu = await device();
      const limit = gpu.limits.maxTextureDimension2D;
      const graph = packet(-1,limit);
      const paint = await renderer(gpu,canvas,wasm,graph,text(wasm.view(810,0,0,0,0)));
      draw = t => {
        const frame = packet(t,limit);
        if (frame.panel) patch(text(wasm.view(frame.panel,t,...frame.view)));
        paint(frame);
      };
      gpu.lost.then(() => { draw = null; mount(); });
      invalidate();
    } catch (error) {
      unavailable(canvas,error);
    }
  }
  mount();
  return t => { if (draw && canvas.clientWidth && canvas.clientHeight) draw(t); };
}

const stride = sizes => sizes.reduce((a,b) => a+b,0)*4;
function attributes(sizes,first,stepMode) {
  let offset = 0;
  return {arrayStride:stride(sizes),stepMode,attributes:sizes.map((n,i) => {
    const attr = {shaderLocation:i+first,offset,format:n===1?'float32':'float32x'+n};
    offset += n*4;
    return attr;
  })};
}

async function renderer(gpu,canvas,wasm,graph,code) {
  const module = gpu.createShaderModule({code});
  const format = navigator.gpu.getPreferredCanvasFormat();
  const targets = {}, samplers = {}, meshes = {}, pipes = {}, pending = [];
  const bytes = (ptr,n) => new Uint8Array(wasm.memory.buffer,ptr,n);
  const upload = size => gpu.createBuffer({size,usage:GPUBufferUsage.VERTEX|GPUBufferUsage.COPY_DST});
  for (const [name,[count,sizes,layout,source,total]] of Object.entries(graph.buffers)) {
    const size = count*stride(sizes);
    const buffer = upload(size);
    gpu.queue.writeBuffer(buffer,0,bytes(wasm[name](),size));
    const mesh = meshes[name] = {buffer,layouts:[attributes(sizes,0,'vertex')]};
    if (!layout) continue;
    mesh.layouts.push(attributes(layout,sizes.length,'instance'));
    mesh.update = t => {
      mesh.count = wasm[total](t);
      if (!mesh.count) return;
      const n = mesh.count*stride(layout);
      if (!mesh.instances || mesh.instances.size<n) {
        mesh.instances?.destroy();
        mesh.instances = upload(n*2);
      }
      gpu.queue.writeBuffer(mesh.instances,0,bytes(wasm[source](t),n));
    };
  }
  for (const [name,options] of Object.entries(graph.samplers)) {
    samplers[name] = gpu.createSampler({minFilter:'linear',magFilter:'linear',mipmapFilter:'linear',...options});
  }
  const samples = graph.samples;
  let screen;
  function texture([w,h,type,layers=1,mips=1,depth=false],count=1) {
    const usage = GPUTextureUsage.RENDER_ATTACHMENT | (count===1 ? GPUTextureUsage.TEXTURE_BINDING|GPUTextureUsage.COPY_SRC : 0);
    const tex = gpu.createTexture({size:[w,h,layers],format:type,mipLevelCount:mips,sampleCount:count,usage});
    const views = Array.from({length:layers},(_,layer) => Array.from({length:mips},(_,level) =>
      tex.createView({dimension:'2d',baseArrayLayer:layer,arrayLayerCount:1,baseMipLevel:level,mipLevelCount:1})));
    const z = depth ? gpu.createTexture({size:[w,h],format:'depth24plus',sampleCount:count,usage:GPUTextureUsage.RENDER_ATTACHMENT}) : null;
    return {tex,view:tex.createView(),views,z,depth:z && z.createView(),w,h};
  }
  for (const [name,spec] of Object.entries(graph.targets)) targets[name] = texture(spec);
  const depthFormat = 'depth24plus';
  function compile(name,[vertex,fragment,bindings,range,options={}],type,paired,count,depth) {
    if (pipes[name]) return;
    const [buffer,start,n,topology='triangle-list',factor=1] = graph.ranges[range] ?? [null,0,3];
    const mesh = meshes[buffer];
    const primitive = {topology,frontFace:options.face ?? 'ccw'};
    const targets = [{format:type}];
    if (paired) targets.push({format:type});
    if (options.blend) {
      const [srcFactor,dstFactor] = options.blend;
      const blend = {srcFactor,dstFactor};
      targets[0].blend = {color:blend,alpha:blend};
    }
    const spec = {label:name,layout:'auto',primitive,multisample:{count},
      vertex:{module,entryPoint:vertex,buffers:mesh?.layouts ?? []}};
    if (fragment) spec.fragment = {module,entryPoint:fragment,targets};
    if (depth) spec.depthStencil = {
      format:depthFormat,depthWriteEnabled:options.depth!==false && options.write!==false,
      depthCompare:options.depth===false?'always':'less-equal',depthBias:options.bias ?? 0,depthBiasSlopeScale:options.slope ?? 0
    };
    const pipe = pipes[name] = {mesh,start,n,factor,bindings,sources:options.sources ?? {}};
    pending.push(gpu.createRenderPipelineAsync(spec).then(pipeline => {
      pipe.pipeline = pipeline;
      if (bindings.length) pipe.layout = pipeline.getBindGroupLayout(0);
    }));
  }
  function prepare(steps) {
    for (const [op,target,draws,other] of steps) {
      if (op==='mips') {
        const type = targets[target].tex.format;
        compile('mip'+type,graph.mip,type,false,1,false);
      }
      if (op!=='draw') continue;
      const spec = graph.targets[target];
      const type = spec?.[2] ?? format;
      for (const [name] of draws) compile(name,graph.pipelines[name],type,!!other,target?1:samples,
        !target || type===depthFormat || !!spec[5]);
    }
  }
  prepare(graph.waves);
  prepare(graph.once);
  prepare(graph.passes);
  await Promise.all(pending);
  const context = canvas.getContext('webgpu');
  if (!context) throw Error('WebGPU canvas unavailable.');
  context.configure({device:gpu,format,alphaMode:'premultiplied'});

  // One upload per frame, aligned slices for each draw. Reuse bind groups
  // across frames when both their uniform offsets and texture views match.
  const alignment = gpu.limits.minUniformBufferOffsetAlignment/4;
  const row = Math.ceil(graph.floats/alignment)*alignment;
  function slots(steps) {
    return steps.reduce((n,[op,name,list]) =>
      n+(op==='group'?slots(graph[name]):op==='draw'?list.length:0),0);
  }
  const data = new Float32Array(row*(slots(graph.once)+slots(graph.passes)));
  const uniforms = gpu.createBuffer({size:data.byteLength,usage:GPUBufferUsage.UNIFORM|GPUBufferUsage.COPY_DST});
  function pack(array,values) {
    for (const name in values) {
      const field = graph.layout[name];
      if (!field) continue;
      const [at,step] = field, value = values[name];
      if (step) {
        for (let i=0;i<value.length;i++) array[at+4*Math.floor(i/step)+i%step] = value[i];
      } else if (typeof value==='number') array[at] = value;
      else array.set(value,at);
    }
  }
  const base = new Float32Array(row);
  pack(base,graph.defaults);
  let cursor, groups;
  function bind(pipe,pass,params) {
    if (!pipe.bindings.length) return;
    const index = cursor++;
    const offset = index*row;
    {
      data.set(base,offset);
      if (params) pack(data.subarray(offset,offset+row),params);
    }
    let group = groups[index];
    if (!group) {
      const entries = pipe.bindings.map(binding => {
        const key = pipe.sources[binding] ?? graph.bindings[binding];
        const resource = binding===0 ? {buffer:uniforms,offset:offset*4,size:graph.floats*4}
          : samplers[key] ?? targets[key].view;
        return {binding,resource};
      });
      group = gpu.createBindGroup({layout:pipe.layout,entries});
      groups[index] = group;
    }
    pass.setBindGroup(0,group);
  }

  // A layer at mip N only reads mip N-1. The two views never overlap.
  function levels(target) {
    if (target.levels) return target.levels;
    const levels = target.levels = [];
    const pipe = pipes['mip'+target.tex.format];
    for (const layer of target.views) for (let i=1;i<layer.length;i++) {
      const entries = pipe.bindings.map(binding => ({
        binding,resource:samplers[graph.bindings[binding]] ?? layer[i-1]
      }));
      const group = gpu.createBindGroup({layout:pipe.layout,entries});
      levels.push({pipe,group,view:layer[i]});
    }
    return levels;
  }
  const color = view => ({view,loadOp:'clear',storeOp:'store',clearValue:[0,0,0,0]});
  function attachment(name,other,layer=0) {
    const target = targets[name] ?? screen;
    const view = target.views[layer][0];
    const depthOnly = target.tex.format===depthFormat;
    const depth = depthOnly ? view : target.depth;
    const colorAttachments = depthOnly ? [] : [color(view)];
    if (other) colorAttachments.push(color(targets[other].views[layer][0]));
    if (!name) {
      colorAttachments[0].resolveTarget = context.getCurrentTexture().createView();
      colorAttachments[0].storeOp = 'discard';
    }
    const desc = {colorAttachments};
    if (depth) desc.depthStencilAttachment = {view:depth,depthLoadOp:'clear',depthClearValue:1,depthStoreOp:depthOnly?'store':'discard'};
    return desc;
  }

  const idle = [];
  let busy = 0;
  function read(encoder,name,callback,n,after) {
    if (busy>=3) return;
    const {tex,w,h} = targets[name];
    const buffer = idle.pop() ?? gpu.createBuffer({size:256,usage:GPUBufferUsage.COPY_DST|GPUBufferUsage.MAP_READ});
    encoder.copyTextureToBuffer({texture:tex},{buffer,bytesPerRow:256},[w,h]);
    busy++;
    after.push(() => buffer.mapAsync(GPUMapMode.READ).then(() => {
      wasm[callback](...new Float32Array(buffer.getMappedRange(),0,n));
      buffer.unmap();
      idle.push(buffer);
    },() => buffer.destroy()).finally(() => busy--));
  }

  function run(steps,encoder,frame,after) {
    for (const [op,name,list,other,layer] of steps) {
      if (op==='swap') [targets[name],targets[list]] = [targets[list],targets[name]];
      else if (op==='read') read(encoder,name,list,other,after);
      else if (op==='group') {
        pack(base,list);
        run(graph[name],encoder,frame,after);
        pack(base,frame);
      } else if (op==='mips') {
        for (const id of [name,list]) if (id) for (const {pipe,group,view} of levels(targets[id])) {
          const pass = encoder.beginRenderPass({colorAttachments:[color(view)]});
          pass.setPipeline(pipe.pipeline);
          pass.setBindGroup(0,group);
          pass.draw(3);
          pass.end();
        }
      } else if (op==='draw') {
        const pass = encoder.beginRenderPass(attachment(name,other,layer));
        for (const [key,params] of list) {
          const pipe = pipes[key], {mesh,n,factor,start} = pipe;
          const count = typeof n==='number'?n:frame[n];
          pass.setPipeline(pipe.pipeline);
          bind(pipe,pass,params);
          if (!count || mesh?.count===0) continue;
          if (mesh) pass.setVertexBuffer(0,mesh.buffer);
          if (mesh?.instances) pass.setVertexBuffer(1,mesh.instances);
          pass.draw(count*factor,mesh?.count ?? 1,start);
        }
        pass.end();
      } else throw Error('Unknown render command '+op);
    }
  }

  let first = true, parity = 0, cache;
  return frame => {
    const [w,h] = frame.view;
    if (screen?.w!==w || screen?.h!==h) {
      canvas.width = w;
      canvas.height = h;
      screen?.tex.destroy();
      screen?.z.destroy();
      screen = texture([w,h,format,1,1,true],samples);
      for (const [name,spec] of Object.entries(frame.targets)) {
        targets[name].tex.destroy();
        targets[name].z?.destroy();
        targets[name] = texture(spec);
      }
      cache = [[],[]];
    }
    for (const mesh of Object.values(meshes)) mesh.update?.(frame.pose);
    const encoder = gpu.createCommandEncoder();
    const after = [];
    cursor = 0;
    groups = first ? [] : cache[parity];
    pack(base,frame);
    if (first) run(graph.once,encoder,frame,after);
    run(graph.passes,encoder,frame,after);
    gpu.queue.writeBuffer(uniforms,0,data,0,cursor*row);
    gpu.queue.submit([encoder.finish()]);
    for (const collect of after) collect();
    parity ^= 1;
    first = false;
  };
}

// Both paths read the same mesh, camera and per-instance records from page-diagrams.
import {device} from './device.js';

let mesh;
const programs = new WeakMap();
const dark = matchMedia('(prefers-color-scheme: dark)');
const still = matchMedia('(prefers-reduced-motion: reduce)');

export function blockGraphics(canvas,w,text,patch,refresh) {
  const id = +canvas.dataset.surface;
  const source = i => text(w.view(i,0,0,0));
  mesh ??= JSON.parse(source(856));
  const stride = mesh.instance.reduce((a,b) => a+b,0);
  let paint, entered = false;
  function fallback() {
    const gl = canvas.getContext('webgl2',{alpha:true,premultipliedAlpha:true,antialias:true,powerPreference:'high-performance'});
    if (!gl) throw Error('The block diagrams need WebGPU or WebGL 2.');
    canvas.addEventListener('webglcontextlost',event => { event.preventDefault(); paint = null; });
    canvas.addEventListener('webglcontextrestored',() => { paint = webgl(gl,source); refresh(); });
    return webgl(gl,source);
  }
  async function bind() {
    try {
      const gpu = await device();
      if (!programs.has(gpu)) programs.set(gpu,compile(gpu,source(857)));
      const render = await programs.get(gpu);
      paint = render(canvas);
      gpu.lost.then(() => { paint = null; bind(); });
    } catch (error) {
      try { paint = fallback(); }
      catch (failure) { paint = () => { throw new AggregateError([error,failure],failure.message); }; }
    }
    refresh();
  }
  bind();
  dark.addEventListener('change',refresh);
  addEventListener('scroll',refresh,{passive:true});
  return (t,fresh) => {
    entered ||= fresh;
    if (!paint) return;
    const box = canvas.getBoundingClientRect();
    const ptr = w.block_stage(id,canvas.clientWidth,canvas.clientHeight,devicePixelRatio,
      box.top,box.height,innerHeight,+dark.matches,+still.matches,+entered);
    entered = false;
    patch(text(w.view(id,t,0,0)));
    const frame = new Float32Array(w.memory.buffer,ptr,10);
    const count = frame[6], width = frame[8], height = frame[9];
    if (canvas.width !== width) canvas.width = width;
    if (canvas.height !== height) canvas.height = height;
    canvas.style.cursor = frame[7] ? 'pointer' : '';
    paint(frame,new Float32Array(w.memory.buffer,ptr+frame.byteLength,count*stride));
  };
}

function webgl(gl,source) {
  function program(vertex,fragment) {
    const p = gl.createProgram();
    for (const [type,index] of [[gl.VERTEX_SHADER,vertex],[gl.FRAGMENT_SHADER,fragment]]) {
      const s = gl.createShader(type);
      gl.shaderSource(s,source(index));
      gl.compileShader(s);
      if (!gl.getShaderParameter(s,gl.COMPILE_STATUS)) throw Error(gl.getShaderInfoLog(s));
      gl.attachShader(p,s);
      gl.deleteShader(s);
    }
    gl.linkProgram(p);
    if (!gl.getProgramParameter(p,gl.LINK_STATUS)) throw Error(gl.getProgramInfoLog(p));
    const camera = gl.getUniformLocation(p,'camera'), paint = gl.getUniformLocation(p,'paint');
    const map = gl.getUniformLocation(p,'map');
    return frame => {
      gl.useProgram(p);
      gl.uniform4fv(camera,frame,0,4);
      if (paint) gl.uniform2fv(paint,frame,4,2);
      if (map) gl.uniform1i(map,0);
    };
  }
  const cast = program(850,851), paper = program(852,853), surface = program(854,855);
  const vao = gl.createVertexArray();
  gl.bindVertexArray(vao);
  let index = 0;
  function attributes(values,widths,rate) {
    const buffer = gl.createBuffer();
    gl.bindBuffer(gl.ARRAY_BUFFER,buffer);
    if (values) gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(values),gl.STATIC_DRAW);
    const stride = widths.reduce((a,b) => a+b,0);
    let offset = 0;
    for (const width of widths) {
      gl.enableVertexAttribArray(index);
      gl.vertexAttribPointer(index,width,gl.FLOAT,false,4*stride,4*offset);
      gl.vertexAttribDivisor(index,rate);
      offset += width;
      index++;
    }
  }
  attributes(mesh.vertices,mesh.vertex,0);
  attributes(null,mesh.instance,1);
  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,gl.createBuffer());
  gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,new Uint16Array(mesh.indices),gl.STATIC_DRAW);
  const size = mesh.shadow, target = gl.createFramebuffer(), depth = gl.createTexture();
  gl.bindTexture(gl.TEXTURE_2D,depth);
  gl.texStorage2D(gl.TEXTURE_2D,1,gl.DEPTH_COMPONENT24,size,size);
  for (const [k,v] of [[gl.TEXTURE_MIN_FILTER,gl.LINEAR],[gl.TEXTURE_MAG_FILTER,gl.LINEAR],
    [gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE],[gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE],
    [gl.TEXTURE_COMPARE_MODE,gl.COMPARE_REF_TO_TEXTURE],[gl.TEXTURE_COMPARE_FUNC,gl.LEQUAL]]) {
    gl.texParameteri(gl.TEXTURE_2D,k,v);
  }
  gl.bindFramebuffer(gl.FRAMEBUFFER,target);
  gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.TEXTURE_2D,depth,0);
  gl.drawBuffers([gl.NONE]);
  if (gl.checkFramebufferStatus(gl.FRAMEBUFFER) !== gl.FRAMEBUFFER_COMPLETE) throw Error('Could not allocate block shadows.');
  gl.enable(gl.CULL_FACE);
  return (frame,instances) => {
    const count = frame[6], width = frame[8], height = frame[9];
    gl.bufferData(gl.ARRAY_BUFFER,instances,gl.DYNAMIC_DRAW);
    gl.bindFramebuffer(gl.FRAMEBUFFER,target);
    gl.viewport(0,0,size,size);
    gl.enable(gl.DEPTH_TEST);
    gl.clear(gl.DEPTH_BUFFER_BIT);
    cast(frame);
    gl.drawElementsInstanced(gl.TRIANGLES,mesh.indices.length,gl.UNSIGNED_SHORT,0,count);
    gl.bindFramebuffer(gl.FRAMEBUFFER,null);
    gl.viewport(0,0,width,height);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.disable(gl.DEPTH_TEST);
    gl.bindVertexArray(null);
    paper(frame);
    gl.drawArrays(gl.TRIANGLES,0,mesh.paper);
    gl.enable(gl.DEPTH_TEST);
    gl.bindVertexArray(vao);
    surface(frame);
    gl.drawElementsInstanced(gl.TRIANGLES,mesh.indices.length,gl.UNSIGNED_SHORT,0,count);
  };
}

// One queue orders uploads and both passes for each canvas. The mesh, pipelines,
// uniforms and shadow map can be shared. Only the multisample targets depend on size.
async function compile(gpu,code) {
  const module = gpu.createShaderModule({code});
  const format = navigator.gpu.getPreferredCanvasFormat(), depth = 'depth24plus', samples = 4;
  let location = 0;
  function layout(widths,stepMode) {
    let arrayStride = 0;
    const attributes = widths.map(width => {
      const offset = arrayStride;
      arrayStride += 4*width;
      return {format:width === 1 ? 'float32' : 'float32x'+width,offset,shaderLocation:location++};
    });
    return {arrayStride,attributes,stepMode};
  }
  const buffers = [layout(mesh.vertex,'vertex'),layout(mesh.instance,'instance')];
  function pipeline(vertex,fragment,instanced) {
    return gpu.createRenderPipelineAsync({
      layout:'auto',vertex:{module,entryPoint:vertex,buffers:instanced ? buffers : []},
      fragment:fragment ? {module,entryPoint:fragment,targets:[{format}]} : undefined,
      primitive:{cullMode:'back'},
      depthStencil:{format:depth,depthWriteEnabled:instanced,depthCompare:instanced ? 'less' : 'always'},
      multisample:{count:fragment ? samples : 1}
    });
  }
  const [cast,paper,surface] = await Promise.all([
    pipeline('fromSun',null,true),pipeline('paper','shadow',false),pipeline('surface','finish',true)
  ]);
  function upload(data,usage) {
    const buffer = gpu.createBuffer({size:data.byteLength,usage:usage|GPUBufferUsage.COPY_DST});
    gpu.queue.writeBuffer(buffer,0,data);
    return buffer;
  }
  const vertices = upload(new Float32Array(mesh.vertices),GPUBufferUsage.VERTEX);
  const indices = upload(new Uint16Array(mesh.indices),GPUBufferUsage.INDEX);
  const frame = gpu.createBuffer({size:48,usage:GPUBufferUsage.UNIFORM|GPUBufferUsage.COPY_DST});
  const target = gpu.createTexture({size:[mesh.shadow,mesh.shadow],format:depth,
    usage:GPUTextureUsage.RENDER_ATTACHMENT|GPUTextureUsage.TEXTURE_BINDING}).createView();
  const sampler = gpu.createSampler({compare:'less-equal',magFilter:'linear',minFilter:'linear'});
  function groups(pipeline,lit) {
    const bind = (i,...resources) => gpu.createBindGroup({layout:pipeline.getBindGroupLayout(i),
      entries:resources.map((resource,binding) => ({binding,resource}))});
    const camera = bind(0,{buffer:frame}), shadows = lit && bind(1,target,sampler);
    return pass => {
      pass.setPipeline(pipeline);
      pass.setBindGroup(0,camera);
      if (lit) pass.setBindGroup(1,shadows);
    };
  }
  const light = groups(cast,false), ground = groups(paper,true), eye = groups(surface,true);
  let instances;
  function draw(pass,count) {
    pass.setVertexBuffer(0,vertices);
    pass.setVertexBuffer(1,instances);
    pass.setIndexBuffer(indices,'uint16');
    pass.drawIndexed(mesh.indices.length,count);
  }
  return canvas => {
    const context = canvas.getContext('webgpu');
    if (!context) throw Error('WebGPU canvas unavailable.');
    context.configure({device:gpu,format,alphaMode:'premultiplied'});
    let color, z;
    const attachment = format => gpu.createTexture({size:[canvas.width,canvas.height],format,
      sampleCount:samples,usage:GPUTextureUsage.RENDER_ATTACHMENT});
    return (header,data) => {
      if (!color || color.width !== canvas.width || color.height !== canvas.height) {
        color?.destroy();
        z?.destroy();
        color = attachment(format);
        z = attachment(depth);
      }
      gpu.queue.writeBuffer(frame,0,header);
      if (!instances || instances.size < data.byteLength) {
        instances?.destroy();
        instances = upload(data,GPUBufferUsage.VERTEX);
      } else gpu.queue.writeBuffer(instances,0,data);
      const commands = gpu.createCommandEncoder();
      const shadow = commands.beginRenderPass({colorAttachments:[],
        depthStencilAttachment:{view:target,depthLoadOp:'clear',depthClearValue:1,depthStoreOp:'store'}});
      light(shadow);
      draw(shadow,header[6]);
      shadow.end();
      const scene = commands.beginRenderPass({
        colorAttachments:[{view:color.createView(),resolveTarget:context.getCurrentTexture().createView(),
          loadOp:'clear',clearValue:[0,0,0,0],storeOp:'discard'}],
        depthStencilAttachment:{view:z.createView(),depthLoadOp:'clear',depthClearValue:1,depthStoreOp:'discard'}
      });
      ground(scene);
      scene.draw(mesh.paper);
      eye(scene);
      draw(scene,header[6]);
      scene.end();
      gpu.queue.submit([commands.finish()]);
    };
  };
}

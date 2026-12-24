// Bind the mesh and per-instance records produced by page-diagrams to WebGL 2.
// Every canvas owns a depth texture, shared by its shadow and surface passes.
let mesh;
const dark = matchMedia('(prefers-color-scheme: dark)');
const still = matchMedia('(prefers-reduced-motion: reduce)');

export function blockGraphics(canvas,w,text,patch,refresh) {
  const gl = canvas.getContext('webgl2',{alpha:true,premultipliedAlpha:true,antialias:true,powerPreference:'high-performance'});
  if (!gl) throw Error('The block diagrams need WebGL 2.');
  const bind = () => renderer(canvas,gl,w,text,patch);
  let paint = bind();
  canvas.addEventListener('webglcontextlost',event => { event.preventDefault(); paint = null; });
  canvas.addEventListener('webglcontextrestored',() => { paint = bind(); refresh(); });
  dark.addEventListener('change',refresh);
  addEventListener('scroll',refresh,{passive:true});
  return (t,entered) => paint?.(t,entered);
}

function renderer(canvas,gl,w,text,patch) {
  const id = +canvas.dataset.surface;
  const source = i => text(w.view(i,0,0,0));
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
  mesh ??= JSON.parse(source(856));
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
    return stride;
  }
  attributes(mesh.vertices,mesh.vertex,0);
  const stride = attributes(null,mesh.instance,1);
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
  return (t,entered) => {
    const box = canvas.getBoundingClientRect();
    const ptr = w.block_stage(id,canvas.clientWidth,canvas.clientHeight,devicePixelRatio,
      box.top,box.height,innerHeight,+dark.matches,+still.matches,+entered);
    patch(text(w.view(id,t,0,0)));
    const frame = new Float32Array(w.memory.buffer,ptr,10);
    const count = frame[6], width = frame[8], height = frame[9];
    if (canvas.width !== width) canvas.width = width;
    if (canvas.height !== height) canvas.height = height;
    canvas.style.cursor = frame[7] ? 'pointer' : '';
    gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(w.memory.buffer,ptr+frame.byteLength,count*stride),gl.DYNAMIC_DRAW);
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

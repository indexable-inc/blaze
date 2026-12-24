// Bind the mesh and per-instance records produced by page-diagrams to WebGL 2.
// Every canvas owns a depth texture, shared by its shadow and surface passes.
let mesh;
const dark = matchMedia('(prefers-color-scheme: dark)');
const still = matchMedia('(prefers-reduced-motion: reduce)');

export function blockGraphics(canvas,w,text,patch,refresh) {
  const id = +canvas.dataset.surface;
  const gl = canvas.getContext('webgl2',{alpha:true,premultipliedAlpha:true,antialias:true,powerPreference:'high-performance'});
  if (!gl) throw Error('The block diagrams need WebGL 2.');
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
  function attributes(values,widths,rate) {
    const buffer = gl.createBuffer();
    gl.bindBuffer(gl.ARRAY_BUFFER,buffer);
    if (values) gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(values),gl.STATIC_DRAW);
    const stride = widths.reduce((a,b) => a+b,0);
    let offset = 0, index = rate ? 2 : 0;
    for (const width of widths) {
      gl.enableVertexAttribArray(index);
      gl.vertexAttribPointer(index,width,gl.FLOAT,false,4*stride,4*offset);
      gl.vertexAttribDivisor(index,rate);
      offset += width;
      index++;
    }
  }
  attributes(mesh[0],[3,3],0);
  attributes(null,[3,3,2,4],1);
  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,gl.createBuffer());
  gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,new Uint16Array(mesh[1]),gl.STATIC_DRAW);
  const size = 2048, target = gl.createFramebuffer(), depth = gl.createTexture();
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
  dark.addEventListener('change',refresh);
  addEventListener('scroll',refresh,{passive:true});
  return (t,entered) => {
    const dpr = Math.min(devicePixelRatio || 1,2), box = canvas.getBoundingClientRect();
    const width = Math.max(2,Math.round(canvas.clientWidth*dpr));
    const height = Math.max(2,Math.round(canvas.clientHeight*dpr));
    if (canvas.width !== width) canvas.width = width;
    if (canvas.height !== height) canvas.height = height;
    const ptr = w.block_stage(id,width/height,box.top,box.height,innerHeight,+dark.matches,+still.matches,+entered);
    patch(text(w.view(id,t,width,height)));
    const frame = new Float32Array(w.memory.buffer,ptr,8);
    const count = frame[6];
    canvas.style.cursor = frame[7] ? 'pointer' : '';
    gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(w.memory.buffer,ptr+32,count*12),gl.DYNAMIC_DRAW);
    gl.bindFramebuffer(gl.FRAMEBUFFER,target);
    gl.viewport(0,0,size,size);
    gl.enable(gl.DEPTH_TEST);
    gl.clear(gl.DEPTH_BUFFER_BIT);
    cast(frame);
    gl.drawElementsInstanced(gl.TRIANGLES,mesh[1].length,gl.UNSIGNED_SHORT,0,count);
    gl.bindFramebuffer(gl.FRAMEBUFFER,null);
    gl.viewport(0,0,width,height);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.disable(gl.DEPTH_TEST);
    gl.bindVertexArray(null);
    paper(frame);
    gl.drawArrays(gl.TRIANGLES,0,3);
    gl.enable(gl.DEPTH_TEST);
    gl.bindVertexArray(vao);
    surface(frame);
    gl.drawElementsInstanced(gl.TRIANGLES,mesh[1].length,gl.UNSIGNED_SHORT,0,count);
  };
}

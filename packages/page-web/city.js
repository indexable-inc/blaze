// WebGL binding for page-city. Blaze owns the mesh, road graph, search,
// timing, controls, material programs and the fallback vector drawing.
export function cityGraphics(overlay,w,text,patch,refresh) {
  const canvas = overlay.previousElementSibling;
  const still = matchMedia('(prefers-reduced-motion: reduce)');
  const dark = matchMedia('(prefers-color-scheme: dark)');
  const gl = canvas.getContext('webgl2',{alpha:true,premultipliedAlpha:true});
  const vector=t=>patch(text(w.view(4,still.matches?-1:t,overlay.clientWidth,overlay.clientHeight)),overlay);
  if (!gl || !gl.getExtension('EXT_color_buffer_float')) return vector;
  const textureLimit=gl.getParameter(gl.MAX_TEXTURE_SIZE);
  const shaders = new Map();
  function shader(type,id) {
    if (shaders.has(id)) return shaders.get(id);
    const s = gl.createShader(type);
    gl.shaderSource(s,text(w.view(id,0,0,0)));
    gl.compileShader(s);
    if (!gl.getShaderParameter(s,gl.COMPILE_STATUS)) throw Error('City shader '+id+' '+gl.getShaderInfoLog(s));
    shaders.set(id,s);
    return s;
  }
  function program(vertex,fragment) {
    const p=gl.createProgram();
    gl.attachShader(p,shader(gl.VERTEX_SHADER,vertex));
    gl.attachShader(p,shader(gl.FRAGMENT_SHADER,fragment));
    gl.linkProgram(p);
    if (!gl.getProgramParameter(p,gl.LINK_STATUS)) throw Error(gl.getProgramInfoLog(p));
    const inputs=new Map();
    for(let i=0;i<gl.getProgramParameter(p,gl.ACTIVE_UNIFORMS);i++) {
      const {name,type}=gl.getActiveUniform(p,i);
      inputs.set(name,{type,location:gl.getUniformLocation(p,name)});
    }
    return values => {
      gl.useProgram(p);
      let unit=0;
      for(const [name,{type,location}] of inputs) {
        const v=values[name];
        if(type===gl.SAMPLER_2D) {
          gl.activeTexture(gl.TEXTURE0+unit);
          gl.bindTexture(gl.TEXTURE_2D,v);
          gl.uniform1i(location,unit++);
        } else if(type===gl.FLOAT_VEC2) gl.uniform2fv(location,v);
        else gl.uniform1f(location,v);
      }
    };
  }
  const land=program(870,871),road=program(872,873),route=program(872,874);
  const soft=program(870,875),high=program(876,877),light=program(870,878);
  const city=program(876,879),over=program(870,880),actors=program(876,882);
  const settle=program(870,883);
  for(const s of shaders.values()) gl.deleteShader(s);
  const vao=gl.createVertexArray(), objects=gl.createBuffer(),motion=gl.createBuffer();
  gl.bindVertexArray(vao);
  gl.bindBuffer(gl.ARRAY_BUFFER,objects);
  for(let i=0;i<4;i++) {
    gl.enableVertexAttribArray(i);
    gl.vertexAttribDivisor(i,1);
  }
  function draw(count,offset,vertices) {
    gl.bindVertexArray(vao);
    for(let i=0;i<4;i++) gl.vertexAttribPointer(i,4,gl.FLOAT,false,64,offset*64+i*16);
    gl.drawArraysInstanced(vertices?gl.TRIANGLES:gl.TRIANGLE_STRIP,0,vertices??4,count);
    gl.bindVertexArray(null);
  }
  const full=()=>gl.drawArrays(gl.TRIANGLES,0,3);
  const targets=[];
  const lampT=gl.createTexture();
  gl.bindTexture(gl.TEXTURE_2D,lampT);
  gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.NEAREST);
  gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.NEAREST);
  function target(width,height,n=1,depth=false,format=gl.RGBA16F) {
    const f=gl.createFramebuffer(), colors=[], attachments=[];
    gl.bindFramebuffer(gl.FRAMEBUFFER,f);
    for(let i=0;i<n;i++) {
      const t=gl.createTexture();
      gl.bindTexture(gl.TEXTURE_2D,t);
      gl.texStorage2D(gl.TEXTURE_2D,1,Array.isArray(format)?format[i]:format,width,height);
      for(const a of [gl.TEXTURE_WRAP_S,gl.TEXTURE_WRAP_T]) gl.texParameteri(gl.TEXTURE_2D,a,gl.CLAMP_TO_EDGE);
      gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR);
      gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.COLOR_ATTACHMENT0+i,gl.TEXTURE_2D,t,0);
      colors.push(t); attachments.push(gl.COLOR_ATTACHMENT0+i);
    }
    gl.drawBuffers(attachments);
    const z=depth?gl.createRenderbuffer():null;
    if(z) {
      gl.bindRenderbuffer(gl.RENDERBUFFER,z);
      gl.renderbufferStorage(gl.RENDERBUFFER,gl.DEPTH_COMPONENT24,width,height);
      gl.framebufferRenderbuffer(gl.FRAMEBUFFER,gl.DEPTH_ATTACHMENT,gl.RENDERBUFFER,z);
    }
    if(gl.checkFramebufferStatus(gl.FRAMEBUFFER)!==gl.FRAMEBUFFER_COMPLETE) throw Error('City framebuffer incomplete.');
    const result={width,height,colors,f,z};
    targets.push(result);
    return result;
  }
  function bind(t,weight=1) {
    gl.bindFramebuffer(gl.FRAMEBUFFER,t?.f??null);
    gl.viewport(0,0,t?.width??canvas.width,t?.height??canvas.height);
    if(t?.z) gl.enable(gl.DEPTH_TEST); else gl.disable(gl.DEPTH_TEST);
    if(weight<1) {
      gl.enable(gl.BLEND);
      gl.blendColor(0,0,0,weight);
      gl.blendFunc(gl.CONSTANT_ALPHA,gl.ONE_MINUS_CONSTANT_ALPHA);
    } else gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
  }
  function blur(src,pair,x,y,cut=0) {
    bind(pair[0]); soft({a:src,d:[x,0],cut}); full();
    bind(pair[1]); soft({a:pair[0].colors[0],d:[0,y],cut:0}); full();
    return pair[1].colors[0];
  }
  let ground,way,halo,glare,wide,heights,lit,picture,glint,flare,film,history,next;
  function allocate(width,height,pavementWidth,pavementHeight,mapWidth,mapHeight,sizes) {
    for(const t of targets) {
      t.colors.forEach(c=>gl.deleteTexture(c));
      if(t.z) gl.deleteRenderbuffer(t.z);
      gl.deleteFramebuffer(t.f);
    }
    targets.length=0;
    canvas.width=width;canvas.height=height;
    const pair=(x,y)=>[target(x,y),target(x,y)];
    ground=target(pavementWidth,pavementHeight,2,false,gl.RGBA8);
    way=target(width,height,1,false,gl.RGBA8);
    heights=target(mapWidth,mapHeight,3,true,[gl.RGBA16F,gl.RGBA8,gl.RGBA8]);
    // A bilinear height sample turns a vertical wall into a ramp.
    gl.bindTexture(gl.TEXTURE_2D,heights.colors[0]);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.NEAREST);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.NEAREST);
    const [lw,lh,hw,hh,gw,gh,ww,wh,sw,sh,fw,fh]=sizes;
    lit=target(lw,lh);
    picture=target(width,height,2,true);
    history=target(width,height,2);
    next=target(width,height,2);
    film=target(width,height,1,false,gl.RGBA8);
    halo=pair(hw,hh);glare=pair(gw,gh);wide=pair(ww,wh);glint=pair(sw,sh);flare=pair(fw,fh);
  }
  function scene(ptr,frame) {
    const [roads,tracks,count,A,night,,changed,,,x,y,lighting]=frame;
    const [offset,cols,rows,cell,,mapW,mapH,width,height,pavW,pavH,
      haloX,haloY,glareX,glareY,wideX,wideY,shineX,shineY,cut,fogX,fogY]=frame.subarray(12);
    const [resize,,,weight,keep,strict]=frame.subarray(34);
    const turn=frame[64],jit=[x,y];
    if(resize) allocate(width,height,pavW,pavH,mapW,mapH,frame.subarray(40,52));
    gl.bindBuffer(gl.ARRAY_BUFFER,objects);
    if(changed) gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(w.memory.buffer,ptr+frame.byteLength,(roads+tracks+count)*16),gl.DYNAMIC_DRAW);
    const solids=()=>{
      draw(...frame.subarray(52,55));
      draw(...frame.subarray(55,58));
    };
    if(resize) {
      gl.bindTexture(gl.TEXTURE_2D,lampT);
      gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA32F,cols,rows,0,gl.RGBA,gl.FLOAT,
        new Float32Array(w.memory.buffer,ptr+offset,cols*rows*4));
      gl.bindVertexArray(null);
      bind(ground); land({A}); full();
      road({A,lampT,pavement:1}); draw(roads,0);
      road({A,lampT,pavement:0}); draw(roads,0);
      gl.enable(gl.BLEND);gl.blendFunc(gl.ONE,gl.ONE);
      road({A,lampT,pavement:2});
      gl.drawArraysInstanced(gl.TRIANGLE_STRIP,0,4,cols*rows);
      gl.disable(gl.BLEND);
    }
    const [skin,data]=ground.colors;
    if(resize||changed) {
      bind(way);
      gl.enable(gl.BLEND);gl.blendEquation(gl.MAX);gl.blendFunc(gl.ONE,gl.ONE);
      route({A,lampT,pavement:0});draw(tracks,roads);
      gl.disable(gl.BLEND);gl.blendEquation(gl.FUNC_ADD);
      const h=blur(way.colors[0],halo,haloX,haloY);
      const g=blur(h,glare,glareX,glareY);
      blur(g,wide,wideX,wideY);
      bind(heights); high({A,skin,above:1,jit:[0,0]});solids();
    }
    const [tops,ups,sides]=heights.colors;
    const scene={A,lampT,cell,skin,data,tops,ups,sides,halo:halo[1].colors[0],glare:glare[1].colors[0],way:way.colors[0]};
    if(lighting) {
      bind(lit,weight);light({...scene,turn});full();
      gl.disable(gl.BLEND);
      bind(picture);
      gl.colorMask(false,false,false,false);
      high({A,skin,above:0,jit});solids();
      gl.colorMask(true,true,true,true);
      gl.depthFunc(gl.EQUAL);
      city({...scene,light:lit.colors[0],turn,jit,above:0});solids();
      gl.depthFunc(gl.LESS);
      bind(next);
      settle({now:picture.colors[0],now2:picture.colors[1],old:history.colors[0],old2:history.colors[1],keep,strict});full();
      [history,next]=[next,history];
    }
    const [col,more]=history.colors;
    const shine=blur(col,glint,shineX,shineY,cut);
    const fog=blur(shine,flare,fogX,fogY);
    bind(film);over({A,col,more,wide:wide[1].colors[0],shine,flare:fog,night});full();
  }
  let ms=0,previous,pending;
  dark.addEventListener('change',refresh);
  canvas.addEventListener('webglcontextlost',refresh);
  return t=>{
    if(gl.isContextLost()) { w.city_resize(0); return vector(t); }
    w.city_resize(overlay.clientWidth/Math.max(1,overlay.clientHeight));
    const start=performance.now();
    const searched=w.city_search();
    if(searched) ms=performance.now()-start;
    if(searched||!previous) {
      const markup=text(w.view(881,t,ms,0));
      if(markup!==previous) patch(previous=markup,overlay);
    }
    // Keep at most one expensive illumination pass queued on a slow GPU.
    // The transparent hit targets and pin positions still update immediately.
    if(pending) {
      if(gl.clientWaitSync(pending,0,0)===gl.TIMEOUT_EXPIRED) {
        requestAnimationFrame(refresh);
        return;
      }
      gl.deleteSync(pending);
      pending=null;
    }
    const ptr=w.city_stage(t,+dark.matches,+still.matches,overlay.clientWidth,overlay.clientHeight,devicePixelRatio||1,textureLimit);
    if(!ptr) throw Error('City mesh exceeds its frame buffer.');
    const frame=new Float32Array(w.memory.buffer,ptr,66);
    const [roads,tracks,count,A,night,,,moving]=frame;
    const [redraw,repeat]=frame.subarray(35);
    if(redraw) scene(ptr,frame);
    bind(null);
    soft({a:film.colors[0],d:[0,0],cut:0});full();
    gl.bindBuffer(gl.ARRAY_BUFFER,motion);
    gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(w.memory.buffer,ptr+frame.byteLength+(roads+tracks+count)*64,moving*16),gl.STREAM_DRAW);
    gl.enable(gl.DEPTH_TEST);
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE,gl.ONE_MINUS_SRC_ALPHA);
    actors({A,light:lit.colors[0],more:history.colors[1],night,above:0,jit:[0,0]});
    draw(...frame.subarray(58,61));
    draw(...frame.subarray(61,64));
    gl.disable(gl.BLEND);
    pending=gl.fenceSync(gl.SYNC_GPU_COMMANDS_COMPLETE,0);
    if(repeat) requestAnimationFrame(refresh);
  };
}

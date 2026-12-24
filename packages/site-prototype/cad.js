// An impeller as a field: negative inside, positive outside. Drawn by walking along each ray.
{
const c = document.querySelector('#cad canvas'), G = Stage.GL(c);
if (G) {
const { gl } = G;
const look = G.prog(`uniform float a,N,tw,ang,night;uniform vec2 jit,res;in vec2 v;out vec4 o;const float PI=3.14159265;
float hub(float r){return .075+.70*exp(-pow(r/.40,2.2)*1.15);}
float rim(float r){return .20+.60*exp(-pow(max(r-.40,0.)/.27,1.7));}
float smin(float x,float y,float k){float h=max(k-abs(x-y),0.)/k;return min(x,y)-h*h*k*.25;}
float fin(vec3 p,float r,float th,float off,float from){float sw=tw*(1.35*(r-.25)-.55*smoothstep(.30,.85,p.z)*smoothstep(.75,.25,r));float w=2.*PI/N,d=mod(th-sw-off+w*.5,w)-w*.5;float s=tw*1.35*r;float e=abs(d)*r/sqrt(1.+s*s)-mix(.021,.012,smoothstep(.1,.75,p.z));return max(max(e,(p.z-rim(r)+max(from-r,0.)*2.)*.6),max(r-.985,from-.05-r));}
float map(vec3 p){float r=length(p.xy);float h=hub(r),e=.001,s=(hub(r+e)-h)/e;float b=max(max((p.z-h)/sqrt(1.+s*s),r-1.),-p.z);b=max(b,p.z-.735);if(r>1.25||p.z>1.)return max(b,.05);
 float th=atan(p.y,p.x);float f=min(fin(p,r,th,0.,.20),fin(p,r,th,PI/N,.52));b=smin(b,f,.055);b=max(b,max(p.z-.86,-99.));
 float col=max(r-.155,abs(p.z-.42)-.36);b=smin(b,col,.03);b=max(b,.088+.02*smoothstep(.76,.785,p.z)-r);float key=max(abs(p.x)-.026,abs(p.y-.09)-.035);return max(b,-key);}
vec3 nor(vec3 p,float e){vec2 k=vec2(1,-1);return normalize(k.xyy*map(p+k.xyy*e)+k.yyx*map(p+k.yyx*e)+k.yxy*map(p+k.yxy*e)+k.xxx*map(p+k.xxx*e));}
float shadow(vec3 p,vec3 l){float r=1.,t=.025;for(int i=0;i<56;i++){float d=map(p+l*t);r=min(r,d*7./t);t+=clamp(d*.55,.007,.09);if(r<.004||t>2.2)break;}r=clamp(r,0.,1.);return r*r*(3.-2.*r);}
vec3 room(vec3 r,float b){float s=smoothstep(.30-b,.62+b,dot(r,normalize(vec3(-.75,.35,.95))));float t=smoothstep(.80-b,.90+b*.6,dot(r,normalize(vec3(.95,-.25,.55))));float g=smoothstep(-.25,.7,r.z);float slit=smoothstep(.10+b,.02,abs(r.y+.55+r.x*.15))*smoothstep(0.,.3,r.z);return vec3(.13,.137,.15)+vec3(.30,.31,.33)*g+vec3(1.30,1.26,1.20)*s+vec3(.75,.85,1.)*t*.8+slit*.35;}
void main(){vec2 u=(v*2.-1.+jit/res*2.)*vec2(a,1.);float T=.83;vec3 f=vec3(0,sin(T),-cos(T)),x=vec3(1,0,0),y=cross(x,f);vec3 e=vec3(0,0,.23)-f*6.4;vec3 d=normalize(f*5.0+x*u.x+y*u.y);
 float C=cos(ang),S=sin(ang);mat2 m=mat2(C,-S,S,C);vec3 l=normalize(vec3(-.62,.42,1.05));vec3 E=vec3(m*e.xy,e.z),D=vec3(m*d.xy,d.z),L=vec3(m*l.xy,l.z);
 float t=max((1.02-E.z)/D.z,0.),g=-E.z/D.z,h=1.;bool on=false;vec3 p;for(int i=0;i<130;i++){p=E+D*t;h=map(p);if(h<.0009){on=true;break;}t+=h*.62;if(t>g)break;}
 if(on){vec3 n=nor(p,.0012);float r=length(p.xy);float flatness=smoothstep(.6,.95,n.z);vec2 q=p.xy/max(r,1e-3);float cut=sin(r*330.);n=normalize(n+vec3(q*cut*.055*flatness*smoothstep(.17,.22,r),0.));
  float ao=0.,k=1.;for(int i=1;i<6;i++){float s=float(i)*.045;ao+=(s-map(p+n*s))*k;k*=.72;}ao=clamp(1.-ao*3.4,0.,1.);ao*=ao*.6+.4;
  vec3 R=reflect(D,n);vec3 W=vec3(transpose(m)*R.xy,R.z);float occ=clamp(map(p+R*.16)/.16,0.,1.);occ=mix(.22,1.,occ);float sh=shadow(p+n*.004,L);vec3 al=vec3(.90,.905,.915);float fr=pow(1.-max(dot(n,-D),0.),5.);
  vec3 k3=al*room(W,.26)*occ*mix(.45,1.,ao)*.72+al*.30*ao*(.4+.6*n.z)+al*max(dot(n,L),0.)*sh*.36+fr*.25*ao;k3+=pow(max(dot(R,L),0.),70.)*sh*.8;k3*=mix(1.,.9,night);k3=k3*(1.+k3*.15)/(1.+k3*.42)*1.22;o=vec4(pow(max(k3,0.),vec3(.86)),1.);}
 else{vec3 q=E+D*g;float r=length(q.xy);float s=1.;if(r<2.6)s=shadow(q+vec3(0,0,.002),L);float ao=smoothstep(.86,1.32,r);ao=mix(.35,1.,ao);float dim=1.-mix(.42,1.,s)*mix(.72,1.,ao);o=vec4(0,0,0,clamp(dim*mix(.95,1.25,night),0.,.92)*smoothstep(2.6,1.9,r)*smoothstep(0.,.10,min(min(v.x,1.-v.x),min(v.y,1.-v.y))));}}`);
const paste = G.prog(`uniform sampler2D t;in vec2 v;out vec4 o;void main(){o=texture(t,v);}`);
let sum = null, n = 0, ang = .3, speed = 3.4, was = '', twist = 58, blades = 7; const halton = (i, b) => { let f = 1, r = 0; while (i) { f /= b; r += f * (i % b); i = Math.floor(i / b); } return r - .5; };
const h = Stage.hand(c, { down() { Sound.play('strike', 'metal', .22 + Math.min(.4, Math.abs(speed) * .05), 1); speed = 0; c.style.cursor = 'grabbing'; }, up() { c.style.cursor = 'grab'; }, move(h) { if (!h.down) return; const s = h.y > .12 ? -1 : 1; ang += h.dx * 1.3 * s; speed = speed * .6 + h.dx * 1.3 * s * 60 * .4; } }); c.style.cursor = 'grab';
let swept = 0, turned = 0; Stage.swipe(c, (dx, dy, e) => { const r = c.getBoundingClientRect(), s = e.clientY - r.top < r.height * .44 ? -1 : 1; turned += dx * 1.3 * s; swept = performance.now(); part.touched = swept; });
const part = Stage.add('cad', { turn(v) { if (!v) Sound.bed('spin', 0); if (v && Math.abs(speed) < .4 && !Stage.still.matches) speed = 3.2; }, frame(dt) {
  const z = Stage.size(c, 2); if (z.changed || !sum) { sum?.free(); sum = G.half(z.w, z.h); n = 0; } if (Stage.still.matches && !h.down) speed = 0;
  Sound.bed('spin', Math.abs(speed) * Stage.close(c), Stage.knobs['cad.blades'] * 2); if (turned || performance.now() - swept < 90) { ang += turned; speed = speed * .6 + turned / Math.max(dt, .004) * .4; turned = 0; } else if (!h.down) { ang += speed * dt; speed *= Math.exp(-dt * 1.0); if (Math.abs(speed) < .03) speed = 0; } twist += (Stage.knobs['cad.twist'] - twist) * (1 - Math.exp(-dt * 14)); if (Math.abs(twist - Stage.knobs['cad.twist']) < .05) twist = Stage.knobs['cad.twist']; if (blades !== Stage.knobs['cad.blades']) { blades = Stage.knobs['cad.blades']; Sound.play('strike', 'metal', .16, .55 + blades * .05); }
  // While it stands still, each frame adds to the picture and the edges get clean. Then nothing is drawn at all.
  const now = [ang, twist, blades, Stage.dark.matches].join(); if (now !== was) { was = now; n = 0; } if (n >= 24) return; n++;
  gl.enable(gl.BLEND); gl.blendColor(0, 0, 0, 1 / n); gl.blendFunc(gl.CONSTANT_ALPHA, gl.ONE_MINUS_CONSTANT_ALPHA); G.to(sum); G.use(look, { a: z.a, N: blades, tw: twist * Math.PI / 180, ang: ang % (Math.PI * 2), night: +Stage.dark.matches, jit: n === 1 ? [0, 0] : [halton(n, 2), halton(n, 3)], res: [z.w, z.h] }); G.full();
  gl.disable(gl.BLEND); G.to(null); G.use(paste, { t: sum }); G.full();
} });
}
}

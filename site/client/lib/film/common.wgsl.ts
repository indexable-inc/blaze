/**
 * WGSL every pass shares (client/lib/film/renderer.ts builds the passes): the uniform block `u`, constants, hashes,
 * the camera ray, the sky-view and transmittance lookups, the Batch's lights (`lightAt`), the fullscreen vertex
 * stage (VS), and the noise bakes run once at start (tileable Perlin-Worley and Worley volumes, the 2D noise and its
 * mips).
 *
 * The uniform block: `u.v[n]` is a vec4f, packed each frame by `Gpu.draw` in renderer.ts (`set(n, x, y, z, w)`) from
 * the World and the camera. A new uniform takes a free slot in its module's reserved block and is set in `draw`;
 * slots 0..58 are taken and their free lanes (marked "free") may be used by the module named.
 *
 * | slot   | .x                    | .y                  | .z                   | .w                    | read by        |
 * |--------|-----------------------|---------------------|----------------------|-----------------------|----------------|
 * | 0      | eye x (m)             | eye y               | eye z                | time (s)              | all            |
 * | 1      | forward x             | forward y           | forward z            | tan(fov / 2)          | all            |
 * | 2      | right x               | right y             | right z              | aspect (w / h)        | all            |
 * | 3      | up x                  | up y                | up z                 | noise seed (frame)    | all            |
 * | 4      | render width (px)     | render height       | cloud width          | cloud height          | all            |
 * | 5      | toward the sun x      | y                   | z                    | sun strength          | sky, all       |
 * | 6      | sun tint r            | g                   | b                    | moon (1) or sun (0)   | sky            |
 * | 7      | region (Region index) | exposure            | free (post)          | history cut (1)       | all            |
 * | 8      | cloud base (m)        | cloud top           | coverage             | density               | clouds         |
 * | 9      | wind x                | wind z              | cloud kind           | clouds on             | clouds         |
 * | 10     | water level (m)       | swell               | water on             | clouds on             | water, scene   |
 * | 11     | aurora                | stars               | rain                 | fog density           | sky            |
 * | 12     | flash x               | flash y             | flash z              | flash strength        | sky, clouds    |
 * | 13     | grade tint r          | g                   | b                    | saturation            | post           |
 * | 14     | contrast              | vignette            | light shafts         | bloom                 | post           |
 * | 15     | terrain extent (m)    | terrain kind        | snowline (m)         | terrain max height    | terrain        |
 * | 16     | Batch objects         | Batch lights        | cloud features       | march steps           | scene, clouds  |
 * | 17..20 | cloud feature: x      | z                   | radius               | top (< 0: a hole)     | clouds         |
 * | 21     | sun on screen x (0..1)| sun on screen y     | sun visible          | fog scale height (m)  | post, sky      |
 * | 22     | calm water x          | calm z              | calm radius          | film grain            | water, post    |
 * | 23     | text burn x (0..1)    | text burn y         | radius               | darkening             | post           |
 * | 24..27 | view-projection matrix (columns)                                                     | clouds         |
 * | 28..31 | the last frame's view-projection matrix (reprojection)                               | clouds         |
 * | 32..55 | the Batch's 8 lights, 3 slots each (`lightAt`, `Batch.light` in world.ts)            | scene, clouds  |
 * | 56     | flare                 | colour fringe       | fade to black        | free (post)           | post           |
 * | 57     | pointer poke x        | y                   | z                    | strength              | scene          |
 * | 58     | jitter x (uv)         | jitter y            | offline (`hq()`)     | free (common)         | all            |
 * | 59     | free (common)                                                                        |                |
 * | 60..63 | reserved: sky (atmosphere, sun, stars, aurora, fog, weather)                         | sky.wgsl.ts    |
 * | 64     | show march steps      | (65..67 reserved: clouds)                                    | clouds.wgsl.ts |
 * | 68..71 | reserved: terrain                                                                    | terrain.wgsl.ts|
 * | 72     | the sea's clock (s)   | free                | free                 | free                  | water          |
 * | 73..75 | reserved: water                                                                      | water.wgsl.ts  |
 * | 76..83 | reserved: objects (forms and materials)                                              | objects.wgsl.ts|
 * | 84     | grade: shadows r      | g                   | b                    | split balance (0..1)  | post           |
 * | 85     | grade: highlights r   | g                   | b                    | black point           | post           |
 * | 86     | accent kept (0..1)    | sharpen             | letterbox aspect (0) | free (post)           | post           |
 * | 87     | halation (0..1)       | free (post)                                                        | post           |
 * | 88..91 | reserved: post (composite, shafts, bloom, lens, grade, tone map, present)            | post.wgsl.ts   |
 * | 92..95 | reserved: unassigned; ask before taking                                              |                |
 *
 * The other passes' own uniforms (the present pass's blend, the bloom levels' sizes, the bake's terrain) are
 * separate buffers, packed in renderer.ts next to their pass.
 */

export const COMMON = /* wgsl */ `
struct U { v: array<vec4f, 96> }
@group(0) @binding(0) var<uniform> u: U;
const PI = 3.14159265;
const INF = 1e9;
const RG = 6360.0;
const RT = 6460.0;
const RE = 6360000.0;
fn sat(x: f32) -> f32 { return clamp(x, 0.0, 1.0); }
fn sat3(x: vec3f) -> vec3f { return clamp(x, vec3f(0.0), vec3f(1.0)); }
fn remap(x: f32, a: f32, b: f32, c: f32, d: f32) -> f32 { return c + (x - a) / (b - a) * (d - c); }
fn luma(c: vec3f) -> f32 { return dot(c, vec3f(0.2126, 0.7152, 0.0722)); }
fn hash12(p: vec2f) -> f32 { var p3 = fract(vec3f(p.x, p.y, p.x) * 0.1031); p3 += dot(p3, p3.yzx + 33.33); return fract((p3.x + p3.y) * p3.z); }
fn hash13(p: vec3f) -> f32 { var p3 = fract(p * 0.1031); p3 += dot(p3, p3.zyx + 31.32); return fract((p3.x + p3.y) * p3.z); }
fn hash22(p: vec2f) -> vec2f { var p3 = fract(vec3f(p.x, p.y, p.x) * vec3f(0.1031, 0.103, 0.0973)); p3 += dot(p3, p3.yzx + 33.33); return fract((p3.xx + p3.yz) * p3.zy); }
fn hash33(p: vec3f) -> vec3f { var q = fract(p * vec3f(0.1031, 0.103, 0.0973)); q += dot(q, q.yxz + 33.33); return fract((q.xxy + q.yxx) * q.zyx); }
fn ign(px: vec2f, frame: f32) -> f32 { let p = px + 5.588238 * (frame % 64.0); return fract(52.9829189 * fract(dot(p, vec2f(0.06711056, 0.00583715)))); }
fn eye() -> vec3f { return u.v[0].xyz; }
fn tnow() -> f32 { return u.v[0].w; }
fn sunDir() -> vec3f { return u.v[5].xyz; }
fn region() -> i32 { return i32(u.v[7].x + 0.5); }
fn hq() -> bool { return u.v[58].z > 0.5; }
fn camRay(uv0: vec2f) -> vec3f {
  let uv = uv0 + u.v[58].xy;
  let ndc = uv * 2.0 - 1.0;
  let th = u.v[1].w;
  return normalize(u.v[1].xyz + u.v[2].xyz * ndc.x * th * u.v[2].w - u.v[3].xyz * ndc.y * th);
}
fn raySph(ro: vec3f, rd: vec3f, r: f32) -> vec2f {
  let b = dot(ro, rd); let c = dot(ro, ro) - r * r; let d = b * b - c;
  if (d < 0.0) { return vec2f(-1.0, -1.0); }
  let s = sqrt(d); return vec2f(-b - s, -b + s);
}
fn transUV(r: f32, mu: f32) -> vec2f {
  let H = sqrt(RT * RT - RG * RG);
  let rho = sqrt(max(r * r - RG * RG, 0.0));
  let disc = r * r * (mu * mu - 1.0) + RT * RT;
  let d = max(0.0, -r * mu + sqrt(max(disc, 0.0)));
  let dmin = RT - r; let dmax = rho + H;
  return vec2f((d - dmin) / (dmax - dmin), rho / H);
}
fn camR() -> f32 { return RG + max(u.v[0].y * 0.001, 0.002); }
fn skyUV(rd: vec3f) -> vec2f {
  let cr = camR();
  let vH = sqrt(max(cr * cr - RG * RG, 0.0));
  let beta = acos(clamp(vH / cr, -1.0, 1.0));
  let zh = PI - beta;
  let vza = acos(clamp(rd.y, -1.0, 1.0));
  var v = 0.0;
  if (vza < zh) { var c = vza / zh; c = sqrt(max(1.0 - c, 0.0)); v = (1.0 - c) * 0.5; }
  else { let c = sqrt(max((vza - zh) / beta, 0.0)); v = c * 0.5 + 0.5; }
  let s = sunDir();
  let s2 = s.xz / max(length(s.xz), 1e-5);
  let l = length(rd.xz);
  var ca = 1.0;
  if (l > 1e-5) { ca = dot(rd.xz / l, s2); }
  return vec2f(sqrt(clamp(0.5 - 0.5 * ca, 0.0, 1.0)), v);
}
fn hg(mu: f32, g: f32) -> f32 { let g2 = g * g; return (1.0 - g2) / (4.0 * PI * pow(max(1.0 + g2 - 2.0 * g * mu, 1e-4), 1.5)); }
fn lightAt(i: i32, p: vec3f) -> vec4f {
  let a = u.v[32 + i * 3]; let c = u.v[33 + i * 3]; let b = u.v[34 + i * 3];
  var q = a.xyz;
  if (c.w > 0.5) { let ba = b.xyz - a.xyz; q = a.xyz + ba * clamp(dot(p - a.xyz, ba) / max(dot(ba, ba), 1e-4), 0.0, 1.0); }
  return vec4f(q - p, a.w);
}
`;

export const VS = /* wgsl */ `
struct VO { @builtin(position) pos: vec4f, @location(0) uv: vec2f }
@vertex fn vs(@builtin(vertex_index) i: u32) -> VO {
  let p = vec2f(f32((i << 1u) & 2u), f32(i & 2u));
  var o: VO; o.pos = vec4f(p * 2.0 - 1.0, 0.0, 1.0); o.uv = vec2f(p.x, 1.0 - p.y); return o;
}
`;


export const NOISE_FNS = /* wgsl */ `
fn hash33(p: vec3f) -> vec3f { var q = fract(p * vec3f(0.1031, 0.103, 0.0973)); q += dot(q, q.yxz + 33.33); return fract((q.xxy + q.yxx) * q.zyx); }
fn wrap3(c: vec3f, per: f32) -> vec3f { return c - per * floor(c / per); }
fn worley3(p: vec3f, per: f32) -> f32 {
  let id = floor(p); let f = p - id; var md = 1.0;
  for (var z = -1; z <= 1; z++) { for (var y = -1; y <= 1; y++) { for (var x = -1; x <= 1; x++) {
    let o = vec3f(f32(x), f32(y), f32(z));
    let h = hash33(wrap3(id + o, per));
    let d = o + h - f; md = min(md, dot(d, d));
  } } }
  return 1.0 - sqrt(md);
}
fn grad3(c: vec3f, per: f32) -> vec3f { return normalize(hash33(wrap3(c, per) + 0.5) * 2.0 - 1.0 + 1e-4); }
fn perlin3(p: vec3f, per: f32) -> f32 {
  let i = floor(p); let f = p - i; let w = f * f * f * (f * (f * 6.0 - 15.0) + 10.0);
  let n000 = dot(grad3(i, per), f);
  let n100 = dot(grad3(i + vec3f(1.0, 0.0, 0.0), per), f - vec3f(1.0, 0.0, 0.0));
  let n010 = dot(grad3(i + vec3f(0.0, 1.0, 0.0), per), f - vec3f(0.0, 1.0, 0.0));
  let n110 = dot(grad3(i + vec3f(1.0, 1.0, 0.0), per), f - vec3f(1.0, 1.0, 0.0));
  let n001 = dot(grad3(i + vec3f(0.0, 0.0, 1.0), per), f - vec3f(0.0, 0.0, 1.0));
  let n101 = dot(grad3(i + vec3f(1.0, 0.0, 1.0), per), f - vec3f(1.0, 0.0, 1.0));
  let n011 = dot(grad3(i + vec3f(0.0, 1.0, 1.0), per), f - vec3f(0.0, 1.0, 1.0));
  let n111 = dot(grad3(i + vec3f(1.0, 1.0, 1.0), per), f - vec3f(1.0, 1.0, 1.0));
  return mix(mix(mix(n000, n100, w.x), mix(n010, n110, w.x), w.y), mix(mix(n001, n101, w.x), mix(n011, n111, w.x), w.y), w.z);
}
fn perlinFbm(p: vec3f, per: f32, oct: i32) -> f32 {
  var s = 0.0; var a = 0.5; var f = 1.0; var tot = 0.0;
  for (var i = 0; i < oct; i++) { s += a * perlin3(p * f, per * f); tot += a; a *= 0.5; f *= 2.0; }
  return clamp(s / tot * 1.4 + 0.5, 0.0, 1.0);
}
fn worleyFbm(p: vec3f, per: f32) -> f32 { return worley3(p, per) * 0.625 + worley3(p * 2.0, per * 2.0) * 0.25 + worley3(p * 4.0, per * 4.0) * 0.125; }
`;

export const NOISE3_CS = /* wgsl */ `
${NOISE_FNS}
override MODE: f32 = 0.0;
@group(0) @binding(0) var out3: texture_storage_3d<rgba8unorm, write>;
@compute @workgroup_size(4, 4, 4)
fn main(@builtin(global_invocation_id) id: vec3u) {
  let n = textureDimensions(out3).x;
  if (id.x >= n || id.y >= n || id.z >= n) { return; }
  let p = (vec3f(id) + 0.5) / f32(n);
  if (MODE < 0.5) {
    let pf = perlinFbm(p * 4.0, 4.0, 6);
    let wf = worleyFbm(p * 4.0, 4.0);
    let pw = clamp(wf + pf * (1.0 - wf) * 1.0 - (1.0 - pf) * 0.35, 0.0, 1.0);
    textureStore(out3, id, vec4f(pw, wf, worleyFbm(p * 8.0, 8.0), worleyFbm(p * 16.0, 16.0)));
  } else {
    textureStore(out3, id, vec4f(worleyFbm(p * 2.0, 2.0), worleyFbm(p * 4.0, 4.0), worleyFbm(p * 8.0, 8.0), 1.0));
  }
}
`;

export const NOISE2_CS = /* wgsl */ `
${NOISE_FNS}
@group(0) @binding(0) var out2: texture_storage_2d<rgba8unorm, write>;
@compute @workgroup_size(8, 8)
fn main(@builtin(global_invocation_id) id: vec3u) {
  let n = textureDimensions(out2).x;
  if (id.x >= n || id.y >= n) { return; }
  let p = vec3f((vec2f(id.xy) + 0.5) / f32(n), 0.0);
  textureStore(out2, id.xy, vec4f(perlinFbm(p * 4.0, 4.0, 6), worleyFbm(p * 8.0, 8.0), perlinFbm(p * 16.0 + vec3f(0.0, 0.0, 0.37), 16.0, 4), perlinFbm(p * 8.0 + vec3f(0.0, 0.0, 0.71), 8.0, 5)));
}
`;

/** One level of the 2D noise's mip chain from the level above: a box average of four texels. */
export const MIP_CS = /* wgsl */ `
@group(0) @binding(0) var src: texture_2d<f32>;
@group(0) @binding(1) var dst: texture_storage_2d<rgba8unorm, write>;
@compute @workgroup_size(8, 8)
fn main(@builtin(global_invocation_id) id: vec3u) {
  let n = textureDimensions(dst).x;
  if (id.x >= n || id.y >= n) { return; }
  let q = vec2i(id.xy) * 2;
  let c = textureLoad(src, q, 0) + textureLoad(src, q + vec2i(1, 0), 0) + textureLoad(src, q + vec2i(0, 1), 0) + textureLoad(src, q + vec2i(1, 1), 0);
  textureStore(dst, id.xy, c * 0.25);
}
`;

/** One level of a noise volume's mip chain from the level above: a box average of eight texels (the clouds read a
 * level by the length of their step, so billows too small for it fade to their mean instead of flickering). */
export const MIP3_CS = /* wgsl */ `
@group(0) @binding(0) var src: texture_3d<f32>;
@group(0) @binding(1) var dst: texture_storage_3d<rgba8unorm, write>;
@compute @workgroup_size(4, 4, 4)
fn main(@builtin(global_invocation_id) id: vec3u) {
  let n = textureDimensions(dst).x;
  if (id.x >= n || id.y >= n || id.z >= n) { return; }
  let q = vec3i(id) * 2;
  var c = vec4f(0.0);
  for (var i = 0; i < 8; i++) { c += textureLoad(src, q + vec3i(i & 1, (i >> 1) & 1, (i >> 2) & 1), 0); }
  textureStore(dst, id, c * 0.125);
}
`;

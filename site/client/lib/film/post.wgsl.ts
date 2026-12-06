/**
 * After the scene (client/lib/film/renderer.ts runs them): the composite of the clouds over the scene, the temporal
 * resolve (anti-aliasing over frames), light shafts, the anamorphic streak, bloom, the final pass (upscale, lens,
 * AgX tone map, the region's grade, vignette, grain, dither), the present pass that blends one chapter into the
 * next, and the offline accumulation. Uniform slots: see common.wgsl.ts; the grade's slots (84..87) are packed from
 * `World.grade` (client/lib/film/grade.ts).
 */
import { COMMON, VS } from './common.wgsl';

/** The bloom pyramid's levels (renderer.ts builds that many) and each coarser level's weight under the one before. */
export const BLOOM_LEVELS = 7;
const BLOOM_K = 0.9;
const BLOOM_NORM = (1 - BLOOM_K) / (1 - BLOOM_K ** BLOOM_LEVELS);

// What blooms: the part of a pixel brighter than white once exposed (e), with the very brightest (the sun, a lamp's
// core) held back so no single point floods the frame. The final pass takes the same share out of the picture, so
// bloom moves light and adds none.
const BLOOM_SRC = /* wgsl */ `
fn bloomSrc(c: vec3f, e: f32) -> vec3f {
  let x = c * e;
  let l = max(max(x.r, x.g), x.b);
  return x * smoothstep(0.8, 3.2, l) / (1.0 + l * 0.05) / e;
}
`;

// Catmull-Rom through five bilinear taps (the nine-tap form without its corners), kept within the taps' range so a
// very bright point rings no dark halo. Sharper than bilinear for an upscale or a reprojected history.
const CATROM = /* wgsl */ `
fn catrom(t: texture_2d<f32>, s: sampler, uv: vec2f) -> vec4f {
  let sz = vec2f(textureDimensions(t));
  let p = uv * sz; let c = floor(p - 0.5) + 0.5; let f = p - c;
  let w0 = f * (-0.5 + f * (1.0 - 0.5 * f));
  let w1 = 1.0 + f * f * (-2.5 + 1.5 * f);
  let w2 = f * (0.5 + f * (2.0 - 1.5 * f));
  let w3 = f * f * (-0.5 + 0.5 * f);
  let w12 = w1 + w2;
  let t0 = (c - 1.0) / sz; let t3 = (c + 2.0) / sz; let t12 = (c + w2 / w12) / sz;
  let a = textureSampleLevel(t, s, vec2f(t12.x, t0.y), 0.0);
  let b = textureSampleLevel(t, s, vec2f(t0.x, t12.y), 0.0);
  let m = textureSampleLevel(t, s, vec2f(t12.x, t12.y), 0.0);
  let d = textureSampleLevel(t, s, vec2f(t3.x, t12.y), 0.0);
  let e = textureSampleLevel(t, s, vec2f(t12.x, t3.y), 0.0);
  let wa = w12.x * w0.y; let wb = w0.x * w12.y; let wm = w12.x * w12.y; let wd = w3.x * w12.y; let we = w12.x * w3.y;
  let o = (a * wa + b * wb + m * wm + d * wd + e * we) / (wa + wb + wm + wd + we);
  return clamp(o, min(min(min(a, b), min(d, e)), m), max(max(max(a, b), max(d, e)), m));
}
`;

export const COMPOSITE_FS = /* wgsl */ `
${COMMON}
${VS}
@group(0) @binding(1) var sceneColor: texture_2d<f32>;
@group(0) @binding(2) var sceneDepth: texture_2d<f32>;
@group(0) @binding(3) var cloudTex: texture_2d<f32>;
@group(0) @binding(4) var cloudDepth: texture_2d<f32>;
@group(0) @binding(5) var glassTex: texture_2d<f32>;
@fragment fn fs(v: VO) -> @location(0) vec4f {
  let px = vec2i(v.pos.xy);
  let sc = textureLoad(sceneColor, px, 0).rgb;
  let d = min(textureLoad(sceneDepth, px, 0).r, 150000.0) * 0.001;
  let cs = vec2f(textureDimensions(cloudTex));
  // A depth-aware tent over the 4x4 nearest cloud texels: smooth, and no cloud bleeds over a nearer edge.
  let lc = v.uv * cs - 0.5;
  let b = floor(lc) - 1.0; let f = lc - floor(lc);
  var acc = vec4f(0.0); var wsum = 0.0;
  for (var j = 0; j < 16; j++) {
    let o = vec2f(f32(j % 4), f32(j / 4));
    let q = vec2i(clamp(b + o, vec2f(0.0), cs - 1.0));
    let dd = (o - 1.0 - f);
    let bw = max(1.45 - abs(dd.x), 0.0) * max(1.45 - abs(dd.y), 0.0);
    let cd = textureLoad(cloudDepth, q, 0).y;
    let w = bw * exp(-abs(log((cd + 0.01) / (d + 0.01))) * 6.0) + 1e-6;
    acc += textureLoad(cloudTex, q, 0) * w; wsum += w;
  }
  var c = acc / wsum;
  // The clouds come resolved at the scene's own scale (clouds.wgsl.ts CLOUD_RESOLVE_FS): taken as they are.
  if (all(vec2i(cs) == vec2i(textureDimensions(sceneColor)))) { c = textureLoad(cloudTex, px, 0); }
  // The glass in front: what is seen through it (scene and clouds alike) takes a faint cool tint.
  let g = textureLoad(glassTex, px, 0);
  let tint = mix(vec3f(1.0), vec3f(0.86, 0.93, 1.0), sat((1.0 - g.a) * 40.0));
  // Alpha marks the open sky (and the cloud against it): the only light the shafts may stream from.
  return vec4f((sc * c.a + c.rgb) * g.a * tint + g.rgb, step(149.5, d));
}
`;

// The temporal resolve: each frame is drawn through a ray moved within its pixel (slot 58), and here it joins the
// frames before it, found again through the scene's depth and the last frame's camera. What the history holds is
// kept within the colours now around the pixel (variance clipping), so a moving light leaves no trail and an edge
// uncovered this frame takes the new picture at once. Edges settle to many samples a pixel; fine noise (the marches'
// jitter) settles to its mean.
export const TAA_FS = /* wgsl */ `
${COMMON}
${VS}
@group(0) @binding(1) var cur: texture_2d<f32>;
@group(0) @binding(2) var depthT: texture_2d<f32>;
@group(0) @binding(3) var hist: texture_2d<f32>;
@group(0) @binding(4) var linS: sampler;
${CATROM}
fn tmw(c: vec3f) -> f32 { return 1.0 / (1.0 + max(max(c.r, c.g), c.b) * u.v[7].y); }
fn toY(c: vec3f) -> vec3f { return vec3f(dot(c, vec3f(0.25, 0.5, 0.25)), dot(c, vec3f(0.5, 0.0, -0.5)), dot(c, vec3f(-0.25, 0.5, -0.25))); }
fn fromY(c: vec3f) -> vec3f { return vec3f(c.x + c.y - c.z, c.x + c.z, c.x - c.y - c.z); }
@fragment fn fs(v: VO) -> @location(0) vec4f {
  let px = vec2i(v.pos.xy);
  let sz = vec2i(textureDimensions(cur));
  let c0 = textureLoad(cur, px, 0);
  if (hq() || u.v[7].w > 0.5) { return c0; }
  var m1 = vec3f(0.0); var m2 = vec3f(0.0); var dmin = 1e9;
  var mn = vec3f(1e9); var mx = vec3f(-1e9);
  for (var j = -1; j <= 1; j++) { for (var i = -1; i <= 1; i++) {
    let q = clamp(px + vec2i(i, j), vec2i(0), sz - 1);
    let s = textureLoad(cur, q, 0).rgb;
    let y = toY(s * tmw(s));
    m1 += y; m2 += y * y; mn = min(mn, y); mx = max(mx, y);
    // The nearest depth around: a thin near thing carries its own motion over its soft edge.
    dmin = min(dmin, textureLoad(depthT, q, 0).r);
  } }
  m1 /= 9.0;
  let sd = sqrt(max(m2 / 9.0 - m1 * m1, vec3f(0.0)));
  let lo = max(m1 - sd * 1.25, mn); let hi = min(m1 + sd * 1.25, mx);
  let ndc = v.uv * 2.0 - 1.0; let th = u.v[1].w;
  let rd = normalize(u.v[1].xyz + u.v[2].xyz * ndc.x * th * u.v[2].w - u.v[3].xyz * ndc.y * th);
  let pc = mat4x4f(u.v[28], u.v[29], u.v[30], u.v[31]) * vec4f(eye() + rd * dmin, 1.0);
  let puv = vec2f(pc.x, -pc.y) / pc.w * 0.5 + 0.5;
  if (pc.w <= 0.0 || any(puv < vec2f(0.0)) || any(puv > vec2f(1.0))) { return c0; }
  let h = catrom(hist, linS, puv);
  let hy0 = toY(h.rgb * tmw(h.rgb));
  let hy = clamp(hy0, lo, hi);
  let cy = toY(c0.rgb * tmw(c0.rgb));
  // Where the history had to be pulled far in, something moved or was uncovered: more of the new frame there.
  let a = clamp(0.1 + length(hy0 - hy) * 3.0, 0.1, 0.4);
  let o = max(fromY(mix(hy, cy, a)), vec3f(0.0));
  let res = o / max(1.0 - max(max(o.r, o.g), o.b) * u.v[7].y, 1e-5);
  return vec4f(res, mix(h.a, c0.a, 0.25));
}
`;

export const RAYS_FS = /* wgsl */ `
${COMMON}
${VS}
@group(0) @binding(1) var hdr: texture_2d<f32>;
@group(0) @binding(2) var linS: sampler;
// Light shafts: a radial march toward the sun over the open sky (the composite's alpha) brighter than white once
// exposed, fading with the pixel's distance from the sun, so only the sky around it streams through gaps in cloud and
// ridge; a lamp or a sunlit face on the ground never smears into a shaft. Only the part of the light that some
// occluder breaks is kept: a clear sky around the sun adds no veil over the frame.
@fragment fn fs(v: VO) -> @location(0) vec4f {
  let sp = u.v[21];
  if (sp.z < 0.01 || u.v[14].z <= 0.0) { return vec4f(0.0); }
  let asp = vec2f(u.v[2].w, 1.0);
  let pd = length((v.uv - sp.xy) * asp);
  let N = 40;
  let stp = (sp.xy - v.uv) / f32(N);
  let j = ign(v.pos.xy, u.v[3].w);
  var acc = vec3f(0.0); var open = 0.0; var dec = 1.0; var wsum = 0.0;
  let e = u.v[7].y;
  for (var i = 0; i < N; i++) {
    let q = v.uv + stp * (f32(i) + j);
    let h = textureSampleLevel(hdr, linS, q, 0.0);
    let c = min(h.rgb * e, vec3f(16.0));
    acc += max(c - vec3f(2.0), vec3f(0.0)) * h.a * dec;
    open += h.a * dec; wsum += dec;
    dec *= 0.97;
  }
  // The share of the way to the sun that is open sky: 1 under a clear sky (no shaft to see), less behind a ridge or
  // a cloud. The shafts are brightest where about half is covered.
  let k = open / wsum;
  let broken = 1.0 - smoothstep(0.55, 1.0, k) * 0.85;
  return vec4f(acc / f32(N) * broken * sp.z * exp(-pd * 2.6) / e, 1.0);
}
`;

// The anamorphic flare's source: what is far brighter than white, squeezed to an eighth of the width (each texel the
// box over its eight pixels, so a point does not flicker as it moves) and half the height.
export const STREAK_FS = /* wgsl */ `
${COMMON}
${VS}
@group(0) @binding(1) var hdr: texture_2d<f32>;
@fragment fn fs(v: VO) -> @location(0) vec4f {
  let sz = vec2i(textureDimensions(hdr));
  let e = u.v[7].y;
  var acc = vec3f(0.0);
  for (var i = 0; i < 8; i++) {
    for (var j = 0; j < 2; j++) {
      let q = clamp(vec2i(i32(v.pos.x) * 8 + i, i32(v.pos.y) * 2 + j), vec2i(0), sz - 1);
      let c = textureLoad(hdr, q, 0).rgb * e;
      let l = max(max(c.r, c.g), c.b);
      acc += c * smoothstep(4.0, 16.0, l) / (1.0 + l * 0.03);
    }
  }
  return vec4f(acc / (16.0 * e), 1.0);
}
// The streak itself: a long horizontal blur of that squeezed source, at its own small size: a tight core and a long
// faint tail (two exponentials), each of unit weight.
@fragment fn blur(v: VO) -> @location(0) vec4f {
  let sz = vec2i(textureDimensions(hdr));
  let q = vec2i(v.pos.xy);
  var acc = textureLoad(hdr, q, 0).rgb * (0.6 * 0.095 + 0.4 * 0.0165);
  for (var i = 1; i <= 64; i++) {
    let w = 0.6 * 0.095 * exp(-f32(i) * 0.2) + 0.4 * 0.0165 * exp(-f32(i) * 0.033);
    acc += (textureLoad(hdr, vec2i(clamp(q.x + i, 0, sz.x - 1), q.y), 0).rgb + textureLoad(hdr, vec2i(clamp(q.x - i, 0, sz.x - 1), q.y), 0).rgb) * w;
  }
  return vec4f(acc, 1.0);
}
`;

export const BLOOM_FS = /* wgsl */ `
${VS}
struct P { v: vec4f }
@group(0) @binding(0) var src: texture_2d<f32>;
@group(0) @binding(1) var linS: sampler;
@group(0) @binding(2) var<uniform> pr: P;
${BLOOM_SRC}
fn tap(uv: vec2f, o: vec2f) -> vec3f { return textureSampleLevel(src, linS, uv + o * pr.v.xy, 0.0).rgb; }
fn kw(c: vec3f) -> f32 { return 1.0 / (1.0 + max(max(c.r, c.g), c.b) * pr.v.w); }
@fragment fn down(v: VO) -> @location(0) vec4f {
  let uv = v.uv;
  let a = tap(uv, vec2f(-2.0, -2.0)); let b = tap(uv, vec2f(0.0, -2.0)); let c = tap(uv, vec2f(2.0, -2.0));
  let d = tap(uv, vec2f(-1.0, -1.0)); let e = tap(uv, vec2f(1.0, -1.0));
  let f = tap(uv, vec2f(-2.0, 0.0)); let g = tap(uv, vec2f(0.0, 0.0)); let h = tap(uv, vec2f(2.0, 0.0));
  let i = tap(uv, vec2f(-1.0, 1.0)); let j = tap(uv, vec2f(1.0, 1.0));
  let k = tap(uv, vec2f(-2.0, 2.0)); let l = tap(uv, vec2f(0.0, 2.0)); let m = tap(uv, vec2f(2.0, 2.0));
  if (pr.v.w > 0.0) {
    // The first level (pr.v.w is the exposure): each of the five boxes is weighed down by its own brightness before
    // they are joined, so one very bright pixel that comes and goes does not flash the whole bloom.
    let b0 = (d + e + i + j) * 0.25; let b1 = (a + b + f + g) * 0.25; let b2 = (b + c + g + h) * 0.25;
    let b3 = (f + g + k + l) * 0.25; let b4 = (g + h + l + m) * 0.25;
    let w0 = 0.5 * kw(b0); let w1 = 0.125 * kw(b1); let w2 = 0.125 * kw(b2); let w3 = 0.125 * kw(b3); let w4 = 0.125 * kw(b4);
    let o = (b0 * w0 + b1 * w1 + b2 * w2 + b3 * w3 + b4 * w4) / (w0 + w1 + w2 + w3 + w4);
    return vec4f(bloomSrc(o, pr.v.w), 1.0);
  }
  return vec4f(g * 0.125 + (a + c + k + m) * 0.03125 + (b + f + h + l) * 0.0625 + (d + e + i + j) * 0.125, 1.0);
}
@fragment fn up(v: VO) -> @location(0) vec4f {
  let uv = v.uv;
  var o = tap(uv, vec2f(0.0, 0.0)) * 4.0;
  o += (tap(uv, vec2f(-1.0, 0.0)) + tap(uv, vec2f(1.0, 0.0)) + tap(uv, vec2f(0.0, -1.0)) + tap(uv, vec2f(0.0, 1.0))) * 2.0;
  o += tap(uv, vec2f(-1.0, -1.0)) + tap(uv, vec2f(1.0, -1.0)) + tap(uv, vec2f(-1.0, 1.0)) + tap(uv, vec2f(1.0, 1.0));
  return vec4f(o / 16.0 * ${BLOOM_K}, 1.0);
}
`;

export const FINAL_FS = /* wgsl */ `
${COMMON}
${VS}
@group(0) @binding(1) var hdr: texture_2d<f32>;
@group(0) @binding(2) var bloom: texture_2d<f32>;
@group(0) @binding(3) var rays: texture_2d<f32>;
@group(0) @binding(4) var linS: sampler;
@group(0) @binding(5) var streak: texture_2d<f32>;
${CATROM}
${BLOOM_SRC}
const AGX_IN = mat3x3f(vec3f(0.842479062253094, 0.0423282422610123, 0.0423756549057051), vec3f(0.0784335999999992, 0.878468636469772, 0.0784336), vec3f(0.0792237451477643, 0.0791661274605434, 0.879142973793104));
const AGX_OUT = mat3x3f(vec3f(1.19687900512017, -0.0528968517574562, -0.0529716355144438), vec3f(-0.0980208811401368, 1.15190312990417, -0.0980434501171241), vec3f(-0.0990297440797205, -0.0989611768448433, 1.15107367264116));
fn agxCurve(x: vec3f) -> vec3f {
  let x2 = x * x; let x4 = x2 * x2;
  return 15.5 * x4 * x2 - 40.14 * x4 * x + 31.96 * x4 - 6.868 * x2 * x + 0.4298 * x2 + 0.1191 * x - 0.00232;
}
fn agx(c: vec3f) -> vec3f {
  var v = AGX_IN * max(c, vec3f(1e-10));
  v = clamp(log2(v), vec3f(-12.47393), vec3f(4.026069));
  v = (v + 12.47393) / 16.5;
  v = agxCurve(v);
  return AGX_OUT * v;
}
// A curve through (0,0), (p,p) and (1,1) with slope k at p: more contrast about the pivot, the blacks drawn down
// into a toe and the highlights rolled into a shoulder, neither clipped.
fn scurve(x: vec3f, p: f32, k: f32) -> vec3f {
  let lo = p * pow(max(x, vec3f(0.0)) / p, vec3f(k));
  let hi = 1.0 - (1.0 - p) * pow(max(1.0 - x, vec3f(0.0)) / (1.0 - p), vec3f(k));
  return select(hi, lo, x < vec3f(p));
}
fn vnoise(p: vec2f) -> f32 {
  let i = floor(p); let f = p - i; let w = f * f * (3.0 - 2.0 * f);
  return mix(mix(hash12(i), hash12(i + vec2f(1.0, 0.0)), w.x), mix(hash12(i + vec2f(0.0, 1.0)), hash12(i + vec2f(1.0, 1.0)), w.x), w.y);
}
// Film grain: fine noise with its own coarser average taken out (no clumps, no pattern), a new field 24 times a second.
fn grain(p: vec2f, seed: f32) -> f32 {
  let o = vec2f(seed * 37.31, seed * 91.7);
  return (vnoise(p + o) - 0.5) - 0.6 * (vnoise(p * 0.5 + o * 1.7 + 11.0) - 0.5);
}
@fragment fn fs(v: VO) -> @location(0) vec4f {
  let uv = v.uv;
  let asp = u.v[2].w;
  let ln = u.v[56];
  let e = u.v[7].y;
  let gs = u.v[84]; let gh = u.v[85]; let gx = u.v[86]; let gy = u.v[87];
  let rsz = vec2f(textureDimensions(hdr));
  let q = uv - 0.5;
  let qa = q * vec2f(asp, 1.0);
  // 0 in the middle, 1 in the corners.
  let r2 = dot(qa, qa) / (0.25 * (asp * asp + 1.0));
  // The picture, upscaled from the render size.
  var c = catrom(hdr, linS, uv).rgb;
  // The lens: a very slight lateral colour fringe (red out, blue in) in the outer part of the frame only.
  let ck = ln.y * r2 * r2;
  if (ck > 0.04) {
    let ca = q * ck * 0.0036;
    let m = smoothstep(0.04, 0.2, ck);
    c.r = mix(c.r, textureSampleLevel(hdr, linS, uv + ca, 0.0).r, m);
    c.b = mix(c.b, textureSampleLevel(hdr, linS, uv - ca, 0.0).b, m);
  }
  // Sharpening for the upscale: the ratio of a pixel to its near surround, pushed a little further and bounded (a
  // ratio, so it is the same at any exposure and draws no halo round a light).
  if (gx.y > 0.0) {
    let o = 0.8 / rsz;
    let b = textureSampleLevel(hdr, linS, uv + vec2f(o.x, o.y), 0.0).rgb + textureSampleLevel(hdr, linS, uv - vec2f(o.x, o.y), 0.0).rgb
      + textureSampleLevel(hdr, linS, uv + vec2f(o.x, -o.y), 0.0).rgb + textureSampleLevel(hdr, linS, uv + vec2f(-o.x, o.y), 0.0).rgb;
    let lc = luma(c); let lb = luma(b) * 0.25;
    c *= clamp(1.0 + gx.y * 2.0 * (lc - lb) / max(lc + lb, 1e-5), 0.8, 1.3);
  }
  // Bloom: a share of what is brighter than white leaves the pixel and comes back spread over the pyramid (no light
  // is added), warmed a little as it spreads, as film's halation is.
  let bk = min(u.v[14].w * 2.0, 0.6);
  let bl = textureSampleLevel(bloom, linS, uv, 0.0).rgb * ${BLOOM_NORM.toFixed(5)};
  c += (bl * mix(vec3f(1.0), vec3f(1.12, 0.94, 0.8), gy.x) - bloomSrc(c, e)) * bk;
  if (ln.x > 0.0) {
    // Anamorphic flare: the very brightest points also streak sideways, thin, long and faint, a touch cooler.
    c += textureSampleLevel(streak, linS, uv, 0.0).rgb * vec3f(0.8, 0.9, 1.0) * ln.x * 0.35;
  }
  let rs = 1.5 / vec2f(textureDimensions(rays));
  let ry = textureSampleLevel(rays, linS, uv + vec2f(rs.x, rs.y), 0.0).rgb + textureSampleLevel(rays, linS, uv - vec2f(rs.x, rs.y), 0.0).rgb
    + textureSampleLevel(rays, linS, uv + vec2f(rs.x, -rs.y), 0.0).rgb + textureSampleLevel(rays, linS, uv + vec2f(-rs.x, rs.y), 0.0).rgb;
  c += ry * 0.25 * u.v[14].z;
  c *= e;
  // The fade to black (the opening, before the spark lights the world).
  c *= 1.0 - ln.z;
  // Vignette: the lens's natural fall-off toward the corners, about half a stop at most.
  let vg = 1.0 + r2 * u.v[14].y * 0.55;
  c /= vg * vg;
  // A graduated filter over the lower part, where the captions sit: light text reads over snow and cloud.
  c *= 1.0 - 0.3 * smoothstep(0.6, 1.0, uv.y);
  // A scene's burn behind its own on-screen text.
  let bn = u.v[23];
  if (bn.w > 0.0) {
    let dq = (uv - bn.xy) * vec2f(asp * 0.5, 1.0) / bn.z;
    c *= 1.0 - bn.w * exp(-dot(dq, dq));
  }
  // Highlight roll-off: the brightest channel bends toward a ceiling just under the tone map's white while the
  // colour's ratios hold, so a lamp or the sun's surround keeps its hue instead of clipping to a white disc.
  let pk = max(max(c.r, c.g), c.b);
  if (pk > 2.5) { c *= (2.5 + 11.0 * (1.0 - exp(-(pk - 2.5) / 11.0))) / pk; }
  var m = clamp(agx(c), vec3f(0.0), vec3f(1.0));
  // The grade, on the formed picture. Contrast about middle grey with a toe and a shoulder; a black point.
  m = scurve(m, 0.42, 1.0 + u.v[14].x);
  m = max(m - gh.w, vec3f(0.0)) / (1.0 - gh.w);
  // Split toning: one colour drawn into the shadows and one into the highlights, the brightness left as it was.
  var l = luma(m);
  let ws = 1.0 - smoothstep(0.0, gs.w * 2.0, l);
  let wh = smoothstep(gs.w * 0.6, 1.0, l);
  m *= mix(vec3f(1.0), gs.rgb, ws) * mix(vec3f(1.0), gh.rgb, wh) * u.v[13].rgb;
  m *= l / max(luma(m), 1e-5);
  // Saturation; the accent (the spark's fire: orange) keeps its own while the rest of the palette is held back.
  let ch = m - l;
  let warm = sat(dot(ch, vec3f(0.712, -0.143, -0.687)) / max(length(ch), 1e-5));
  let keep = warm * warm * smoothstep(0.015, 0.09, length(ch)) * gx.x;
  m = l + ch * mix(u.v[13].w, max(u.v[13].w, 1.15), keep);
  m = clamp(m, vec3f(0.0), vec3f(1.0));
  // Grain: weighted by brightness (none in black, most in the lower mid-tones, little in the highlights).
  l = luma(m);
  let gp = uv * rsz * 1.5;
  let seed = floor(tnow() * 24.0);
  let gw = u.v[22].w * 7.5 * smoothstep(0.0, 0.12, l) * (1.0 - 0.75 * l);
  let g = grain(gp, seed);
  m += gw * (vec3f(g) * 0.85 + 0.15 * vec3f(grain(gp + 3.7, seed), g, grain(gp - 5.1, seed)));
  // Dither to the display's eight bits: triangular, a new pattern each frame.
  let f = u.v[3].w;
  m += (vec3f(ign(v.pos.xy, f), ign(v.pos.xy + 17.0, f), ign(v.pos.xy + 41.0, f)) + vec3f(ign(v.pos.xy + 71.0, f + 7.0), ign(v.pos.xy + 113.0, f + 7.0), ign(v.pos.xy + 157.0, f + 7.0)) - 1.0) / 255.0;
  // Letterbox: bars above and below when the grade asks for a wider picture than a landscape screen.
  if (gx.z > asp && asp > 1.2) {
    let half = 0.5 * asp / gx.z;
    m *= 1.0 - smoothstep(half - 0.0008, half + 0.0008, abs(q.y));
  }
  return vec4f(clamp(m, vec3f(0.0), vec3f(1.0)), 1.0);
}
`;

// The frame to the screen. Between chapters, the last frame of the place before (held) and the live one are blended
// by a `Blend`: both are drawn already tonemapped and graded, so each keeps its own look while they meet.
export const PRESENT_FS = /* wgsl */ `
${VS}
struct B { a: vec4f, b: vec4f, c: vec4f }
@group(0) @binding(0) var held: texture_2d<f32>;
@group(0) @binding(1) var live: texture_2d<f32>;
@group(0) @binding(2) var linS: sampler;
@group(0) @binding(3) var<uniform> bl: B;
// How far a match zooms into the held frame's light.
const ZM = 8.0;
fn sm(a: f32, b: f32, x: f32) -> f32 { return smoothstep(a, b, x); }
// Beyond its edges a frame continues as its mirror image (a zoomed-out frame never shows a hard border).
fn mirror(q: vec2f) -> vec2f { return 1.0 - abs(1.0 - fract(q * 0.5) * 2.0); }
// t seen zoomed z times about the screen point c, which shows the frame's point o; blurred toward c by the share k.
fn zoomed(t: texture_2d<f32>, uv: vec2f, c: vec2f, o: vec2f, z: f32, k: f32, j: f32) -> vec3f {
  var s = vec3f(0.0);
  for (var i = 0; i < 8; i++) {
    let f = 1.0 - k * (f32(i) + j) / 8.0;
    s += textureSampleLevel(t, linS, mirror(o + (uv - c) * f / z), 0.0).rgb;
  }
  return s * 0.125;
}
// t moved by -m (the camera turns along m), smeared along d.
fn slid(t: texture_2d<f32>, uv: vec2f, m: vec2f, d: vec2f, j: f32) -> vec3f {
  var s = vec3f(0.0);
  for (var i = 0; i < 12; i++) { s += textureSampleLevel(t, linS, uv + m + d * ((f32(i) + j) / 12.0 - 0.5), 0.0).rgb; }
  return s / 12.0;
}
fn turn(p: vec2f, c: vec2f, a: f32, asp: f32) -> vec2f {
  let q = (p - c) * vec2f(asp, 1.0);
  let cs = cos(a); let sn = sin(a);
  return c + vec2f(cs * q.x - sn * q.y, sn * q.x + cs * q.y) / vec2f(asp, 1.0);
}
// t turned by a about c, smeared over the angle w.
fn turned(t: texture_2d<f32>, uv: vec2f, c: vec2f, a: f32, w: f32, asp: f32, j: f32) -> vec3f {
  var s = vec3f(0.0);
  for (var i = 0; i < 12; i++) { s += textureSampleLevel(t, linS, turn(uv, c, -(a + w * ((f32(i) + j) / 12.0 - 0.5)), asp), 0.0).rgb; }
  return s / 12.0;
}
@fragment fn fs(v: VO) -> @location(0) vec4f {
  let uv = v.uv;
  let kind = i32(bl.a.x + 0.5);
  let p = clamp(bl.a.y, 0.0, 1.0);
  let asp = bl.a.z;
  let j = fract(sin(dot(v.pos.xy, vec2f(12.9898, 78.233))) * 43758.5453);
  var c = vec3f(0.0);
  if (kind == 1) {
    // A match: one continuous dive. The camera zooms into the held frame's light at \`src\`; out of that light the
    // live place opens as a growing disc, its own light at \`dst\` on the same point. The live place is drawn with a
    // lens that narrows as it lands (film-player.ts), so it goes on zooming in where the held zoom left off, and it
    // carries the light's glow as it opens: it comes out of the light, never a dark hole in it.
    let src = bl.b.xy; let dst = bl.b.zw;
    let T = exp(log(ZM) * sm(0.0, 1.0, p));
    let at = mix(src, dst, sm(0.3, 1.0, p));
    let r = length((uv - at) * vec2f(asp, 1.0));
    let R = 0.03 + 1.3 * pow(sm(0.05, 0.95, p), 2.0);
    let m = max(1.0 - sm(R * 0.45, R, r), sm(0.85, 1.0, p));
    let k = min(0.35, 1.4 * p * (1.0 - p));
    let a = zoomed(held, uv, at, src, T, k, j);
    // The live frame slides so its light meets the held one, but never far: a light off to the side (clamped to the
    // screen's edge) would slide the frame's mirrored edge into view.
    let sh = dst - at;
    let o = at + sh * min(1.0, 0.1 / max(length(sh * vec2f(asp, 1.0)), 1e-4));
    let b = zoomed(live, uv, at, o, 1.0, k * (1.0 - p) * 0.5, j);
    c = mix(a, b + a * 0.6 * (1.0 - sm(0.1, 0.8, p)), m);
  } else if (kind == 2) {
    // A whip: the camera turns fast along d; both frames smear along it and meet where the smear is longest.
    // The turn itself is quick (the middle 40% of the cut): the held frame eases into it, the live one eases out.
    let d = bl.c.xy;
    let q = sm(0.3, 0.7, p);
    let w = 0.4 * pow(sin(3.14159 * q), 4.0);
    let a = slid(held, uv, d * (0.05 * pow(sm(0.0, 0.3, p), 2.0) + 0.6 * q * q), d * w, j);
    let b = slid(live, uv, -d * (0.6 * pow(1.0 - q, 2.0) + 0.04 * pow(1.0 - sm(0.7, 1.0, p), 2.0)), d * w, j);
    c = mix(a, b, sm(0.46, 0.54, p));
  } else if (kind == 3) {
    // A bend: the picture swings about the held frame's subject and the live one swings in after it.
    let pv = bl.b.xy; let ang = bl.c.z;
    let w = ang * 0.6 * pow(sin(3.14159 * p), 2.0);
    let a = turned(held, uv, pv, ang * pow(sm(0.0, 0.6, p), 2.0), w, asp, j);
    let b = turned(live, uv, pv, -ang * pow(1.0 - sm(0.4, 1.0, p), 2.0), w, asp, j);
    c = mix(a, b, sm(0.4, 0.6, p));
  } else {
    c = mix(textureSampleLevel(held, linS, uv, 0.0).rgb, textureSampleLevel(live, linS, uv, 0.0).rgb, sm(0.0, 1.0, p));
  }
  return vec4f(c, 1.0);
}
`;

// Offline sub-frames: each tonemapped sub-frame is added into a linear accumulation at its weight, then shown.
export const ACC_FS = /* wgsl */ `
${VS}
struct P { v: vec4f }
@group(0) @binding(0) var src: texture_2d<f32>;
@group(0) @binding(1) var<uniform> pr: P;
@fragment fn fs(v: VO) -> @location(0) vec4f { return vec4f(textureLoad(src, vec2i(v.pos.xy), 0).rgb * pr.v.x, 1.0); }
@fragment fn show(v: VO) -> @location(0) vec4f { return vec4f(textureLoad(src, vec2i(v.pos.xy), 0).rgb, 1.0); }
`;

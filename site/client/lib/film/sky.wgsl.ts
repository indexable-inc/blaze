/**
 * The sky (client/lib/film/renderer.ts runs it): the atmosphere's transmittance table and sky-view table (single
 * scattering of Rayleigh, Mie and ozone, with an estimate of the light scattered more than once, which is most of a
 * twilight sky), and in the scene pass the sky's colour, the sun or moon, the stars, the Milky Way, the aurora, aerial
 * perspective (air and haze, with the sun's shafts through the haze between ridges), rain, and the planet far below.
 * Uniform slots: see common.wgsl.ts.
 */
import { COMMON } from './common.wgsl';

export const ATMO = /* wgsl */ `
const RAY_S = vec3f(5.802e-3, 13.558e-3, 33.1e-3);
const MIE_S = 3.996e-3;
const MIE_E = 4.40e-3;
const OZ_A = vec3f(0.650e-3, 1.881e-3, 0.085e-3);
fn dens(h: f32) -> vec3f { return vec3f(exp(-h / 8.0), exp(-h / 1.2), max(0.0, 1.0 - abs(h - 25.0) / 15.0)); }
`;

export const TRANS_CS = /* wgsl */ `
${ATMO}
@group(0) @binding(0) var outT: texture_storage_2d<rgba16float, write>;
const PI = 3.14159265;
const RG = 6360.0;
const RT = 6460.0;
fn raySph(ro: vec3f, rd: vec3f, r: f32) -> vec2f {
  let b = dot(ro, rd); let c = dot(ro, ro) - r * r; let d = b * b - c;
  if (d < 0.0) { return vec2f(-1.0, -1.0); }
  let s = sqrt(d); return vec2f(-b - s, -b + s);
}
@compute @workgroup_size(8, 8)
fn main(@builtin(global_invocation_id) id: vec3u) {
  let sz = textureDimensions(outT);
  if (id.x >= sz.x || id.y >= sz.y) { return; }
  let uv = (vec2f(id.xy) + 0.5) / vec2f(sz);
  let H = sqrt(RT * RT - RG * RG);
  let rho = H * uv.y;
  let r = sqrt(rho * rho + RG * RG);
  let dmin = RT - r; let dmax = rho + H;
  let d = dmin + uv.x * (dmax - dmin);
  var mu = 1.0;
  if (d > 0.0) { mu = clamp((H * H - rho * rho - d * d) / (2.0 * r * d), -1.0, 1.0); }
  let dir = vec3f(sqrt(max(1.0 - mu * mu, 0.0)), mu, 0.0);
  let ro = vec3f(0.0, r, 0.0);
  let tmax = raySph(ro, dir, RT).y;
  var od = vec3f(0.0);
  let N = 40;
  let dt = tmax / f32(N);
  for (var i = 0; i < N; i++) {
    let p = ro + dir * (f32(i) + 0.5) * dt;
    let dd = dens(length(p) - RG);
    od += (RAY_S * dd.x + vec3f(MIE_E * dd.y) + OZ_A * dd.z) * dt;
  }
  textureStore(outT, id.xy, vec4f(exp(-od), 1.0));
}
`;

export const SKY_CS = /* wgsl */ `
${COMMON}
${ATMO}
@group(0) @binding(1) var transTex: texture_2d<f32>;
@group(0) @binding(2) var clampS: sampler;
@group(0) @binding(3) var outSky: texture_storage_2d<rgba16float, write>;
fn trans(r: f32, mu: f32) -> vec3f { return textureSampleLevel(transTex, clampS, transUV(r, mu), 0.0).rgb; }
// The sun's light reaching radius r where the sun stands at the cosine muS from the zenith: its transmittance, and
// nothing below the planet's own edge (the earth's shadow, with a soft penumbra).
fn sunAtR(r: f32, muS: f32) -> vec3f {
  let muH = -sqrt(max(1.0 - (RG / r) * (RG / r), 0.0));
  return trans(r, muS) * smoothstep(muH - 0.006, muH + 0.004, muS);
}
@compute @workgroup_size(8, 8)
fn main(@builtin(global_invocation_id) id: vec3u) {
  let sz = textureDimensions(outSky);
  if (id.x >= sz.x || id.y >= sz.y) { return; }
  let uv = (vec2f(id.xy) + 0.5) / vec2f(sz);
  let cr = camR();
  let vH = sqrt(max(cr * cr - RG * RG, 0.0));
  let beta = acos(clamp(vH / cr, -1.0, 1.0));
  let zh = PI - beta;
  var vza = 0.0;
  if (uv.y < 0.5) { let c = 1.0 - 2.0 * uv.y; vza = zh * (1.0 - c * c); } else { let c = uv.y * 2.0 - 1.0; vza = zh + beta * c * c; }
  let cl = 1.0 - 2.0 * uv.x * uv.x;
  let sl = sqrt(max(1.0 - cl * cl, 0.0));
  let dir = vec3f(sin(vza) * cl, cos(vza), sin(vza) * sl);
  let s = sunDir();
  let sl3 = normalize(vec3f(length(s.xz) + 1e-5, s.y, 0.0));
  let ro = vec3f(0.0, cr, 0.0);
  let top = raySph(ro, dir, RT);
  let gnd = raySph(ro, dir, RG);
  var tmax = top.y;
  if (gnd.x > 0.0) { tmax = gnd.x; }
  let mu = dot(dir, sl3);
  let phR = 3.0 / (16.0 * PI) * (1.0 + mu * mu);
  let g = 0.8; let g2 = g * g;
  let phM = 3.0 / (8.0 * PI) * ((1.0 - g2) * (1.0 + mu * mu)) / ((2.0 + g2) * pow(1.0 + g2 - 2.0 * g * mu, 1.5));
  var L = vec3f(0.0);
  var T = vec3f(1.0);
  let N = 40;
  for (var i = 0; i < N; i++) {
    let a = f32(i) / f32(N); let b = f32(i + 1) / f32(N);
    let t0 = tmax * a * a; let t1 = tmax * b * b; let dt = t1 - t0;
    let p = ro + dir * (0.5 * (t0 + t1));
    let r = length(p);
    let d = dens(r - RG);
    let sR = RAY_S * d.x; let sM = MIE_S * d.y;
    let ext = sR + vec3f(MIE_E * d.y) + OZ_A * d.z;
    let up = p / r; let muS = dot(up, sl3);
    let ts = sunAtR(r, muS);
    // Light scattered more than once, estimated from the sunlight on the air overhead: a scale height up and in the
    // ozone layer. After sunset those are still lit while this point is in the earth's shadow, and their light,
    // twice through the ozone, is the deep blue of the blue hour.
    let over = ts * 0.35 + sunAtR(min(r + 7.0, RT - 0.5), muS) * 0.4 + sunAtR(min(r + 22.0, RT - 0.5), muS) * 0.25;
    let S = (sR * phR + sM * phM) * ts + (sR + sM) * over * 0.085;
    let tStep = exp(-ext * dt);
    L += T * (S - S * tStep) / max(ext, vec3f(1e-8));
    T *= tStep;
  }
  textureStore(outSky, id.xy, vec4f(L * 3.0, dot(T, vec3f(0.3333))));
}
`;

/** Scene pass: the sky seen along a ray, its light on things, stars, the Milky Way, aurora. */
export const SKY_SCENE = /* wgsl */ `
fn skyLum(rd: vec3f) -> vec3f { return textureSampleLevel(skyTex, clampS, skyUV(rd), 0.0).rgb * u.v[5].w; }
fn sunColorAt(p: vec3f) -> vec3f {
  let r = RG + max(p.y * 0.001, 0.0);
  let s = sunDir();
  let muH = -sqrt(max(1.0 - (RG / r) * (RG / r), 0.0));
  return textureSampleLevel(transTex, clampS, transUV(r, s.y), 0.0).rgb * smoothstep(muH - 0.01, muH + 0.006, s.y) * u.v[5].w * u.v[6].rgb;
}
fn skyAmb() -> vec3f { return skyLum(vec3f(0.0, 1.0, 0.0)) * 2.2 + skyLum(normalize(vec3f(sunDir().x, 0.15, sunDir().z))) * 0.5; }
fn auroraAmb() -> vec3f { return vec3f(0.05, 0.32, 0.2) * u.v[11].x * 0.06; }
// The angle one render pixel covers (radians).
fn pixelAngle() -> f32 { return 2.0 * u.v[1].w / u.v[4].y; }

// ---- stars: three layers of cells on the sky, from a few bright stars to a dust of faint ones. Each star is drawn
// no smaller than a pixel (and dimmer for it, so its light is the same at any size): none flickers as the camera turns.
fn starLayer(rd: vec3f, sc: f32, share: f32, gain: f32, dense: f32) -> vec3f {
  let p = rd * sc; let id = floor(p);
  let h = hash13(id + sc);
  let thr = 1.0 - share * dense;
  if (h < thr) { return vec3f(0.0); }
  let r3 = hash33(id + sc * 0.37 + 7.0);
  let d = p - (id + 0.5 + (r3 - 0.5) * 0.5);
  let s0 = 0.03;
  let sg = max(s0, 0.75 * pixelAngle() * sc);
  // Magnitudes: most of a layer's stars are near its faint end.
  let m = (h - thr) / (1.0 - thr);
  let b = gain * (0.12 + 2.4 * pow(m, 7.0)) * (s0 * s0) / (sg * sg);
  // Colour by temperature: a few orange giants, many white and blue-white.
  let k = r3.z;
  let col = mix(mix(vec3f(1.0, 0.62, 0.36), vec3f(1.0, 0.9, 0.76), smoothstep(0.0, 0.3, k)), vec3f(0.74, 0.84, 1.0), smoothstep(0.45, 1.0, k));
  // Scintillation: the air's, so only low in the sky, and stronger for the bright.
  let tw = 1.0 + (0.1 + 0.75 * exp(-max(rd.y, 0.0) * 7.0)) * sin(tnow() * (3.0 + 5.0 * r3.x) + r3.y * 40.0) * sin(tnow() * (1.3 + 2.0 * r3.y) + r3.x * 17.0);
  return col * b * tw * exp(-dot(d, d) / (2.0 * sg * sg));
}
// The Milky Way: x is the sine of the galactic latitude, lon the longitude. Returns its glow and, in w, how thick the
// field of faint stars is there.
fn milky(rd: vec3f) -> vec4f {
  let n = normalize(vec3f(0.25, 0.55, -0.8));
  let x = dot(rd, n);
  if (abs(x) > 0.6) { return vec4f(0.0, 0.0, 0.0, 1.0); }
  let t1 = normalize(cross(n, vec3f(0.0, 1.0, 0.0)));
  let t2 = cross(n, t1);
  let lon = atan2(dot(rd, t2), dot(rd, t1));
  let uv = vec2f(lon / (2.0 * PI), x);
  let a = n2(uv * vec2f(2.0, 2.6) + 0.13);
  let b = n2(uv * vec2f(7.0, 9.0) + 0.37);
  let c = n2(uv * vec2f(23.0, 29.0) + 0.71);
  // The bulge toward the centre (lon 0), the disc thinning away from it.
  let bulge = exp(-(lon * lon) / 0.5 - x * x / 0.02);
  let w = 0.1 + 0.07 * a.r + 0.05 * exp(-lon * lon / 1.2);
  let disc = exp(-x * x / (w * w));
  // Star clouds, and the dark lanes of dust that run along the plane a little off its middle.
  let clouds = (0.25 + 1.1 * a.a * b.r) * (0.7 + 0.6 * c.b);
  let lane = smoothstep(0.36, 0.6, b.a * 0.55 + c.r * 0.25 + a.g * 0.2) * exp(-pow((x - 0.015 - (a.r - 0.5) * 0.09) / (0.035 + 0.03 * b.g), 2.0));
  let glow = (disc * clouds + bulge * 1.4) * (1.0 - 0.88 * lane);
  let col = mix(vec3f(0.5, 0.6, 0.9), vec3f(1.0, 0.82, 0.62), sat(bulge * 1.2 + lane * 0.5 + (a.g - 0.5) * 0.5));
  return vec4f(col * glow * 0.045, 1.0 + 3.0 * disc * (1.0 - lane));
}
fn stars(rd: vec3f) -> vec3f {
  let mw = milky(rd);
  return mw.rgb + starLayer(rd, 46.0, 0.16, 5.0, 1.0) + starLayer(rd, 88.0, 0.22, 1.6, min(mw.w, 2.2)) + starLayer(rd, 150.0, 0.2, 0.55, mw.w);
}

// ---- aurora: curtains hanging from about 100 km to 300 km over the eye. A curtain stands where a slow, warped noise
// field over the ground crosses a level: a thin folded sheet. The ray is walked through the layer and each crossing
// between two steps is found and lit there, so a sheet far thinner than a step is neither missed nor speckled. Along the sheet run fine rays (a fast noise over the ground: vertical, since it
// does not change with height); bright rays reach higher. Green below, violet above, a thin rose hem.
fn auroraField(q: vec2f, t: f32) -> f32 {
  let w = textureSampleLevel(noise2, repS, q / 1300.0 + vec2f(t * 0.0009, t * 0.0003), 3.5).rb - 0.5;
  return textureSampleLevel(noise2, repS, (q + w * 340.0) / 1700.0 + vec2f(0.31, 0.17 + t * 0.0003), 3.5).a;
}
fn auroraLight(q: vec2f, hn: f32, s: f32, t: f32) -> vec3f {
  // Rays: two scales of a fast field, drifting along the sheet.
  let r1 = n2t(q / 41.0 + vec2f(t * 0.006, 0.0), s * 1000.0, 41000.0).b;
  let r2 = n2t(q / 157.0 - vec2f(t * 0.002, t * 0.001), s * 1000.0, 157000.0).r;
  let ray = sat(r1 * 2.6 - 0.85) * (0.15 + 1.7 * r2 * r2);
  let prof = smoothstep(0.0, 0.03, hn) * (exp(-hn * mix(9.0, 2.4, sat(ray * 1.2))) + 1.5 * exp(-hn * 45.0));
  let col = mix(vec3f(0.07, 1.0, 0.42), vec3f(0.85, 0.25, 1.6), smoothstep(0.06, 0.5, hn)) + vec3f(1.0, 0.2, 0.45) * exp(-hn * 70.0) * ray;
  return col * prof * (0.1 + 2.0 * ray);
}
fn aurora(rd: vec3f) -> vec3f {
  let amt = u.v[11].x;
  if (rd.y < 0.02 || amt <= 0.0) { return vec3f(0.0); }
  let t = tnow();
  let N = select(16, 48, hq());
  let inv = 1.0 / (rd.y + 0.05);
  let t0 = 95.0 * inv; let span = 190.0 * inv;
  let dir = rd.xz;
  // The oval: curtains stand in a ring some hundreds of km off, so they arc over the horizon and the zenith keeps
  // its stars. Only the part of the ray inside the ring is walked.
  let len = max(length(dir), 1e-3);
  let sa = max(t0, 230.0 / len); let sb = min(t0 + span, 840.0 / len);
  if (sb <= sa) { return vec3f(0.0); }
  let dt = (sb - sa) / f32(N);
  let jit = 0.3 + 0.4 * hash13(rd * 4096.0 + fract(u.v[3].w * 0.6180339) * 61.0);
  var c = vec3f(0.0);
  var s0 = sa + dt * (jit - 1.0);
  var b0 = auroraField(dir * s0, t);
  for (var i = 0; i < N; i++) {
    let s1 = sa + dt * (f32(i) + jit);
    let b1 = auroraField(dir * s1, t);
    let db = b1 - b0;
    // Two sheets (two levels of the field), and a faint wide veil about the first.
    for (var j = 0; j < 2; j++) {
      let lev = select(0.38, 0.635, j == 1);
      if ((b0 - lev) * (b1 - lev) < 0.0) {
        // Where the ray meets the sheet: the linear guess, then once more with the field read there (the field
        // bends between steps). All of the sheet's light is taken at that point: its thickness (a Gaussian of
        // width 1/60 in the field) over how fast the field changes along the ray.
        var sl = s0; var bl = b0; var sr = s1; var br = b1;
        let sm = mix(s0, s1, sat((lev - b0) / db));
        let bm = auroraField(dir * sm, t);
        if ((bm - lev) * (b0 - lev) > 0.0) { sl = sm; bl = bm; } else { sr = sm; br = bm; }
        let dd = select(br - bl, 1e-5, abs(br - bl) < 1e-5);
        let s = mix(sl, sr, sat((lev - bl) / dd));
        let I = min(1.7725 * (sr - sl) / (60.0 * abs(dd)), 1.5 * dt);
        let hn = sat((s - t0) / span);
        let dh = len * s;
        // Dark reaches of sky between the active parts of the oval.
        let gap = smoothstep(0.34, 0.56, textureSampleLevel(noise2, repS, dir * s / 2300.0 + vec2f(0.7, 0.2 + t * 0.0002), 3.0).r);
        let oval = smoothstep(230.0, 360.0, dh) * (1.0 - smoothstep(520.0, 840.0, dh)) * gap;
        c += auroraLight(dir * s, hn, s, t + f32(j) * 31.0) * I * oval * select(1.0, 0.3, j == 1);
      }
    }
    let hm = sat((0.5 * (s0 + s1) - t0) / span);
    let xv = (0.5 * (b0 + b1) - 0.38) * 9.0;
    c += vec3f(0.06, 0.55, 0.32) * exp(-xv * xv) * exp(-hm * 3.5) * smoothstep(0.0, 0.08, hm) * dt * 0.0025 * (1.0 - smoothstep(500.0, 1100.0, length(dir) * s1));
    s0 = s1; b0 = b1;
  }
  return c * smoothstep(0.02, 0.16, rd.y) * amt * 0.004;
}
fn skyColor(rd: vec3f, disk: bool) -> vec3f {
  let sk = textureSampleLevel(skyTex, clampS, skyUV(rd), 0.0);
  var c = sk.rgb * u.v[5].w;
  let up = sat(rd.y * 6.0 + 0.3);
  let st = u.v[11].y;
  if (st > 0.0) { c += stars(rd) * st * sk.a * up; }
  if (u.v[11].x > 0.0) { c += aurora(rd) * (0.35 + 0.65 * sk.a); }
  if (disk) {
    let s = sunDir();
    let mu = dot(rd, s);
    if (mu > 0.9) {
      // The angle from the disc's middle (its sine: exact where the cosine is too close to 1 to tell).
      let sa = length(cross(rd, s));
      let px = pixelAngle();
      if (u.v[6].w > 0.5) {
        // The moon: a disc with its maria, lit a little from one side, and a small halo.
        let R = 0.0085;
        let tx = normalize(cross(s, vec3f(0.0, 1.0, 0.0))); let ty = cross(tx, s);
        let d = vec2f(dot(rd, tx), dot(rd, ty)) / R;
        let z = sqrt(max(1.0 - dot(d, d), 0.0));
        let sea = n2(d * 0.21 + 0.4);
        let alb = (0.5 + 0.5 * smoothstep(0.35, 0.6, sea.r * 0.7 + sea.a * 0.3)) * (0.75 + 0.25 * z) * (0.7 + 0.3 * sat(0.6 + d.x * 0.5 + z * 0.3));
        c += vec3f(0.9, 0.93, 1.0) * (1.0 - smoothstep(1.0 - px / R, 1.0 + px / R, sa / R)) * alb * 2.4 * up;
        c += vec3f(0.5, 0.6, 0.9) * (exp(-sa / 0.02) * 0.05 + exp(-sa / 0.1) * 0.006);
      } else {
        // The sun: darker and redder toward its limb, through the air along this ray; then the bright air about it
        // (the aerosols' forward peak, finer than the sky table holds): a tight, soft glare and a faint wider one.
        let R = 0.0082;
        let r = RG + max(u.v[0].y * 0.001, 0.002);
        let tr = textureSampleLevel(transTex, clampS, transUV(r, rd.y), 0.0).rgb * u.v[5].w * u.v[6].rgb;
        let x = sa / R;
        let ml = sqrt(max(1.0 - x * x, 0.0));
        let limb = vec3f(1.0) - vec3f(0.5, 0.62, 0.78) * (1.0 - ml);
        c += tr * (1.0 - smoothstep(1.0 - px / R, 1.0 + px / R, x)) * limb * 900.0;
        c += tr * (exp(-sa / 0.011) * 7.0 + exp(-sa / 0.045) * 0.3);
      }
    }
  }
  return c;
}
fn envColor(rd: vec3f) -> vec3f {
  var c = skyColor(rd, true);
  if (i32(u.v[9].z + 0.5) == 2 && u.v[10].w > 0.5 && rd.y > 0.0) {
    let f = u.v[12];
    let base = vec3f(0.006, 0.008, 0.012) + vec3f(0.5, 0.55, 0.8) * f.w * 0.0004;
    c = mix(c, base, smoothstep(0.0, 0.15, rd.y));
  }
  return c;
}

`;

/** Scene pass: aerial perspective over whatever a ray hit. */
export const SKY_FOG = /* wgsl */ `
// ---- fog: the air (Rayleigh: what is far turns blue and what shines through it warm) and the haze that lies low (the
// region's fog density and scale height), which the sun lights from behind.
// The share of the haze along a ray that the sun reaches: a few points along it, each looking toward the sun for a
// ridge in the way. Between ridges the lit haze stands as shafts across the valley.
fn hazeSunShare(ro: vec3f, rd: vec3f, t: f32, H: f32) -> f32 {
  let s = sunDir();
  let maxH = u.v[15].w;
  let K = select(5, 20, hq());
  let tm = min(t, 22000.0);
  let j = hash13(rd * 3907.0 + fract(u.v[3].w * 0.6180339) * 47.0);
  var acc = 0.0; var ws = 0.0;
  for (var i = 0; i < K; i++) {
    let f = (f32(i) + j) / f32(K);
    let p = ro + rd * (tm * f);
    let w = exp(-max(p.y, 0.0) / H);
    var lit = 1.0;
    let dm = min((maxH - p.y) / max(s.y, 0.03), 16000.0);
    if (dm > 0.0) {
      for (var k = 0; k < 4; k++) {
        let q = p + s * (dm * (0.07 + 0.27 * f32(k) + 0.2 * fract(j * 7.0 + f32(i) * 0.37)));
        if (terr(q.xz).x > q.y) { lit = 0.0; break; }
      }
    }
    acc += lit * w; ws += w;
  }
  return acc / max(ws, 1e-6);
}
// The optical depth of a layer of scale height H (1 at sea level per metre) along the ray.
fn layerDepth(ro: vec3f, ry: f32, t: f32, H: f32) -> f32 {
  return max(H * exp(-max(ro.y, 0.0) / H) * (1.0 - exp(clamp(-t * ry / H, -40.0, 40.0))) / ry, 0.0);
}
fn fogApply(col: vec3f, ro: vec3f, rd: vec3f, t: f32) -> vec3f {
  let b = u.v[11].w;
  if (b <= 0.0) { return col; }
  let H = max(u.v[21].w, 10.0);
  let ry = select(rd.y, 1e-4, abs(rd.y) < 1e-4);
  let odM = b * layerDepth(ro, ry, t, H);
  let odR = vec3f(5.8e-6, 13.6e-6, 33.1e-6) * layerDepth(ro, ry, t, 8000.0);
  let TM = exp(-odM);
  let T = exp(-odR) * TM;
  let s = sunDir();
  let mu = dot(rd, s);
  // Airlight: the sky's own colour along the ray, low over the horizon.
  var L = col * T + skyLum(normalize(vec3f(rd.x, max(rd.y, 0.0) * 0.5 + 0.03, rd.z))) * 0.8 * (vec3f(1.0) - T);
  // The haze the sun lights: strongest looking toward it.
  let sunHaze = sunColorAt(ro + rd * min(t, 4000.0) * 0.5) * (hg(mu, 0.7) * 0.16 + 0.006) * (1.0 - TM);
  if (luma(sunHaze) > 1e-4) {
    var share = 1.0;
    if (u.v[15].y > 0.5 && u.v[6].w < 0.5 && s.y > 0.0 && dot(ro - eye(), ro - eye()) < 1.0) { share = hazeSunShare(ro, rd, t, H); }
    L += sunHaze * share;
  }
  // Lightning in the haze and rain: the flash's light scattered along the ray (a point light in a uniform haze).
  let f = u.v[12];
  if (f.w > 0.0) {
    let to = f.xyz - ro;
    let sp = dot(to, rd);
    let h = sqrt(max(dot(to, to) - sp * sp, 1.0)) + 60.0;
    let dn = b * exp(-max(min(ro.y, f.y), 0.0) / H);
    L += vec3f(0.75, 0.82, 1.0) * f.w * 4e5 * dn * 0.08 * (atan((t - sp) / h) + atan(sp / h)) / h;
  }
  return L;
}

`;

/** Scene pass: rain, and the ground far below from the sky and space regions. */
export const SKY_WEATHER = /* wgsl */ `
// ---- rain: shells of falling streaks about the eye, from single drops a few metres off to a fine hatch at fifty,
// each streak no thinner than a pixel (and dimmer for it); beyond them the rain is sheets, slanted veils that drift
// with the wind. All of it leans with the gusts and is lit by what is near: the lantern, the lightning, the sky.
fn inDome(p: vec3f) -> bool {
  let n = i32(u.v[16].x);
  for (var j = 0; j < n; j++) {
    let a = objs[j * 4];
    if (i32(a.w + 0.5) == 3 && length(p - a.xyz) < objs[j * 4 + 1].w) { return true; }
  }
  return false;
}
fn rain(ro: vec3f, rd: vec3f, tScene: f32) -> vec3f {
  var c = vec3f(0.0);
  let r = u.v[11].z;
  if (r <= 0.0) { return c; }
  let t = tnow();
  let px = pixelAngle();
  let amb = skyAmb() * 2.0 + vec3f(0.003, 0.004, 0.006);
  let az = atan2(rd.x, rd.z);
  let slant = 0.3 + 0.1 * sin(t * 0.7) + 0.05 * sin(t * 1.9 + 1.3);
  let N = select(6, 9, hq());
  for (var i = 0; i < N; i++) {
    let fi = f32(i);
    let dist = 3.0 * pow(1.75, fi);
    if (dist > tScene) { break; }
    let p = ro + rd * dist;
    if (inDome(p)) { continue; }
    let w = 0.05 * (1.0 + fi * 0.5);
    let len = 1.5 + 0.6 * fi;
    let x = az * dist + p.y * slant;
    let y = p.y + t * (10.0 + 2.0 * fract(fi * 0.618));
    let cell = vec2f(floor(x / w), floor(y / len));
    let h = hash22(cell + fi * 31.7);
    if (h.x > 0.6) {
      let lx = (fract(x / w) - 0.5 - (h.y - 0.5) * 0.6) * w;
      let ly = fract(y / len);
      let half = max(0.0025, 0.5 * px * dist);
      let core = exp(-lx * lx / (half * half)) * (0.0025 / half);
      let tail = 0.22 + 0.3 * h.y;
      let along = smoothstep(0.0, 0.05, ly) * (1.0 - smoothstep(tail * 0.4, tail, ly));
      c += (amb + lights(p, rd) * 1.2) * core * along * (0.16 - 0.012 * fi);
    }
  }
  for (var k = 0; k < 3; k++) {
    let fk = f32(k);
    let dist = 140.0 * pow(3.2, fk);
    if (dist > tScene) { break; }
    let p = ro + rd * dist;
    if (inDome(p)) { continue; }
    let el = rd.y / max(length(rd.xz), 0.25);
    let q = vec2f(az * (2.0 + fk) + el * slant + t * 0.004 * (1.0 + fk) + fk * 0.37, el * 0.12 - t * 0.012);
    let v = n2(q);
    let veil = smoothstep(0.42, 0.8, v.r * 0.6 + v.a * 0.4) * (0.5 + 0.5 * n2(vec2f(q.x * 9.0, q.y * 0.6 + 0.2)).b);
    c += (amb + lights(p, rd) * 1.2) * veil * 0.02 * exp(-max(p.y, 0.0) / 900.0);
  }
  return c * r;
}

// ---- the ground far below (the sky and space regions): sea, land and cloud beyond the volumetric layer, lit by the
// sun where it is day, by the twilight where the sun is just under the edge, and under the whole of the air.
fn planet(ro: vec3f, rd: vec3f) -> vec4f {
  let c = vec3f(ro.x, -RE, ro.z);
  let h = raySph(ro - c, rd, RE);
  if (h.x <= 0.0) { return vec4f(0.0, 0.0, 0.0, INF); }
  let p = ro + rd * h.x;
  let n = normalize(p - c);
  let s = sunDir();
  let mu = dot(n, s);
  let sunI = textureSampleLevel(transTex, clampS, transUV(RG + 0.001, mu), 0.0).rgb * smoothstep(-0.02, 0.03, mu) * u.v[5].w * u.v[6].rgb;
  // The sky's light on the ground there: the twilight's, where the sun is a little under its horizon.
  let dusk = smoothstep(-0.3, 0.02, mu);
  let amb = skyAmb() * (0.2 + 0.35 * dusk) + vec3f(0.0008, 0.001, 0.0018);
  // Land and sea: continents, then coasts.
  let l0 = n2(p.xz / 1400000.0 + 0.3); let l1 = n2t(p.xz / 230000.0 + 0.11, h.x, 230000.0);
  let landF = l0.a * 0.62 + l0.r * 0.2 + l1.r * 0.18;
  let land = smoothstep(0.515, 0.535, landF);
  let dry = smoothstep(0.4, 0.7, l1.a);
  let ground = mix(vec3f(0.018, 0.03, 0.014), vec3f(0.07, 0.055, 0.035), dry) * (0.7 + 0.6 * l1.b);
  // The sea: dark, and a mirror at the edge of the world: it carries the twilight's band and the sun's glint.
  let rf = reflect(rd, n);
  let fres = 0.02 + 0.98 * pow(1.0 - sat(dot(-rd, n)), 5.0);
  let glint = pow(max(dot(rf, s), 0.0), 220.0) * 6.0 * sunI * step(0.0, mu);
  let sea = vec3f(0.006, 0.016, 0.03) * (sunI * max(mu, 0.0) + amb) + (skyLum(normalize(vec3f(rf.x, abs(rf.y) + 0.01, rf.z))) * 0.7 + glint) * fres;
  var col = mix(sea, ground * (sunI * max(mu, 0.0) + amb), land);
  // Cloud seen from above: two scales, shaded from the side the light comes from.
  let wv = u.v[9].xy * tnow();
  let cq = (p.xz + wv) / 42000.0;
  let cf = vec2f(n2t(cq, h.x, 42000.0).r, n2t(cq * 0.23 + 0.4, h.x, 180000.0).a);
  let cov = sat(u.v[8].z + (cf.x * 0.65 + cf.y * 0.35 - 0.5) * 1.3);
  let cloud = smoothstep(0.32, 0.68, cov) * u.v[10].w * smoothstep(80000.0, 110000.0, h.x);
  if (cloud > 0.001) {
    let sh = normalize(s.xz + vec2f(1e-4, 0.0));
    let c2 = n2t(cq + sh * 0.035, h.x, 42000.0).r;
    let shade = sat(0.6 + (cf.x - c2) * 5.0);
    let top = vec3f(0.72) * (sunI * (0.25 + 0.75 * max(mu, 0.0)) * (0.35 + 0.9 * shade) + amb * (0.8 + 0.4 * cf.x));
    col = mix(col, top, cloud);
  }
  let sk = textureSampleLevel(skyTex, clampS, skyUV(rd), 0.0);
  return vec4f(sk.rgb * u.v[5].w + col * sk.a, h.x);
}
`;

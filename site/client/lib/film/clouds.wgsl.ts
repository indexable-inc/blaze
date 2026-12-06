/**
 * The clouds (client/lib/film/renderer.ts runs both passes).
 *
 * CLOUD_FS marches the volume at half the render scale, each frame through a different one of every 2x2 block's four
 * pixels. CLOUD_RESOLVE_FS builds the full picture from that and from the frames before it: a pixel marched this
 * frame joins its own history, the other three keep theirs, found again through the cloud's depth and held within
 * the colours marched around them this frame, so lightning shows at once and a moving edge leaves no trail. Offline
 * the march runs on every pixel and the resolve passes it through.
 *
 * The form. A cloud is a smooth shape (how far inside it a point lies, in metres) whose surface is pushed out and in
 * by Worley billows at three sizes, then eaten at the edge by finer Worley detail:
 *   - the layer (slot 8): kind 0 is a field of cumulus (flat bases, domed tops, gaps), kind 1 an unbroken sea of
 *     stratocumulus (domes and valleys), kind 2 a storm deck whose surface is its underside;
 *   - towers (slots 17..20, `World.features`): a cone under a domed head with three shoulder turrets, leaning
 *     downwind; a negative radius adds an anvil. The march reaches them by stepping the distance the shape allows.
 * The light: the sun through a short march (Beer's law in octaves for the light scattered many times, a two-lobe
 * phase function, less in-scatter at a surface seen from the sun's side), the towers' long shadows across the
 * layer, the sky by the surface's facing and by how deep in a crease it lies, the Batch's lights, the scene's
 * flash, and in a storm the lightning inside the deck and the towers. Slots: see common.wgsl.ts (64.x draws the march's step count instead; 65..67 are free).
 */
import { COMMON, VS } from './common.wgsl';

/** Which pixel of each 2x2 block the march takes this frame: the four in turn, diagonals first. */
const SUB = /* wgsl */ `
fn subOff() -> vec2i { let f = i32(u.v[3].w) & 3; return vec2i(select(0, 1, f == 1 || f == 2), select(0, 1, f == 1 || f == 3)); }
`;

export const CLOUD_FS = /* wgsl */ `
${COMMON}
${VS}
${SUB}
@group(0) @binding(1) var noise3: texture_3d<f32>;
@group(0) @binding(2) var detail3: texture_3d<f32>;
@group(0) @binding(3) var noise2: texture_2d<f32>;
@group(0) @binding(4) var skyTex: texture_2d<f32>;
@group(0) @binding(5) var transTex: texture_2d<f32>;
@group(0) @binding(6) var sceneDepth: texture_2d<f32>;
@group(0) @binding(7) var repS: sampler;
@group(0) @binding(8) var clampS: sampler;
// Extinction per metre at full density (the layer's density, slot 8.w, scales it).
const EXT = 0.02;
// The fringe of wisps round a cloud, in units of its soft depth.
const FRINGE = 1.3;
fn skyLum(rd: vec3f) -> vec3f { return textureSampleLevel(skyTex, clampS, skyUV(rd), 0.0).rgb * u.v[5].w; }
fn sunColorAt(alt: f32) -> vec3f {
  let r = RG + max(alt * 0.001, 0.0);
  let s = sunDir();
  let muH = -sqrt(max(1.0 - (RG / r) * (RG / r), 0.0));
  return textureSampleLevel(transTex, clampS, transUV(r, s.y), 0.0).rgb * smoothstep(muH - 0.01, muH + 0.006, s.y) * u.v[5].w * u.v[6].rgb;
}
// The volume's mip for a sample that stands for \`sc\` metres of a noise repeating every \`per\` metres.
fn lod3(sc: f32, per: f32) -> f32 { return max(log2(sc * 128.0 / per), 0.0); }
fn kindOf() -> i32 { return i32(u.v[9].z + 0.5); }
fn windDir() -> vec2f { return normalize(u.v[9].xy + vec2f(1e-3, 0.0)); }
// A tower's radius at a height above its base: wide at the foot, narrowing to the head.
fn towerR(R: f32, h: f32, hc: f32) -> f32 { return R * mix(1.25, 0.56, pow(sat(h / hc), 0.8)); }

// What a point is to the cloud. x: metres inside the billowed surface (negative outside; a ray may step a part of
// -x). soft: the depth over which the density rises. w: the billow there (0 in a crease, 1 on a crown). n: roughly
// outward. per, ea: the period and the depth (m) of the detail that eats the edge. lay: 1 in the layer, 0 in a tower.
struct Cf { x: f32, soft: f32, w: f32, n: vec3f, per: f32, ea: f32, lay: f32 }

struct Tw { x: f32, r: f32, n: vec3f, q: vec3f, th: f32, amp: f32 }
fn towers(p: vec3f, alt: f32) -> Tw {
  var o: Tw; o.x = -1e6; o.r = 1.0; o.n = vec3f(0.0, 1.0, 0.0); o.q = p; o.th = 0.0; o.amp = 1.0;
  let cb = u.v[8].x;
  let nf = i32(u.v[16].z);
  let wd = windDir();
  let h = alt - cb;
  for (var i = 0; i < nf; i++) {
    let f = u.v[17 + i];
    if (f.w <= 0.0) { continue; }
    let R = abs(f.z);
    let anvil = f.z < 0.0;
    let Hs = max(f.w - cb, R);
    let rel = p.xz - f.xy;
    let r0 = length(rel);
    let far = max(r0 - R * select(2.3, 4.6, anvil), max(h - Hs - 0.4 * R, -h - 0.4 * R));
    if (far > 0.0) { o.x = max(o.x, -(far + 0.45 * R)); continue; }
    let th = h / Hs;
    let tc = sat(th);
    let q = rel - wd * (R * 0.5 * tc * tc);
    let capR = 0.56 * R;
    let hc = Hs - capR;
    var sd = 0.0; var n = vec3f(0.0, 1.0, 0.0); var amp = 1.0;
    if (h > hc) {
      let d3 = vec3f(q.x, h - hc, q.y); let l = length(d3);
      sd = l - capR; n = d3 / max(l, 1.0);
    } else {
      let l = length(q);
      sd = (l - towerR(R, h, hc)) * 0.8; n = normalize(vec3f(q.x, 0.3 * l, q.y) + vec3f(0.0, 1.0, 0.0));
    }
    // Three shoulder turrets around the column, each a dome standing out of its side.
    let h0 = hash22(f.xy * 0.0137 + 3.1);
    for (var k = 0; k < 3; k++) {
      let fk = f32(k);
      let hk = hash22(f.xy * 0.0071 + fk * 17.3);
      let ang = 6.2832 * (h0.x + fk / 3.0 + (hk.x - 0.5) * 0.25);
      let hz = hc * (0.3 + 0.2 * fk + 0.12 * hk.y);
      let tr = R * (0.62 - 0.07 * fk);
      let c2 = vec2f(cos(ang), sin(ang)) * (towerR(R, hz, hc) * 0.8);
      let d3 = vec3f(q.x - c2.x, h - hz, q.y - c2.y);
      let l = length(d3);
      if (l - tr < sd) { sd = l - tr; n = d3 / max(l, 1.0); }
    }
    if (anvil) {
      // The anvil: a thin plate drawn downwind under the overshooting head, thinner toward its rim.
      let ha = Hs * 0.86;
      let ra = length(q - wd * R * 1.2);
      let Ra = R * 3.3;
      let half = Hs * 0.06 * (1.0 - 0.6 * sat(ra / Ra));
      let dv = vec2f(ra - Ra, abs(h - ha) - half);
      let sa = min(max(dv.x, dv.y), 0.0) + length(max(dv, vec2f(0.0))) - Hs * 0.012;
      if (sa < sd) { sd = sa; n = vec3f(0.0, sign(h - ha), 0.0); amp = 0.35; }
    }
    // A flat base.
    sd = max(sd, -h);
    if (-sd > o.x) { o.x = -sd; o.r = R; o.n = n; o.q = vec3f(q.x, h, q.y) + vec3f(f.x, 0.0, f.y) * 0.37; o.th = th; o.amp = amp; }
  }
  return o;
}
fn towerField(tw: Tw, fp: f32, sc: f32, cheap: bool) -> Cf {
  // The base is flat and sharper than the head.
  let bs = mix(0.12, 1.0, smoothstep(0.0, 0.12, tw.th));
  var o: Cf; o.x = tw.x; o.soft = max(0.03 * tw.r * bs, 1.5 * fp); o.w = 0.5; o.n = tw.n; o.per = max(0.12 * tw.r, 300.0); o.ea = 0.03 * tw.r * bs; o.lay = 0.0;
  let R = tw.r;
  if (tw.x < -0.45 * R) { return o; }
  // Billows three fifths of the radius across and their children, climbing slowly; on them (not for the light's
  // own samples) a second family a quarter the size. Only the octaves the volume holds well are read.
  let rise = vec3f(0.0, tnow() * 25.0, 0.0);
  let n4 = textureSampleLevel(noise3, repS, (tw.q - rise) / (2.4 * R), lod3(sc, 2.4 * R));
  var w = n4.g * 0.65 + n4.b * 0.35;
  let grow = smoothstep(-0.02, 0.1, tw.th) * tw.amp;
  o.x = tw.x + 0.42 * R * ((w - 0.45) + (n4.r - 0.5) * 0.4) * grow;
  if (!cheap && o.x > -0.2 * R) {
    let w2 = textureSampleLevel(noise3, repS, (tw.q - rise * 1.3) / (0.55 * R) + vec3f(0.31, 0.17, 0.73), lod3(sc, 0.55 * R)).g;
    o.x += 0.11 * R * (w2 - 0.45) * grow;
    w = mix(w, w2, 0.5);
  }
  o.w = w;
  return o;
}
// The layer. v > 0 where its weather map holds cloud.
fn layerField(p: vec3f, alt: f32, fp: f32, sc: f32, cheap: bool) -> Cf {
  var o: Cf; o.x = -1e6; o.soft = 80.0; o.w = 0.5; o.n = vec3f(0.0, 1.0, 0.0); o.per = 600.0; o.ea = 60.0; o.lay = 1.0;
  let cb = u.v[8].x; let ct = u.v[8].y;
  if (alt < cb - 60.0 || alt > ct + 60.0) { return o; }
  let thick = ct - cb;
  let kind = kindOf();
  let wind = u.v[9].xy * tnow();
  let wp = p + vec3f(wind.x, 0.0, wind.y);
  var hole = 0.0; var foot = 0.0; var gap = -1e6; var gapR = 1.0;
  let nf = i32(u.v[16].z);
  for (var i = 0; i < nf; i++) {
    let f = u.v[17 + i];
    let r0 = length(p.xz - f.xy);
    if (f.w > 0.0) { foot = max(foot, smoothstep(abs(f.z) * 2.0, abs(f.z) * 1.1, r0)); }
    else {
      hole = max(hole, smoothstep(f.z, f.z * 0.45, r0));
      if (0.72 * f.z - r0 > gap) { gap = 0.72 * f.z - r0; gapR = f.z; }
    }
  }
  let A = clamp(thick * 0.36, 120.0, 650.0);
  // A storm deck's hole is a shaft cut through it: well inside it there is nothing, and the wall is what is near.
  if (kind == 2 && gap > 0.12 * gapR + 1.2 * A) { o.x = -(gap - 0.12 * gapR - 1.2 * A) * 0.8 - 300.0; return o; }
  let lod = max(log2(sc / 82.0), 0.0);
  let wm = textureSampleLevel(noise2, repS, wp.xz / 42000.0, lod);
  let wc = textureSampleLevel(noise2, repS, wp.xz / 9000.0 + vec2f(0.37, 0.11), lod + 2.2);
  var v = u.v[8].z - 0.5 + (wm.r - 0.5) * 1.1 + (wm.g - 0.45) * 0.3 + (wc.g - 0.45) * 0.34;
  let hf = (alt - cb) / thick;
  var sd = 0.0; var flt = 1.0;
  if (kind == 2) {
    // A storm deck: what is seen is its underside, hanging lowest where the cloud is deepest; a tower stands on it.
    v = max(v, foot * 0.7 - 0.2);
    let baseH = cb + A * 0.5 + thick * select(0.25 - v * 3.0, 0.25 * (1.0 - sat(v * 2.5)), v > 0.0);
    sd = max((baseH - alt) * 0.6, alt - (ct - A * 0.5));
    // The hole's wall: a cliff of cloud the deck's height, its line wandering with the weather.
    if (gap > -1e5) { sd = max(sd, (gap + 0.24 * gapR * (wm.r - 0.5)) * 0.8); }
    o.n = vec3f(0.0, -1.0, 0.0);
  } else {
    var ht = 0.0;
    if (kind == 1) { ht = mix(0.4, 1.0, smoothstep(-0.32, 0.3, v)) - hole * 1.6; }
    else { v -= hole * 2.0; ht = select(v * 3.0, min(sqrt(sat(v * 2.2)), v * 5.0), v > 0.0); }
    let topH = cb + select(thick, thick - A * 0.55, ht > 0.0) * ht;
    sd = max((alt - topH) * 0.6, cb - alt);
    flt = 0.12 + 0.88 * smoothstep(0.0, 0.3, hf);
  }
  let n4 = textureSampleLevel(noise3, repS, wp / 7500.0 + vec3f(0.0, tnow() * 0.0004, 0.0), lod3(sc, 7500.0));
  var w = n4.g * 0.65 + n4.b * 0.35;
  o.x = A * ((w - 0.45) + (n4.r - 0.5) * 0.5) * flt - sd;
  o.soft = max(min(clamp(thick * 0.05, 30.0, 90.0), 16.0 + 22.0 * fp), 1.5 * fp);
  if (!cheap && o.x > -0.5 * A) {
    // A second family of billows a quarter the size, while a pixel still holds them.
    let w2 = textureSampleLevel(noise3, repS, wp / 1900.0 + vec3f(0.31, 0.17 + tnow() * 0.001, 0.73), lod3(sc, 1900.0)).g;
    o.x += 0.4 * A * (w2 - 0.45) * flt;
    o.ea = 0.16 * A;
    w = mix(w, w2, 0.5);
  }
  o.w = w;
  return o;
}
// fp: a pixel's width there (the surface is never sharper). sc, scL: the metres the sample stands for in a tower
// and in the layer (the noise is read no finer). cheap: without the small billows (the light's own samples).
fn cloudField(p: vec3f, fp: f32, sc: f32, scL: f32, cheap: bool) -> Cf {
  let e = eye();
  let dx = p.xz - e.xz;
  let alt = p.y + dot(dx, dx) / (2.0 * RE);
  var c = layerField(p, alt, fp, scL, cheap);
  if (i32(u.v[16].z) > 0) {
    let tw = towers(p, alt);
    if (tw.x > min(c.x, -1.0) - 0.5 * tw.r) {
      let t = towerField(tw, fp, sc, cheap);
      if (t.x > c.x) { c = t; }
    } else if (tw.x > c.x) { c.x = tw.x; }
  }
  return c;
}
// Density (0..1) from the depth inside: a core, and round it a thin fringe where the detail leaves wisps.
fn densOf(x: f32, soft: f32, wisp: f32) -> f32 {
  let core = sat(x / soft);
  let fr = sat(1.0 + x / (FRINGE * soft));
  return max(core * core * (3.0 - 2.0 * core), fr * fr * 0.05 * wisp);
}
fn layerRoots(oy: f32, dy: f32, k: f32, H: f32) -> vec3f {
  let c = oy - H;
  if (k < 1e-12) {
    if (abs(dy) < 1e-9) { return vec3f(-1.0, -1.0, 0.0); }
    let t = -c / dy;
    return vec3f(t, 1e12, 1.0);
  }
  let disc = dy * dy - 4.0 * k * c;
  if (disc < 0.0) { return vec3f(-1.0, -1.0, 0.0); }
  let sq = sqrt(disc);
  let q = -0.5 * (dy + select(-sq, sq, dy >= 0.0));
  let a = q / k; let b = c / q;
  return vec3f(min(a, b), max(a, b), 1.0);
}
// The towers' shadows far across the layer: how much of the sun is left at p beyond the light march's reach.
fn towerShade(p: vec3f, alt: f32, s: vec3f, reach: f32) -> f32 {
  var sh = 1.0;
  let cb = u.v[8].x;
  let sl = max(length(s.xz), 1e-3);
  let d2 = s.xz / sl;
  for (var i = 0; i < i32(u.v[16].z); i++) {
    let f = u.v[17 + i];
    if (f.w <= 0.0) { continue; }
    let R = abs(f.z);
    let o = f.xy - p.xz;
    let along = dot(o, d2);
    if (along < reach * sl) { continue; }
    let dist = abs(o.x * d2.y - o.y * d2.x);
    // The height at which the ray to the sun passes the tower.
    let y = alt + s.y / sl * along - cb;
    let Hs = max(f.w - cb, R);
    if (y < 0.0 || y > Hs) { continue; }
    let rr = towerR(R, y, Hs - 0.56 * R) * 1.05;
    sh *= 1.0 - smoothstep(rr * 1.25, rr * 0.55, dist) * smoothstep(Hs, Hs - 0.5 * R, y);
  }
  return sh;
}
struct CO { @location(0) color: vec4f, @location(1) depth: vec4f }
@fragment fn fs(v: VO) -> CO {
  let ro = eye();
  let rres = u.v[4].xy;
  // At half scale this pixel stands for one of the four render pixels under it, a different one each frame.
  var uv = v.uv;
  if (u.v[4].z < rres.x - 0.5) { uv += (vec2f(subOff()) - 0.5) / rres; }
  let rd = camRay(uv);
  let dpx = vec2i(clamp(uv * rres, vec2f(0.0), rres - 1.0));
  let tScene = min(textureLoad(sceneDepth, dpx, 0).r, 150000.0);
  let cb = u.v[8].x; let ct = u.v[8].y;
  let kind = kindOf();
  let on = u.v[10].w > 0.5;
  let nf = i32(u.v[16].z);
  // Where the ray is inside the layer (sIn..sOut), and from where to where anything may lie (t0..t1).
  var sIn = 1e9; var sOut = -1.0;
  var t0 = 1e9; var t1 = -1.0;
  if (on) {
    let k = (rd.x * rd.x + rd.z * rd.z) / (2.0 * RE);
    let rt = layerRoots(ro.y, rd.y, k, ct);
    let rb = layerRoots(ro.y, rd.y, k, cb);
    if (ro.y > ct) {
      if (rt.z > 0.5 && rt.y > 0.0) {
        sIn = max(rt.x, 0.0);
        sOut = rt.y;
        if (rb.z > 0.5 && rb.x > sIn) { sOut = rb.x; }
      }
    } else if (ro.y >= cb) {
      sIn = 0.0;
      sOut = rt.y;
      if (rb.z > 0.5 && rb.x > 0.0) { sOut = min(sOut, rb.x); }
    } else if (rb.z > 0.5) {
      sIn = max(rb.y, 0.0);
      sOut = rt.y;
    }
    t0 = sIn; t1 = sOut;
    // Towers: a vertical cylinder each, from the base to above its head.
    for (var i = 0; i < nf; i++) {
      let f = u.v[17 + i];
      if (f.w <= 0.0) { continue; }
      let R = abs(f.z);
      let br = R * select(2.3, 4.6, f.z < 0.0);
      let o2 = ro.xz - f.xy; let d2 = rd.xz;
      let a = dot(d2, d2); let b = dot(o2, d2); let c = dot(o2, o2) - br * br;
      let disc = b * b - a * c;
      if (disc <= 0.0 || a < 1e-8) { continue; }
      let sq = sqrt(disc);
      var e0 = max((-b - sq) / a, 0.0); var e1 = (-b + sq) / a;
      if (e1 <= 0.0) { continue; }
      // The far end sinks with the planet's curve, so the slab is taken a little tall.
      let top = max(f.w, cb + R) + 0.5 * R;
      if (abs(rd.y) > 1e-5) {
        let y0 = (cb - 1500.0 - ro.y) / rd.y; let y1 = (top - ro.y) / rd.y;
        e0 = max(e0, min(y0, y1)); e1 = min(e1, max(y0, y1));
      } else if (ro.y < cb - 1500.0 || ro.y > top) { continue; }
      if (e1 > e0) { t0 = min(t0, e0); t1 = max(t1, e1); }
    }
    t1 = min(t1, 110000.0);
    // From under the layer: nothing hangs lower than a tower's soft base, so the march starts where the ray gets there.
    var low = 70.0;
    for (var i = 0; i < nf; i++) { if (u.v[17 + i].w > 0.0) { low = max(low, 0.012 * abs(u.v[17 + i].z)); } }
    if (ro.y < cb - low) {
      let rl = layerRoots(ro.y, rd.y, k, cb - low);
      if (rl.z > 0.5 && rl.y > 0.0) { t0 = max(t0, rl.y); } else { t0 = 1e9; }
    }
  }
  t1 = min(t1, tScene);
  var S = vec3f(0.0); var T = 1.0; var dAcc = 0.0; var hAcc = 0.0; var wAcc = 0.0; var nst = 0.0;
  let s = sunDir();
  let mu = dot(rd, s);
  let hs = hq();
  let zen = skyLum(vec3f(0.0, 1.0, 0.0)) * 2.4;
  let fl = u.v[12];
  if (t0 < t1) {
    let sunMid = sunColorAt(0.5 * (cb + ct));
    let sh2 = s.xz / max(length(s.xz), 1e-3);
    let hSun = skyLum(normalize(vec3f(sh2.x, 0.14, sh2.y)));
    let hAnti = skyLum(normalize(vec3f(-sh2.x, 0.14, -sh2.y)));
    let ambTop = zen + (hSun + hAnti) * 0.08;
    let ambBot = zen * 0.25 + hAnti * 0.25 + sunMid * max(s.y, 0.0) * 0.3;
    // The phase function for each octave of scattered light: forward and a little back, wider each time.
    let no = select(4, 6, hs);
    var ph: array<f32, 6>;
    var cc = 1.0;
    for (var o = 0; o < 6; o++) { ph[o] = mix(hg(mu, -0.28 * cc), hg(mu, 0.76 * cc), 0.62); cc *= 0.5; }
    let steps = i32(u.v[16].w);
    let jit = ign(v.pos.xy, u.v[3].w);
    let kf = select(0.006, 0.002, hs);
    // A tower is stepped finer than the layer: its billows are what gives it its size.
    let kfT = select(0.0016, 0.0008, hs);
    let minStep = select(24.0, 10.0, hs);
    // A march pixel's width a metre away.
    let fpk = 2.0 * u.v[1].w / u.v[4].w;
    let nlm = select(select(6, 3, kindOf() == 2), 10, hs);
    let lr = select(2.2, 1.7, hs);
    let nl = i32(u.v[16].y);
    let dens = u.v[8].w;
    // The layer far off is stepped ever more coarsely: seen along its top, it is the crowns that show.
    let farK = select(1.0 / 5000.0, 1.0 / 20000.0, hs);
    var t = t0 + max(minStep, t0 * kfT) * jit;
    for (var i = 0; i < steps * 5 / 2; i++) {
      if (t >= t1 || T < select(0.02, 0.006, hs)) { break; }
      nst += 1.0;
      let p = ro + rd * t;
      let fp = t * fpk;
      // A ray that skims the layer's top spends its steps there: past the usual count each one is longer, so it
      // still arrives (coarsely) instead of stopping short and showing the ground.
      let late = 1.0 + max(f32(i) - 0.4 * f32(steps), 0.0) * select(0.08, 0.01, hs);
      let fineT = max(minStep, t * kfT) * late;
      let fineL = max(minStep, t * kf) * (1.0 + t * farK) * late;
      let c = cloudField(p, fp, max(fineT * 0.5, fp), max(fineL * 0.3, fp), false);
      // Deeper into a cloud, less of the ray is left to spend on it.
      // Never finer than the edge is soft: a near tower's edge is a hundred metres deep.
      let fine = max(mix(fineT, fineL, c.lay), c.soft * select(0.3, 0.12, hs)) * (1.0 + (1.0 - T) * select(1.5, 0.5, hs));
      if (c.x <= -(FRINGE + 0.9) * c.soft) {
        // Empty: as far as the shape allows, and never over the layer's edge.
        var st = max(fine, (-c.x - (FRINGE + 0.9) * c.soft) * mix(0.4, 0.8, c.lay));
        if (t < sIn) { st = min(st, max(sIn - t + 1.0, fine)); }
        // Each leap lands a random part of a step short, or every ray would sample the same shells around a cloud.
        t += max(st - fine * jit, fine * (0.35 + 0.65 * jit));
        continue;
      }
      let dxz = p.xz - ro.xz;
      let alt = p.y + dot(dxz, dxz) / (2.0 * RE);
      // The edge: finer Worley eats it, and leaves wisps in the fringe.
      let wind = u.v[9].xy * tnow();
      let df = textureSampleLevel(noise3, repS, (p + vec3f(wind.x, 0.0, wind.y)) / c.per + vec3f(tnow() * 0.004, 0.57, 0.0), lod3(max(fine * 0.35, fp), c.per)).g;
      var x = c.x + c.ea * 2.0 * (df - 0.58);
      // Close by, a finer family still, so the cloud under the camera is not a smooth mound.
      let l2 = lod3(max(fine * 0.35, fp), c.per / 4.3);
      if (l2 < 3.5) {
        let d2 = textureSampleLevel(noise3, repS, (p + vec3f(wind.x, 0.0, wind.y)) * 4.3 / c.per + vec3f(0.19, tnow() * 0.01, 0.41), l2).b;
        x += c.ea * 0.7 * (d2 - 0.5) * sat(3.5 - l2);
      }
      let d = densOf(x, c.soft, smoothstep(0.45, 0.8, df)) * dens;
      if (d > 0.002) {
        let ext = d * EXT;
        // Toward the sun: the optical depth over a few lengthening steps.
        var od = 0.0; var lp = 0.0;
        var seg = max(45.0, fp * 1.5);
        let nls = select(nlm, nlm / 2, T < 0.25);
        let lrs = select(lr, lr * lr, T < 0.25);
        for (var j = 0; j < nls; j++) {
          let q = p + s * (lp + seg * 0.5);
          let cq = cloudField(q, fp, max(seg * 0.5, fp), max(seg * 0.5, fp), true);
          od += sat(cq.x / cq.soft) * seg;
          lp += seg; seg *= lrs;
        }
        od *= EXT * dens;
        var ms = 0.0; var aa = 1.0; var bb = 1.0;
        for (var o = 0; o < no; o++) { ms += bb * ph[o] * exp(-od * aa); aa *= 0.32; bb *= 0.5; }
        // Less light is scattered toward an eye on the sun's side of a surface than from deeper in.
        let powder = mix(1.0 - 0.65 * exp(-max(x, 0.0) / c.soft * 1.2), 1.0, sat(mu * 0.5 + 0.5));
        var sunL = mix(sunMid, sunColorAt(alt), 0.85) * ms * powder * 4.0;
        if (s.y > 0.0 && nf > 0) { sunL *= towerShade(p, alt, s, lp); }
        // Under a storm the deck is a continent: what stands below its top is in its shadow, darkest at the base.
        let deckSh = select(1.0, 0.2 + 0.8 * smoothstep(cb + 100.0, cb + 2200.0, alt), kind == 2);
        sunL *= deckSh * select(1.0, 0.8, kind == 2);
        // The sky: from above, from the horizon toward and away from the sun, and what the world below sends up;
        // less of all of it in a crease between billows.
        let up = c.n.y * 0.5 + 0.5;
        let nh = c.n.xz / max(length(c.n.xz), 1e-3);
        let side = 1.0 - c.n.y * c.n.y;
        let ao = 0.6 + 0.4 * smoothstep(0.25, 0.7, c.w);
        // How much of the sky above still reaches here: by how deep in cloud a point some way straight up lies.
        var vis = 0.5;
        if (T > 0.2 || hs) {
          let u1 = cloudField(p + vec3f(0.0, c.soft * 5.0, 0.0), fp, c.soft * 3.0, c.soft * 3.0, true);
          vis = 1.0 - 0.8 * smoothstep(-2.0 * c.soft, 5.0 * c.soft, u1.x);
        }
        var L = sunL + (ambTop * (0.25 + 0.75 * up) * vis * (0.3 + 0.7 * deckSh) + ambBot * (1.0 - 0.7 * up) + mix(hAnti, hSun, dot(nh, sh2) * 0.5 + 0.5) * side * 0.5 * (0.3 + 0.7 * vis)) * ao * select(0.22, 0.15, kind == 2);
        for (var li = 0; li < nl; li++) {
          let l = lightAt(li, p);
          L += u.v[33 + li * 3].rgb * 0.08 / (dot(l.xyz, l.xyz) + l.w * l.w);
        }
        if (fl.w > 0.0) {
          // The flash lights the billows that face it and leaves their creases and far sides dim.
          let l = fl.xyz - p;
          let d2 = dot(l, l);
          let face = sat(dot(c.n, l) * inverseSqrt(d2 + 1.0) * 0.6 + 0.4);
          L += vec3f(0.75, 0.82, 1.0) * fl.w * 6e5 / (d2 + 2e5) * (0.2 + 0.8 * face) * (0.3 + 0.7 * smoothstep(0.25, 0.7, c.w));
        }
        if (kind == 2) {
          // Lightning deep in the deck: each 8 km cell flickers now and then, lighting the cloud from inside.
          let cl = floor(p.xz / 8000.0);
          let hc = hash12(cl + 3.7);
          let per = 7.0 + hc * 8.0;
          let pt = fract(tnow() / per + hc * 5.3) * per;
          let pulse = exp(-pt * 9.0) * (0.55 + 0.45 * sin(pt * 70.0)) + select(0.0, 0.5, pt > 0.16 && pt < 0.22);
          if (pulse > 0.01) {
            let ctr = vec3f((cl.x + 0.3 + 0.4 * hash12(cl + 9.1)) * 8000.0, cb + 500.0 + 900.0 * hc, (cl.y + 0.3 + 0.4 * hash12(cl + 1.3)) * 8000.0);
            let l = ctr - p;
            L += vec3f(0.62, 0.7, 1.0) * pulse * 1.5e5 / (dot(l, l) + 3e5);
          }
          // And in the towers: a burst in the heart of each, seen as a glow through its billows.
          for (var ti = 0; ti < nf; ti++) {
            let f = u.v[17 + ti];
            if (f.w <= 0.0) { continue; }
            let R = abs(f.z);
            let ht = hash12(f.xy * 0.013 + 1.7);
            let tper = 3.4 + ht * 4.6;
            let k0 = floor(tnow() / tper + ht * 3.1);
            let tt = (fract(tnow() / tper + ht * 3.1)) * tper;
            let tp = exp(-tt * 7.0) * (0.6 + 0.4 * sin(tt * 80.0)) + select(0.0, 0.6, tt > 0.2 && tt < 0.27);
            if (tp > 0.01) {
              let hk = hash22(f.xy * 0.007 + k0 * 1.37);
              let ctr = vec3f(f.x + (hk.x - 0.5) * R, cb + (f.w - cb) * (0.25 + 0.45 * hk.y), f.y + (hk.y - 0.5) * R);
              let l = ctr - p;
              let dl = length(l);
              // Through the thin cloud of a crease more of it comes out than through a billow's bulk.
              L += vec3f(0.6, 0.68, 1.0) * tp * (1.0 - 0.75 * smoothstep(0.25, 0.7, c.w)) * exp(-dl / (0.55 * R)) * 0.03;
            }
          }
        }
        let tr = exp(-ext * fine);
        S += T * L * (1.0 - tr);
        let wgt = T * (1.0 - tr);
        dAcc += t * wgt; hAcc += alt * wgt; wAcc += wgt;
        T *= tr;
      }
      t += fine;
    }
  }
  var rep = 150000.0; var hRep = ro.y;
  if (wAcc > 1e-4) { rep = dAcc / wAcc; hRep = hAcc / wAcc; }
  // Aerial perspective: far clouds sink into the haze, a tower's head (in thinner air) less than its foot.
  let hx = clamp((hRep - ro.y) / 7000.0, -1.5, 8.0);
  let hx1 = select(hx, 1.0, abs(hx) < 1e-3);
  let thin = select((1.0 - exp(-hx1)) / hx1, 1.0, abs(hx) < 1e-3);
  let fogF = 1.0 - exp(-rep * 0.000007 * (1.0 + u.v[11].w * 2000.0) * thin);
  S = mix(S, skyLum(rd) * (1.0 - T), fogF * 0.85);
  if (on && kind == 2 && u.v[11].z > 0.0) {
    let amb = zen * 0.07 + vec3f(0.003, 0.004, 0.006);
    // Rain shafts under the towers: a column of rain each, streaked, leaning with the wind.
    let wd = windDir();
    for (var i = 0; i < nf; i++) {
      let f = u.v[17 + i];
      if (f.w <= 0.0) { continue; }
      let R = abs(f.z);
      let rs = 0.42 * R;
      let ctr = f.xy - wd * 0.25 * R;
      let o2 = ro.xz - ctr; let d2 = rd.xz;
      let a = dot(d2, d2); let b = dot(o2, d2); let c = dot(o2, o2) - rs * rs;
      let disc = b * b - a * c;
      if (disc <= 0.0 || a < 1e-8) { continue; }
      let sq = sqrt(disc);
      var e0 = max((-b - sq) / a, 0.0); var e1 = min((-b + sq) / a, tScene);
      let top = cb + 400.0;
      if (abs(rd.y) > 1e-5) {
        let y0 = -ro.y / rd.y; let y1 = (top - ro.y) / rd.y;
        e0 = max(e0, min(y0, y1)); e1 = min(e1, max(y0, y1));
      }
      if (e1 <= e0) { continue; }
      let tm = 0.5 * (e0 + e1);
      let pm = ro + rd * tm;
      let dxz = pm.xz - ro.xz;
      let ym = pm.y + dot(dxz, dxz) / (2.0 * RE);
      // Streaks: across the shaft by the bearing from the eye, down it by height, slanted by the wind.
      let az = atan2(rd.x, rd.z) * tm;
      let sx = az + ym * 0.3;
      let st = textureSampleLevel(noise2, repS, vec2f(sx / (0.9 * R), 0.13 + f32(i) * 0.21), 0.0).r;
      let fi = textureSampleLevel(noise2, repS, vec2f(sx / 900.0, ym / 9000.0 + tnow() * 0.02), 1.0).g;
      // Thickest through the middle of the column, thinning toward the sea (the rain spreads and evaporates).
      let chord = (e1 - e0) / (2.0 * rs);
      let a2 = sat(chord * chord * smoothstep(0.3, 0.75, st) * (0.55 + 0.45 * fi) * smoothstep(top, top - 500.0, ym) * (0.45 + 0.55 * sat(ym / cb)) * 0.7 * u.v[11].z);
      if (a2 <= 0.002) { continue; }
      let lf = fl.xyz - pm;
      let Lc = (amb + vec3f(0.75, 0.82, 1.0) * fl.w * 2e5 / (dot(lf, lf) + 4e5)) * (1.0 - fogF * 0.6) + skyLum(rd) * fogF * 0.5;
      if (e0 < rep) { S = a2 * Lc + (1.0 - a2) * S; T = (1.0 - a2) * T; }
      else { S += T * a2 * Lc; T *= 1.0 - a2; }
    }
    // Rain curtains: grey veils hanging from the deck's base at three distances, in front of the deck.
    let hl = length(rd.xz);
    let az = atan2(rd.x, rd.z);
    var cS = vec3f(0.0); var cT = 1.0;
    for (var i = 0; i < 3; i++) {
      let D = 1400.0 * pow(1.9, f32(i));
      let t = D / max(hl, 1e-4);
      if (t > tScene) { continue; }
      let y = ro.y + rd.y * t;
      if (y < 0.0 || y > cb) { continue; }
      let x = az * D + y * 0.35 + u.v[9].x * tnow();
      let m = textureSampleLevel(noise2, repS, vec2f(x / 5200.0 + f32(i) * 0.31, 0.37 + f32(i) * 0.19), 0.0).r;
      let sh = smoothstep(0.45, 0.85, m);
      let st = textureSampleLevel(noise2, repS, vec2f(x / 60.0, y / 900.0 + tnow() * 0.25), 0.0).g;
      let a = sh * (0.55 + 0.45 * st) * smoothstep(0.0, 120.0, y) * (1.0 - smoothstep(cb * 0.5, cb, y)) * 0.2 * u.v[11].z;
      if (a <= 0.001) { continue; }
      let pc = ro + rd * t;
      let lf = fl.xyz - pc;
      let Lc = amb * 2.5 + vec3f(0.75, 0.82, 1.0) * fl.w * 2e5 / (dot(lf, lf) + 4e5);
      cS += cT * a * Lc; cT *= 1.0 - a;
    }
    S = cS + cT * S; T = cT * T;
  }
  // The march's cost as a picture (the page's ?cloud-steps): red rises to 200 steps, green past 60, blue past 120.
  if (u.v[64].x > 0.5) { S = vec3f(nst / 200.0, select(0.0, 0.5, nst > 60.0), select(0.0, 0.5, nst > 120.0)); T = 0.0; }
  var o: CO;
  o.color = vec4f(S, T);
  o.depth = vec4f(rep * 0.001, tScene * 0.001, 0.0, 1.0);
  return o;
}
`;

/** The full-scale cloud picture from this frame's march and the frames before it. */
export const CLOUD_RESOLVE_FS = /* wgsl */ `
${COMMON}
${VS}
${SUB}
@group(0) @binding(1) var lowC: texture_2d<f32>;
@group(0) @binding(2) var lowD: texture_2d<f32>;
@group(0) @binding(3) var histC: texture_2d<f32>;
@group(0) @binding(4) var histD: texture_2d<f32>;
@group(0) @binding(5) var sceneDepth: texture_2d<f32>;
@group(0) @binding(6) var clampS: sampler;
struct CO { @location(0) color: vec4f, @location(1) depth: vec4f }
// How well two scene depths (km) agree: 1 the same surface, toward 0 across an edge.
fn agree(a: f32, b: f32) -> f32 { return exp(-abs(log((a + 0.01) / (b + 0.01))) * 6.0); }
@fragment fn fs(v: VO) -> CO {
  let px = vec2i(v.pos.xy);
  let ls = vec2i(textureDimensions(lowC));
  let full = vec2i(textureDimensions(sceneDepth));
  let tScene = min(textureLoad(sceneDepth, px, 0).r, 150000.0) * 0.001;
  var o: CO;
  if (ls.x >= full.x) {
    // Marched at full scale (offline): nothing to join.
    o.color = textureLoad(lowC, px, 0);
    o.depth = vec4f(textureLoad(lowD, px, 0).xy, 1.0, 1.0);
    return o;
  }
  let off = subOff();
  let lp = min(px / 2, ls - 1);
  let own = all((px & vec2i(1)) == off) && all(px / 2 < ls);
  // The nine marched pixels around: their range (among those on this pixel's surface), a depth-aware tent of them
  // (the picture where there is no history), and the cloud's depth at the nearest.
  var mn = vec4f(1e9); var mx = vec4f(-1e9);
  var acc = vec4f(0.0); var ws = 0.0; var best = 0.0; var dBest = 150.0;
  for (var j = -1; j <= 1; j++) { for (var i = -1; i <= 1; i++) {
    let q = clamp(lp + vec2i(i, j), vec2i(0), ls - 1);
    let c = textureLoad(lowC, q, 0);
    let d = textureLoad(lowD, q, 0);
    let dd = (vec2f(q * 2 + off) - vec2f(px)) * 0.5;
    let ag = agree(d.y, tScene);
    let w = max(1.5 - abs(dd.x), 0.0) * max(1.5 - abs(dd.y), 0.0) * ag + 1e-6;
    acc += c * w; ws += w;
    if (w > best) { best = w; dBest = d.x; }
    if (ag > 0.5) { mn = min(mn, c); mx = max(mx, c); }
  } }
  let up = acc / ws;
  if (mn.a > mx.a) { mn = up; mx = up; }
  let fresh = textureLoad(lowC, lp, 0);
  let dep = select(dBest, textureLoad(lowD, lp, 0).x, own);
  var res = select(up, fresh, own);
  var age = 1.0;
  if (u.v[7].w < 0.5) {
    let ndc = v.uv * 2.0 - 1.0; let th = u.v[1].w;
    let rd = normalize(u.v[1].xyz + u.v[2].xyz * ndc.x * th * u.v[2].w - u.v[3].xyz * ndc.y * th);
    let pc = mat4x4f(u.v[28], u.v[29], u.v[30], u.v[31]) * vec4f(eye() + rd * min(dep * 1000.0, 60000.0), 1.0);
    let puv = vec2f(pc.x, -pc.y) / pc.w * 0.5 + 0.5;
    if (pc.w > 0.0 && all(puv > vec2f(0.0)) && all(puv < vec2f(1.0))) {
      let hd = textureLoad(histD, min(vec2i(puv * vec2f(full)), full - 1), 0);
      if (agree(hd.y, tScene) > 0.5) {
        let h = textureSampleLevel(histC, clampS, puv, 0.0);
        // Held within what was marched around it now, with a little room for the march's own noise.
        let pad = (mx - mn) * 0.25 + vec4f(vec3f(0.002), 0.004);
        let hc = clamp(h, mn - pad, mx + pad);
        // Where the picture has changed under the history (a flash), the clamp would leave the marched pixels'
        // blocks: there the smooth picture of this frame's marches stands in.
        let ch = abs(h - hc);
        let far = sat((max(max(ch.r, ch.g), max(ch.b, ch.a)) / (max(max(up.r, up.g), up.b) + 0.03) - 0.15) * 3.0);
        if (own) { res = mix(hc, fresh, max(1.0 / (hd.z + 1.0), 0.2)); }
        else { res = mix(hc, up, max(select(0.0, 0.5, hd.z < 1.5), far)); }
        age = min(hd.z + select(0.0, 1.0, own), 32.0);
      }
    }
  }
  o.color = res;
  o.depth = vec4f(dep, tScene, age, 1.0);
  return o;
}
`;

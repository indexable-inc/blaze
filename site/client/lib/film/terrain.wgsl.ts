/**
 * The land (client/lib/film/renderer.ts draws it; client/lib/film/land.ts runs its bake): the bake's compute passes
 * (a region's land as its kind draws it, weathered by rain, talus and creep, then written out with its masks), the
 * lookups of the two baked textures, and in the scene pass the march, the relief cut at shading resolution, normals,
 * soft shadows, materials and lighting. Uniform slots: see common.wgsl.ts.
 */

/**
 * The bake, one module with an entry point per pass (land.ts lists them in order): `init` the land at the coarsest
 * level, `iter` one step of the weather, `delta` and `up` from one level to the next, `fin` the textures the scene
 * reads. The uniform block is packed in land.ts.
 */
export const BAKE_CS = /* wgsl */ `
struct B { h: vec4f, h2: vec4f, h3: vec4f, s: vec4f, s2: vec4f, s3: vec4f, pads: array<vec4f, 8>, pts: array<vec4f, 32> }
@group(0) @binding(0) var<uniform> bk: B;
@group(0) @binding(1) var simSrc: texture_2d<f32>;
@group(0) @binding(2) var simDst: texture_storage_2d<rgba32float, write>;
@group(0) @binding(3) var outH: texture_storage_2d<rgba16float, write>;
@group(0) @binding(4) var outA: texture_storage_2d<rgba8unorm, write>;

// ---- noise
fn hash12(p: vec2f) -> f32 { var p3 = fract(vec3f(p.x, p.y, p.x) * 0.1031); p3 += dot(p3, p3.yzx + 33.33); return fract((p3.x + p3.y) * p3.z); }
fn hash22(p: vec2f) -> vec2f { var p3 = fract(vec3f(p.x, p.y, p.x) * vec3f(0.1031, 0.103, 0.0973)); p3 += dot(p3, p3.yzx + 33.33); return fract((p3.xx + p3.yz) * p3.zy); }
fn vnoised(x: vec2f) -> vec3f {
  let p = floor(x); let w = fract(x);
  let uu = w * w * w * (w * (w * 6.0 - 15.0) + 10.0);
  let du = 30.0 * w * w * (w * (w - 2.0) + 1.0);
  let a = hash12(p); let b = hash12(p + vec2f(1.0, 0.0)); let c = hash12(p + vec2f(0.0, 1.0)); let d = hash12(p + vec2f(1.0, 1.0));
  let k1 = b - a; let k2 = c - a; let k4 = a - b - c + d;
  return vec3f(-1.0 + 2.0 * (a + k1 * uu.x + k2 * uu.y + k4 * uu.x * uu.y), 2.0 * du * vec2f(k1 + k4 * uu.y, k2 + k4 * uu.x));
}
const ROT = mat2x2f(0.8, -0.6, 0.6, 0.8);
// Slopes damp the octaves above them: smooth flanks under rough crests.
fn fbmE(p0: vec2f, oct: i32) -> f32 {
  var p = p0; var a = 0.0; var b = 0.5; var d = vec2f(0.0);
  for (var i = 0; i < oct; i++) { let n = vnoised(p); d += n.yz; a += b * n.x / (1.0 + dot(d, d)); b *= 0.5; p = ROT * p * 2.0; }
  return a;
}
fn fbm(p0: vec2f, oct: i32) -> f32 {
  var p = p0; var a = 0.0; var b = 0.5;
  for (var i = 0; i < oct; i++) { a += b * vnoised(p).x; b *= 0.5; p = ROT * p * 2.03; }
  return a;
}
fn ridged(p0: vec2f, oct: i32) -> f32 {
  var p = p0; var s = 0.0; var a = 0.5; var w = 1.0;
  for (var i = 0; i < oct; i++) { var n = 1.0 - abs(vnoised(p).x); n = n * n * w; s += n * a; w = clamp(n * 2.0, 0.0, 1.0); a *= 0.5; p = ROT * p * 2.03; }
  return s;
}
fn bend(p: vec2f, s: f32, a: f32) -> vec2f { return p + a * vec2f(fbm(p / s, 3), fbm(p / s + 7.3, 3)); }
fn terrace(h: f32, s: f32) -> f32 { let k = h / s; let f = fract(k); return (floor(k) + smoothstep(0.55, 0.95, f)) * s; }
fn smax(a: f32, b: f32, k: f32) -> f32 { let x = clamp(0.5 + 0.5 * (a - b) / k, 0.0, 1.0); return mix(b, a, x) + k * x * (1.0 - x); }
fn sat(x: f32) -> f32 { return clamp(x, 0.0, 1.0); }

// ---- what the scene gives: rivers, pads
// The nearest river at p: .x metres from its bank (negative in its bed), .y its walls' height there, .z metres along
// it from its first point, .w its width.
fn river(p: vec2f) -> vec4f {
  var best = vec4f(1e9, 0.0, 0.0, 1.0);
  let n = i32(bk.h.w);
  var run = 0.0; var hw = 0.0; var ws = 0.0;
  for (var i = 0; i < n - 1; i++) {
    let a = bk.pts[i]; let b = bk.pts[i + 1];
    if (a.z <= 0.0) { run = 0.0; continue; }
    if (b.z <= 0.0) { continue; }
    let pa = p - a.xy; let ba = b.xy - a.xy;
    let len = length(ba);
    let t = clamp(dot(pa, ba) / (len * len), 0.0, 1.0);
    let wd = mix(a.z, b.z, t);
    let e = length(pa - ba * t) - wd * 0.5;
    if (e < best.x) { best = vec4f(e, 0.0, run + t * len, wd); }
    // The walls' height is every segment's, the near ones' most: no seam where the nearest changes.
    let wt = 1.0 / pow(max(e, 0.0) + 40.0, 4.0);
    hw += wt * mix(a.w, b.w, t); ws += wt;
    run += len;
  }
  best.y = hw / max(ws, 1e-30);
  return best;
}
// Metres from p to the path through the pads.
fn pathSide(p: vec2f, n: i32) -> f32 {
  var side = 1e9;
  for (var i = 0; i < n - 1; i++) {
    let a = bk.pads[i]; let b = bk.pads[i + 1];
    let pa = p - a.xy; let ba = b.xy - a.xy;
    let t = clamp(dot(pa, ba) / dot(ba, ba), 0.0, 1.0);
    side = min(side, length(pa - ba * t));
  }
  return side;
}

// ---- the terraced mountain of the coast
// How far the hill falls below its spine at p (x across, z along): the spine meanders; the west shoulder is broad
// and gentle down to the river's canyon, the east flank steep, both widening and narrowing along the way.
fn hillDrop(p: vec2f) -> f32 {
  let u = p.x - 70.0 * sin(p.y / 430.0 + 0.6) - 25.0 * sin(p.y / 170.0);
  let wl = 340.0 + 140.0 * sin(p.y / 520.0 + 1.0); let wr = 220.0 + 90.0 * sin(p.y / 380.0 + 2.0);
  let w = select(wr, wl, u < 0.0);
  let c = select(0.0005, 0.00008, u < 0.0);
  let au = abs(u);
  return c * au * au + select(0.5, 0.34, u < 0.0) * max(au - w, 0.0);
}
// Lobes, spurs and hollows down the flanks, for the paddies to wrap around.
fn hillRelief(p: vec2f) -> f32 {
  let spur = fbmE(vec2f(p.x / 300.0, p.y / 600.0) + 3.0, 4);
  return 18.0 * fbm(p / 260.0, 4) + 70.0 * max(fbm(p / 800.0 + 5.0, 3), -0.1) + 46.0 * spur;
}
// The spine's height at a pad: raised by the fall-off and lowered by the relief there, so the surface meets the pad.
fn padTarget(q: vec4f) -> f32 { return q.w + hillDrop(q.xy) - hillRelief(q.xy); }
// The hill's height at p for n pads: its spine's height interpolated through the pads, less the fall away from the
// spine, with the relief; south of the first pad it runs down to the plain, north of the last it holds as a ridge
// toward the massif.
fn hillAt(p: vec2f, n: i32) -> f32 {
  let first = bk.pads[0]; let last = bk.pads[n - 1];
  var hz = 0.0;
  if (p.y >= first.y) { hz = padTarget(first) - (p.y - first.y) * 0.3; }
  else if (p.y <= last.y) { hz = padTarget(last) - (last.y - p.y) * 0.1; }
  else {
    for (var i = 0; i < n - 1; i++) {
      let a = bk.pads[i]; let b = bk.pads[i + 1];
      if (p.y <= a.y && p.y >= b.y) {
        let t = (a.y - p.y) / (a.y - b.y);
        hz = mix(padTarget(a), padTarget(b), mix(t, smoothstep(0.0, 1.0, t), 0.5));
      }
    }
  }
  return hz - hillDrop(p) + hillRelief(p);
}

// A horn of height H at q's origin: four aretes with cirques between them, steep under the summit and easing below
// into long ridges; turn sets where the aretes point.
// steep.x and .y are a face's slope under the summit and far below; an arete's are 0.62 and 0.72 of them.
fn horn(q: vec2f, H: f32, turn: f32, steep: vec2f) -> f32 {
  let d = length(q);
  let ang = atan2(q.y, q.x) + turn + 0.5 * fbm(q / 2600.0 + turn, 3);
  let rw = pow(1.0 - abs(sin(ang * 2.0)), 2.0);
  let s1 = steep.x * mix(1.0, 0.62, rw) * (1.0 + 0.3 * sin(ang + turn * 3.0));
  let s2 = steep.y * mix(1.0, 0.72, rw);
  let run = 650.0;
  var drop = s2 * d + (s1 - s2) * run * (1.0 - exp(-d / run));
  drop += 140.0 * steep.x * (1.0 - rw) * smoothstep(250.0, 1100.0, d) * (1.0 - smoothstep(2400.0, 5200.0, d));
  drop += (0.55 - ridged(q / 900.0 + turn * 3.0, 5)) * 220.0 * steep.x * smoothstep(60.0, 1300.0, d);
  return H - drop;
}

// ---- the land before the weather: its height, how readily it erodes, and what grows or stands on it
// h: metres. k: 0 holds (rivers, the sea, pads, the path); up to 1 soil or plain rock; 1..2 bedded rock (k - 1), whose
// hard beds stand as cliffs. m: relief the shader cuts (below 0 paddies or ice, above 0 rock ledges). v: forest.
// x: the kind's own (the coast: nearness of the path).
struct Land { h: f32, k: f32, m: f32, v: f32, x: f32 }

fn coast(p: vec2f) -> Land {
  var L: Land;
  let w = bk.h2.x;
  let r = river(bend(p, 800.0, 90.0));
  let d = max(r.x, 0.0);
  let H = r.y;
  let swell = fbmE(p / 3200.0, 5);
  // Open land: rising away from the river, so water finds it.
  var h = w + 26.0 + 0.02 * min(d, 5000.0) + 34.0 * (fbm(p / 700.0, 4) + 0.3);
  // Canyon country: a tableland as high as the river's walls, stepped back from the water in an inner gorge, a
  // bench and an upper cliff, its beds standing as mesas.
  let dn = d + 70.0 * fbm(p / 320.0, 3);
  let prof = 0.45 * smoothstep(0.0, 110.0, dn) + 0.1 * smoothstep(110.0, 430.0, dn) + 0.45 * smoothstep(430.0, 700.0, dn);
  let table = H * (0.85 + 0.35 * swell) * prof;
  h += table;
  // Far inland it climbs into ranges.
  let far = pow(smoothstep(3500.0, 12000.0, d), 1.2);
  h += far * (380.0 + 1100.0 * ridged(p / 5200.0 + 2.0, 6));
  var rock = sat(table / 60.0);
  h = mix(h, w + terrace(h - w, bk.s3.x), 0.45 * sat(table / 60.0));
  // The river's floor: wide where the banks are open, a narrow gorge between walls.
  let fw = mix(600.0, 90.0, sat(H / 120.0));
  h = mix(w + 3.0 + 3.0 * fbm(p / 300.0, 3), h, smoothstep(40.0, fw, r.x));
  var forest = smoothstep(0.0, 0.3, fbm(p / 380.0 + 11.0, 5)) * smoothstep(60.0, 260.0, r.x) * (1.0 - 0.75 * smoothstep(20.0, 120.0, table));
  // The terraced mountain: a spine climbing north through the pads (x, z, -, path height, ordered by falling z)
  // to a shoulder at the last, and behind it the massif it belongs to.
  let n = i32(bk.h.z);
  var side = 5000.0; var paddy = 0.0;
  if (n > 1) {
    side = pathSide(p, n);
    let hill = hillAt(p, n);
    let gr = vec2f(hillAt(p + vec2f(6.0, 0.0), n) - hillAt(p - vec2f(6.0, 0.0), n), hillAt(p + vec2f(0.0, 6.0), n) - hillAt(p - vec2f(0.0, 6.0), n)) / 12.0;
    let rise = hill - h;
    let last = bk.pads[n - 1];
    let mh = horn((p - (last.xy + vec2f(1700.0, -3200.0))) * vec2f(1.0, 0.8), last.w + 1110.0, 2.3, vec2f(1.05, 0.52));
    rock = max(rock, smoothstep(last.w + 150.0, last.w + 500.0, mh));
    h = smax(h, mh, 40.0);
    h = smax(h, hill, 12.0);
    h = mix(hill, h, smoothstep(30.0, 160.0, side));
    // Paddies wherever the hill stands clear of the plain and falls, but not on the path itself.
    paddy = smoothstep(4.0, 30.0, rise) * smoothstep(7.0, 22.0, side) * smoothstep(0.06, 0.14, length(gr)) * smoothstep(-40.0, 10.0, hill - mh);
    // The terraced mountain is tended: woods stand on what is too steep to terrace (2 marks them for the last pass).
    forest = mix(forest, 2.0, smoothstep(0.0, 30.0, rise) * smoothstep(-40.0, 10.0, hill - mh) * smoothstep(20.0, 45.0, side));
  }
  // The sea: the land falls to a beach, or where it stands high to a cliff, then a shelf deepening out.
  let cz = bk.h2.y + 260.0 * sin(p.x / 1500.0 + 0.7) + 240.0 * fbm(p / 900.0, 3);
  let bed = w - 4.0 - 0.012 * max(p.y - cz, 0.0);
  let high = sat((h - w - 40.0) / 160.0);
  let sea = smoothstep(cz - mix(160.0, 60.0, high), cz + mix(140.0, 30.0, high), p.y);
  rock = max(rock, high * smoothstep(cz - 500.0, cz - 150.0, p.y));
  h = mix(h, bed, sea);
  // The headland: a rugged block with cliffs all round and a domed top, joined to the land between the branches;
  // its crown (where the lighthouse stands) is exact.
  let hd = bk.h3;
  var crown = 1.0;
  if (hd.z > 0.0) {
    let dq = length(p - hd.xy);
    let dh = length((p - hd.xy) * vec2f(1.0, 0.8)) + 70.0 * fbm(p / 240.0, 3) * smoothstep(40.0, 200.0, dq);
    let top = hd.w + 10.0 * fbm(p / 90.0, 3) * smoothstep(30.0, 120.0, dq) - 30.0 * (dh / hd.z) * (dh / hd.z);
    let on = smoothstep(hd.z * 1.05, hd.z * 0.72, dh);
    h = max(h, mix(bed, top, on));
    rock = max(rock, smoothstep(hd.z * 1.4, hd.z * 1.0, dh));
    crown = smoothstep(45.0, 110.0, dq);
  }
  h = mix(w - 3.0, h, smoothstep(0.0, 25.0, r.x));
  var e = 0.9 * smoothstep(0.0, 30.0, r.x) * smoothstep(w + 0.5, w + 6.0, h) * smoothstep(40.0, 150.0, side) * crown;
  L.h = h;
  L.k = select(e, 1.0 + e, rock > 0.3 && e > 0.0);
  L.m = select(0.25 + 0.75 * rock, -paddy, paddy > 0.02);
  L.v = forest * step(w + 4.0, h);
  L.x = sat(1.0 - side / 64.0);
  return L;
}

fn glacier(p: vec2f) -> Land {
  var L: Land;
  let w = bk.h2.x;
  let r = river(bend(p, 900.0, 80.0));
  let d = max(r.x, 0.0);
  let s = r.z;
  let c = bk.pads[0];
  // The trough: a flat floor of outwash, walls steep at the foot easing to a shoulder, peaks beyond.
  let fw = mix(520.0, 300.0, smoothstep(0.0, 14000.0, s)) * (0.85 + 0.4 * fbm(vec2f(s / 2600.0, 3.3), 2));
  let x = max(d - fw, 0.0);
  let run = 1500.0;
  let Hw = 1250.0 * (0.85 + 0.4 * fbmE(p / 3000.0, 4));
  let t = min(x / run, 1.0);
  let wall = Hw * (1.0 - (1.0 - t) * (1.0 - t));
  var h = w + 12.0 + wall + 0.1 * max(x - run, 0.0) + (1700.0 * ridged(p / 2800.0 + 1.0, 6) - 250.0) * smoothstep(500.0, 3600.0, x);
  let floor = 1.0 - smoothstep(0.0, 200.0, x);
  h += 5.0 * fbm(p / 180.0, 3) * floor;
  // Lateral moraines along the foot of each wall; end moraines in arcs across the floor, bowed down the valley and
  // breached by the river.
  h += 30.0 * exp(-pow((d - (fw - 90.0)) / 75.0, 2.0)) * (0.8 + 0.8 * fbm(vec2f(s / 600.0, 1.7), 2));
  for (var i = 0; i < 3; i++) {
    let s0 = 2600.0 + 2700.0 * f32(i);
    let arc = exp(-pow((s - s0 - d * d / 1800.0) / 80.0, 2.0));
    h += (24.0 - 5.0 * f32(i)) * arc * smoothstep(10.0, 110.0, r.x) * (1.0 - smoothstep(fw - 60.0, fw + 40.0, d));
  }
  // The peak at the valley's head (the first pad), and its glacier: from the cirque under the summit down the
  // headwall in an icefall to a snout at the river's head.
  let hp = horn(p - c.xy, c.w, 0.9, vec2f(1.7, 0.5));
  h = max(h, hp);
  let E = bk.pts[i32(bk.h.w) - 1].xy;
  let ax = E - c.xy; let la = length(ax); let dir = ax / la;
  let q = p - c.xy;
  let u = dot(q, dir) / la;
  let ac = abs(dot(q, vec2f(-dir.y, dir.x)));
  let gw = mix(560.0, 320.0, smoothstep(0.2, 1.0, u)) * (0.9 + 0.3 * fbm(vec2f(u * 4.0, 7.0), 2));
  let top = c.w - 1150.0;
  let zi = w + 40.0 + (top - w - 40.0) * (0.25 * (1.0 - smoothstep(0.55, 1.0, u)) + 0.6 * (1.0 - smoothstep(0.3, 0.55, u)) + 0.15 * (1.0 - smoothstep(0.08, 0.3, u)));
  let surf = zi - 70.0 * (ac / gw) * (ac / gw);
  let ice = smoothstep(gw, gw - 80.0, ac) * smoothstep(0.04, 0.1, u) * (1.0 - smoothstep(0.98, 1.03, u));
  h = mix(h, max(h, surf), ice);
  let dc = length(q);
  h = mix(c.w, min(h, c.w), smoothstep(c.z * 0.5, c.z * 1.3, dc));
  h = mix(w - 4.0, h, smoothstep(0.0, 30.0, r.x));
  let e = mix(0.9, 0.2, floor) * smoothstep(0.0, 40.0, r.x) * smoothstep(c.z * 0.6, c.z * 1.6, dc) * (1.0 - 0.85 * ice);
  L.h = h;
  L.k = e;
  L.m = select(1.0 - floor, -ice, ice > 0.05);
  L.v = smoothstep(-0.15, 0.2, fbm(p / 500.0 + 4.0, 4)) * (1.0 - ice);
  L.x = floor;
  return L;
}

fn alpine(p: vec2f) -> Land {
  var L: Land;
  let c = bk.pads[0];
  // The range: ridges low enough for a cloud sea to bury their feet, and a few far summits that stand out of it.
  var h = 700.0 + 2000.0 * ridged(bend(p, 3000.0, 500.0) / 5600.0, 6) + 160.0 * fbmE(p / 800.0, 4);
  let cs = 7000.0;
  let g = floor(p / cs);
  for (var j = -1; j <= 1; j++) { for (var i = -1; i <= 1; i++) {
    let id = g + vec2f(f32(i), f32(j));
    let o = (id + 0.25 + 0.5 * hash22(id + 3.7)) * cs;
    if (distance(o, c.xy) > 5500.0) { h = max(h, horn(p - o, 2900.0 + 950.0 * hash12(id + 7.7), hash12(id + 1.3) * 6.28, vec2f(1.6, 0.5))); }
  } }
  // The summit (the first pad: x, z, top radius, height).
  h = max(h, horn(p - c.xy, c.w, 0.6, vec2f(1.7, 0.5)));
  let d = length(p - c.xy);
  h = mix(c.w, min(h, c.w), smoothstep(c.z * 0.5, c.z * 1.3, d));
  let e = 0.9 * smoothstep(c.z * 0.8, c.z * 2.0, d) * smoothstep(bk.s2.z, bk.s2.z + 250.0, h);
  L.h = h;
  L.k = e;
  L.m = 1.0;
  L.v = 0.0;
  L.x = 0.0;
  return L;
}

fn islands(p: vec2f) -> Land {
  var L: Land;
  let w = bk.h2.x;
  // An archipelago: a sea bed, scattered skerries and stacks, and far off walls of peaks straight out of the sea.
  var h = w - 70.0 + 30.0 * fbm(p / 2000.0, 3);
  let m = fbm(p / 1700.0 + 3.0, 4);
  // The stacks stand in open water (the eye is low on it among them): skerries begin well clear of them.
  var mid = vec2f(0.0);
  for (var i = 0; i < i32(bk.h.z); i++) { mid += bk.pads[i].xy / max(bk.h.z, 1.0); }
  h = max(h, mix(w - 70.0, w + (m - 0.3) * 620.0 * (0.5 + 0.9 * ridged(p / 520.0, 5)), smoothstep(2500.0, 3400.0, distance(p, mid))));
  let rr = length(p);
  h = max(h, w + smoothstep(6500.0, 10500.0, rr) * (300.0 + 1500.0 * ridged(bend(p, 2500.0, 400.0) / 2300.0, 7)) * (0.55 + 0.6 * smoothstep(-0.2, 0.3, fbm(p / 4000.0 + 8.0, 3))) - 60.0);
  // The pads: flat-topped stacks of basalt, cliffs all round with a ragged outline, a wave-cut shelf at their feet.
  var pad = 1.0; var stack = 0.0;
  let n = i32(bk.h.z);
  for (var i = 0; i < n; i++) {
    let q = bk.pads[i];
    let dq = length(p - q.xy);
    let d = dq + 46.0 * fbm(p / 150.0 + f32(i) * 3.1, 3) * smoothstep(q.z * 0.5, q.z, dq);
    let shelf = w + 2.5 - 0.05 * max(d - q.z * 1.25, 0.0);
    let c = mix(shelf, q.w - 1.5 * smoothstep(q.z * 0.4, q.z, d), smoothstep(q.z * 1.12, q.z * 0.96, d));
    h = max(h, c - 30.0 * smoothstep(q.z * 1.25, q.z * 2.2, d));
    h = mix(q.w, h, smoothstep(q.z * 0.8, q.z * 0.96, d));
    pad = min(pad, smoothstep(q.z * 1.0, q.z * 1.5, d));
    stack = max(stack, smoothstep(q.z * 1.5, q.z * 1.0, d));
  }
  let e = 0.9 * pad * smoothstep(w + 0.5, w + 5.0, h);
  L.h = h;
  L.k = select(e, 1.0 + e, e > 0.0);
  L.m = 1.0;
  L.v = 0.0;
  L.x = stack;
  return L;
}

fn land(p: vec2f) -> Land {
  let k = i32(bk.h.x + 0.5);
  if (k == 2) { return glacier(p); }
  if (k == 3) { return alpine(p); }
  if (k == 4) { return islands(p); }
  return coast(p);
}

// ---- the weather: rain gathers downhill and cuts its way (stream power), slopes too steep to stand slide to rest
// (talus), soil creeps. One cell reads its eight neighbours and writes itself; water finds its way over the passes.
// A cell of the state: .x height, .y the land draining through it (square kilometres), .z which neighbour it drains
// to (0..7, 8 none), .w Land.k.
fn cellPos(q: vec2i, R: i32) -> vec2f { return ((vec2f(q) + 0.5) / f32(R) - 0.5) * bk.h.y; }
fn cellArea(R: i32) -> f32 { let c = bk.h.y / f32(R); return c * c * 1e-6; }
// How hard the bed at height h is (bedded rock only): the upper part of each bed is its cap.
fn bedHard(h: f32) -> f32 { let x = (h - bk.h2.x) / bk.s3.x; let f = fract(x + 0.3 * sin(x * 2.7) + 0.17 * sin(x * 0.61 + 1.0)); return smoothstep(0.5, 0.6, f) * (1.0 - smoothstep(0.93, 1.0, f)); }
// The slope a cell of this rock at this height stands at.
fn repose(k: f32, h: f32) -> f32 { return select(bk.s2.x, mix(bk.s2.x * 1.25, bk.s2.y, bedHard(h)), k > 1.0); }

@compute @workgroup_size(8, 8)
fn init(@builtin(global_invocation_id) id: vec3u) {
  let R = i32(bk.h2.z);
  let q = vec2i(id.xy);
  if (q.x >= R || q.y >= R) { return; }
  let L = land(cellPos(q, R));
  textureStore(simDst, q, vec4f(L.h, cellArea(R), 8.0, L.k));
}

@compute @workgroup_size(8, 8)
fn iter(@builtin(global_invocation_id) id: vec3u) {
  let R = i32(bk.h2.z);
  let q = vec2i(id.xy);
  if (q.x >= R || q.y >= R) { return; }
  let c = textureLoad(simSrc, q, 0);
  let cell = bk.h.y / f32(R);
  let bedded = c.w > 1.0;
  let e = select(c.w, c.w - 1.0, bedded);
  let hard = select(0.0, bedHard(c.x), bedded);
  let rest = repose(c.w, c.x);
  var off = array<vec2i, 8>(vec2i(-1, -1), vec2i(0, -1), vec2i(1, -1), vec2i(-1, 0), vec2i(1, 0), vec2i(-1, 1), vec2i(0, 1), vec2i(1, 1));
  var best = 0.0; var rcv = 8; var hr = c.x; var low = 1e9; var mean = 0.0; var cnt = 0.0;
  var area = cellArea(R);
  var slide = 0.0; var lat = 0.0;
  for (var i = 0; i < 8; i++) {
    let qq = q + off[i];
    if (qq.x < 0 || qq.y < 0 || qq.x >= R || qq.y >= R) { continue; }
    let n = textureLoad(simSrc, qq, 0);
    let dist = cell * select(1.0, 1.41421, off[i].x != 0 && off[i].y != 0);
    let dh = c.x - n.x;
    // The steepest way down, a little unsure of itself so channels do not follow the grid.
    let s = dh / dist * (0.85 + 0.3 * hash12(vec2f(q) * 1.7 + f32(i) * 13.1));
    if (s > best) { best = s; rcv = i; hr = n.x; }
    low = min(low, n.x); mean += n.x; cnt += 1.0;
    if (i32(n.z + 0.5) == 7 - i) { area += n.y; }
    // A big stream beside and below pulls its bank down.
    if (dh > 0.0) { lat = max(lat, sqrt(n.y) * dh); }
    // Talus: what stands steeper than the higher cell's rock can hold slides to the lower.
    if (dh > 0.0 && e > 0.0) { slide -= max(dh - rest * dist, 0.0); }
    if (dh < 0.0 && e > 0.0 && n.w > 0.0) { slide += max(-dh - repose(n.w, n.x) * dist, 0.0); }
  }
  var h = c.x;
  if (e > 0.0) {
    let k = e * mix(1.0, bk.s3.y, hard);
    // Streams cut by the water they carry; below the area a channel needs to begin, a slope is left to slide and creep.
    let cut = bk.s.x * cell * k * max(pow(area, bk.s.y) - pow(bk.s3.w, bk.s.y), 0.0) * best;
    if (rcv < 8) { h = max(c.x - cut, hr + 0.002 * cell); }
    else if (cnt > 0.0) { h = mix(low, mean / cnt, 0.5) + 0.002 * cell; }
    h -= min(bk.s.w * k * lat, max(h - low, 0.0) * 0.5);
    h += bk.s2.w * slide;
    h += bk.s.z * k * (mean / max(cnt, 1.0) - c.x);
    // Nothing digs below its lowest neighbour: no new hollows.
    h = max(h, min(c.x, low + 0.001 * cell));
  }
  textureStore(simDst, q, vec4f(h, area, f32(rcv), c.w));
}

// The state as what the weather did: height less the land's own, for the next level to add to its finer land.
@compute @workgroup_size(8, 8)
fn delta(@builtin(global_invocation_id) id: vec3u) {
  let R = i32(bk.h2.z);
  let q = vec2i(id.xy);
  if (q.x >= R || q.y >= R) { return; }
  let c = textureLoad(simSrc, q, 0);
  textureStore(simDst, q, vec4f(c.x - land(cellPos(q, R)).h, c.yzw));
}

fn bsp(f: f32) -> vec4f { let f2 = f * f; let f3 = f2 * f; return vec4f((1.0 - 3.0 * f + 3.0 * f2 - f3), (3.0 * f3 - 6.0 * f2 + 4.0), (-3.0 * f3 + 3.0 * f2 + 3.0 * f + 1.0), f3) / 6.0; }
// A level of twice the cells from the one below: the finer land plus what the weather did so far, spread smoothly.
@compute @workgroup_size(8, 8)
fn up(@builtin(global_invocation_id) id: vec3u) {
  let R = i32(bk.h2.z);
  let q = vec2i(id.xy);
  if (q.x >= R || q.y >= R) { return; }
  let Rc = R / 2;
  let x = (vec2f(q) + 0.5) * 0.5 - 0.5;
  let i0 = vec2i(floor(x)); let f = x - floor(x);
  let wx = bsp(f.x); let wy = bsp(f.y);
  var dl = 0.0; var ar = 0.0;
  for (var j = 0; j < 4; j++) { for (var i = 0; i < 4; i++) {
    let s = textureLoad(simSrc, clamp(i0 + vec2i(i - 1, j - 1), vec2i(0), vec2i(Rc - 1)), 0);
    dl += wx[i] * wy[j] * s.x; ar += wx[i] * wy[j] * s.y;
  } }
  let L = land(cellPos(q, R));
  textureStore(simDst, q, vec4f(L.h + select(0.0, dl, L.k > 0.0), ar * bk.s3.z, 8.0, L.k));
}

// What the scene reads: the height split in two halves that 16-bit floats hold exactly (.r in steps of 16 m, .g the
// rest), the relief the shader cuts and the forest; and beside it how open the sky is over each cell, the water
// that gathers through it, what the weather laid down or took, and the kind's own channel.
@compute @workgroup_size(8, 8)
fn fin(@builtin(global_invocation_id) id: vec3u) {
  let R = i32(bk.h2.z);
  let q = vec2i(id.xy);
  if (q.x >= R || q.y >= R) { return; }
  let c = textureLoad(simSrc, q, 0);
  let cell = bk.h.y / f32(R);
  let hi = vec2i(R - 1);
  let L = land(cellPos(q, R));
  let gx = textureLoad(simSrc, min(q + vec2i(1, 0), hi), 0).x - textureLoad(simSrc, max(q - vec2i(1, 0), vec2i(0)), 0).x;
  let gz = textureLoad(simSrc, min(q + vec2i(0, 1), hi), 0).x - textureLoad(simSrc, max(q - vec2i(0, 1), vec2i(0)), 0).x;
  let slope = length(vec2f(gx, gz)) / (2.0 * cell);
  // Sky over the cell: the horizon's height in eight directions.
  var vis = 0.0;
  for (var a = 0; a < 8; a++) {
    let ang = (f32(a) + 0.5 * hash12(vec2f(q))) * 0.7853982;
    let dir = vec2f(cos(ang), sin(ang));
    var hz = 0.0;
    // From some 45 m out to a kilometre.
    var rr = max(44.0 / cell, 1.0);
    for (var j = 0; j < 6; j++) {
      let s = textureLoad(simSrc, clamp(q + vec2i(round(dir * rr)), vec2i(0), hi), 0).x;
      hz = max(hz, (s - c.x) / (rr * cell));
      rr *= 1.9;
    }
    vis += 1.0 - hz / sqrt(1.0 + hz * hz);
  }
  let ao = vis / 8.0;
  // The area drained, on a log scale from 200 square metres (0) to some 50 km2 (1).
  let flow = sat(log2(max(c.y / 0.0002, 1.0)) / 18.0);
  let dep = sat(0.5 + (c.x - L.h) / 160.0);
  let kind = i32(bk.h.x + 0.5);
  let w = bk.h2.x;
  var m = L.m; var v = L.v;
  if (kind == 5) {
    if (m < 0.0) { m *= 1.0 - smoothstep(0.75, 1.0, slope); }
    else { m *= smoothstep(0.45, 0.85, slope); }
    let tended = smoothstep(1.0, 1.8, v);
    v = mix(min(v, 1.0) * (1.0 - smoothstep(0.65, 1.0, slope)) * (0.55 + 0.9 * smoothstep(0.25, 0.6, flow)) * (1.0 - smoothstep(900.0, 1500.0, c.x)), 1.0, tended) * (1.0 - smoothstep(0.6, 0.95, -m));
    if (m > 0.0) { m *= 1.0 - tended; }
  } else if (kind == 2) {
    if (m >= 0.0) { m = smoothstep(0.5, 0.9, slope); }
    v *= (1.0 - smoothstep(0.7, 1.0, slope)) * smoothstep(w + 14.0, w + 40.0, c.x) * (1.0 - smoothstep(w + 420.0, w + 760.0, c.x)) * (1.0 - L.x * 0.8);
  } else {
    m = smoothstep(0.5, 0.9, slope);
    if (kind == 4) { m = max(m, L.x * smoothstep(w + 1.0, w + 6.0, c.x)); }
  }
  let h16 = round(c.x / 16.0) * 16.0;
  textureStore(outH, q, vec4f(h16, c.x - h16, m, sat(v)));
  textureStore(outA, q, vec4f(ao, flow, dep, L.x));
}
`;

/** Terrain lookups for the scene pass: the baked textures, the relief cut into them, the slope. */
export const TERR_EXACT = /* wgsl */ `
@group(0) @binding(9) var terrAux: texture_2d<f32>;
// The land's two textures (client/lib/film/land.ts bakes them, mirrored beyond the square): terrTex holds the height
// in two halves (.r + .g, metres), the relief the shader cuts (.b: below 0 paddies or ice, above 0 rock ledges) and
// the forest (.a); terrAux holds how open the sky is over the cell (.r), the water gathered through it (.g, a log
// scale), what the weather laid down or took (.b, 0.5 for nothing, 80 m either way) and the kind's own (.a: the
// coast's path, the glacier's floor, the islands' stacks).
fn terrUV(xz: vec2f) -> vec2f { return xz / u.v[15].x + 0.5; }
fn terrBase(xz: vec2f) -> vec3f { let s = textureSampleLevel(terrTex, mirS, terrUV(xz), 0.0); return vec3f(s.r + s.g, s.b, s.a); }
fn terrAuxAt(xz: vec2f) -> vec4f { return textureSampleLevel(terrAux, clampS, 1.0 - abs(fract(terrUV(xz) * 0.5) * 2.0 - 1.0), 0.0); }
/** Metres a render pixel spans at t metres from the eye. */
fn terrPix(t: f32) -> f32 { return t * 2.0 * u.v[1].w / u.v[4].y; }

// What the shader cuts into the baked height, at shading resolution: a step function of a smooth height stays sharp
// however coarse the bake. Every cut widens with the pixel, so far off it fades into the smooth land instead of
// shimmering.
const TERRACE = 7.0;
const BANK = 0.3;
/** The most terrPost raises the baked height (metres). */
const RELIEF_UP = 15.0;
fn terraceK(h: f32, xz: vec2f) -> f32 {
  let wv = textureSampleLevel(noise2, repS, xz / 900.0, 0.0);
  let w2 = textureSampleLevel(noise2, repS, xz / 160.0, 0.0);
  return (h + 6.0 * (wv.r - 0.5) + 3.0 * (w2.g - 0.5)) / TERRACE;
}
/** A rock bed's thickness for the kind (metres): the ledges the shader cuts. */
fn ledge(k: i32) -> f32 { return select(select(26.0, 30.0, k == 5), 11.0, k == 4); }
// The surface at xz over the baked cell b (terrBase), seen from t metres away.
fn terrPost(b: vec3f, xz: vec2f, t: f32) -> f32 {
  var h = b.x;
  let k = terrKind();
  let px = terrPix(t);
  if (b.y < -0.02) {
    if (k == 5) {
      // Paddies: flat treads and short steep banks along the hill's contours, their lines wandering a little.
      let tk = terraceK(h, xz);
      let bank = clamp(2.5 * px / TERRACE, BANK, 1.0);
      h = mix(h, (floor(tk) + smoothstep(1.0 - bank, 1.0, fract(tk))) * TERRACE, -0.97 * b.y);
    } else {
      // Ice: crevasses across the flow, seracs where it breaks.
      let cv = n2t(vec2f(xz.x / 330.0, xz.y / 71.0), t, 71.0);
      h -= -b.y * 14.0 * smoothstep(0.56, 0.7, cv.r) * (1.0 - smoothstep(4.0, 30.0, px));
    }
  } else if (b.y > 0.02) {
    // Rock: its beds stand as ledges, and crags roughen them.
    let L = ledge(k);
    let cr = n2t(xz / 83.0, t, 83.0); let cr2 = n2t(xz / 19.0, t, 19.0);
    if (k == 2 || k == 3) {
      // Massive rock: buttresses and crags, no beds.
      let cr0 = n2t(xz / 260.0, t, 260.0);
      return h + b.y * (9.0 * (cr0.r - 0.5) + 5.0 * (cr.r - 0.5) + 2.2 * (cr.b - 0.5) + 1.5 * (cr2.g - 0.5)) + b.z * (5.0 + 9.0 * n2t(xz / 64.0, t, 64.0).g);
    }
    let wv = n2t(xz / 700.0, t, 700.0);
    let kk = (h + 22.0 * (wv.r - 0.5)) / L; let i = floor(kk); let f = kk - i;
    // Each bed has its own hardness: a few stand as cliffs over a bench, most as plain slope, and a ledge comes and
    // goes along the face. Far off, where a pixel covers a bed, they are gone.
    let hard = fract(sin(i * 127.1) * 43758.5453);
    let bank = clamp(3.0 * px / L, 0.3, 1.0);
    let amt = b.y * smoothstep(0.3, 0.8, hard) * (1.0 - smoothstep(0.5, 1.0, bank)) * smoothstep(0.25, 0.5, wv.g);
    h += (smoothstep(1.0 - bank, 1.0, f) - f) * L * amt;
    h += b.y * (5.0 * (cr.r - 0.5) + 2.2 * (cr.b - 0.5) + 1.5 * (cr2.g - 0.5));
  }
  if (b.z > 0.02) {
    // Forest: a canopy of crowns.
    h += b.z * (5.0 + 9.0 * n2t(xz / 64.0, t, 64.0).g);
  }
  return h;
}
// The land at xz: .x its height, .y the relief, .z the forest (.w unused).
fn terr(xz: vec2f) -> vec4f {
  let b = terrBase(xz);
  return vec4f(terrPost(b, xz, length(vec3f(xz.x, b.x, xz.y) - eye())), b.y, b.z, 0.0);
}
// A paddy's state at xz: .x how much of a flooded tread (still water), .y the grassy lip at the tread's edge. wk is
// how many steps of the hill a pixel covers: where it nears one, the tread and the lip give way to their share of a
// step, so far paddies are an even sheen and never sparkle.
fn paddy(xz: vec2f, wk: f32) -> vec2f {
  let b = terrBase(xz);
  if (terrKind() != 5 || b.y > -0.5) { return vec2f(0.0); }
  let k = terraceK(b.x, xz);
  let f = fract(k);
  // Whole paddies flood together: chosen by the step and the place along it.
  let far = smoothstep(0.35, 0.9, wk);
  let pick = textureSampleLevel(noise2, repS, xz / 1400.0, 1.0).b;
  let e = 0.5 * wk;
  let tread = (1.0 - smoothstep(1.0 - BANK - 0.12 - e, 1.0 - BANK - 0.04 + e, f)) * smoothstep(0.02 - e, 0.06 + e, f);
  let wet = smoothstep(0.3, 0.36, pick) * mix(tread, 1.0 - BANK - 0.12, far);
  let lip = mix(smoothstep(1.0 - BANK - 0.12 - e, 1.0 - BANK - 0.03, f) * (1.0 - smoothstep(1.0 - BANK + 0.02, 1.0 - BANK + 0.1 + e, f)), 0.12, far);
  return vec2f(wet, lip) * smoothstep(0.5, 0.8, -b.y);
}
// The baked height's slope at xz (metres a metre, along x and z): differenced over a cell either way through the
// sampler, so it turns smoothly across cell edges where the bilinear surface itself creases.
fn terrGrad(xz: vec2f) -> vec2f {
  let e = u.v[15].x / f32(textureDimensions(terrTex).x);
  return vec2f(terrBase(xz + vec2f(e, 0.0)).x - terrBase(xz - vec2f(e, 0.0)).x, terrBase(xz + vec2f(0.0, e)).x - terrBase(xz - vec2f(0.0, e)).x) / (2.0 * e);
}
`;
/** The height texture is 16-bit float in two halves, filterable everywhere: both variants read it alike. */
export const TERR_FILTERED = TERR_EXACT;
export const TERR_MANUAL = TERR_EXACT;

/** Scene pass: the terrain's march, normal, soft shadow, materials and shading. */
export const TERRAIN_SCENE = /* wgsl */ `
// ---- terrain
fn terrKind() -> i32 { return i32(u.v[15].y + 0.5); }
fn marchTerrain(ro: vec3f, rd: vec3f, tmax: f32, steps: i32) -> f32 {
  let maxH = u.v[15].w;
  var t = 1.0;
  if (ro.y > maxH) {
    if (rd.y >= 0.0) { return INF; }
    t = max(t, (ro.y - maxH) / -rd.y);
  }
  var lt = t; var ld = 0.0;
  let hs = hq();
  let n = select(steps, steps * 4, hs);
  let k = select(0.45, 0.25, hs);
  let fl = select(1.0, 0.35, hs);
  for (var i = 0; i < n; i++) {
    let p = ro + rd * t;
    let b = terrBase(p.xz);
    // Well above the land the baked height is enough; near it, the cut surface.
    var d = p.y - b.x - RELIEF_UP;
    if (d < 6.0 + t * 0.004) { d = p.y - terrPost(b, p.xz, t); }
    if (d < 0.002 * t) {
      if (i == 0) { return t; }
      return mix(lt, t, ld / max(ld - d, 1e-4));
    }
    if (p.y > maxH && rd.y > 0.0) { return INF; }
    lt = t; ld = d;
    // Half the height above ground, as no slope is steeper than about 2; a floor that grows slowly with distance,
    // so thin crests far off are not stepped over.
    t += max(d * k, (0.3 + t * 0.006) * fl);
    if (t > tmax) { break; }
  }
  return INF;
}
// The surface's normal at xz, t metres from the eye, over the baked cell b with slope g: the cut surface differenced
// across a pixel on the baked height taken as a plane.
fn terrNormalAt(b: vec3f, g: vec2f, xz: vec2f, t: f32) -> vec3f {
  let e = max(0.6 * terrPix(t), 0.04);
  let hx = terrPost(vec3f(b.x + g.x * e, b.yz), xz + vec2f(e, 0.0), t) - terrPost(vec3f(b.x - g.x * e, b.yz), xz - vec2f(e, 0.0), t);
  let hz = terrPost(vec3f(b.x + g.y * e, b.yz), xz + vec2f(0.0, e), t) - terrPost(vec3f(b.x - g.y * e, b.yz), xz - vec2f(0.0, e), t);
  return normalize(vec3f(-hx, 2.0 * e, -hz));
}
fn terrNormal(xz: vec2f, t: f32) -> vec3f { return terrNormalAt(terrBase(xz), terrGrad(xz), xz, t); }
fn softShadow(ro: vec3f, rd: vec3f) -> f32 {
  if (rd.y <= -0.05) { return 0.0; }
  let maxH = u.v[15].w;
  var res = 1.0; var t = 4.0;
  let hs = hq();
  let t0 = length(ro - eye());
  for (var i = 0; i < select(32, 120, hs); i++) {
    let p = ro + rd * t;
    if (p.y > maxH) { break; }
    let b = terrBase(p.xz);
    var h = p.y - b.x - RELIEF_UP;
    if (h < 8.0) { h = p.y - terrPost(b, p.xz, t0); }
    res = min(res, 10.0 * h / t);
    if (res < 0.001) { break; }
    t += clamp(h * select(0.6, 0.3, hs), select(5.0 + t * 0.012, 2.0 + t * 0.004, hs), 600.0);
  }
  return smoothstep(0.0, 1.0, res);
}

// What the land is made of at a point: its colour, how much snow lies on it, how rough its grain is to the light,
// and how wet (a sheen).
struct Mat { alb: vec3f, snow: f32, grain: f32, wet: f32 }
// Bedded rock's colour at height h on a face with normal n: beds by height (bent a little along the face), thin
// beds within them, and weathering streaks down the face (laid on the face's own plane, so nothing stretches).
fn rockColor(k: i32, p: vec3f, n: vec3f, t: f32) -> vec3f {
  let h = p.y + (n2(p.xz / 1900.0).a - 0.5) * 70.0;
  let s1 = n2(vec2f(h / 420.0, 0.31)).r;
  let s2 = n2t(vec2f(h / 53.0, 0.77), t, 53.0).b;
  let wx = n.x * n.x / max(n.x * n.x + n.z * n.z, 1e-4);
  let face = mix(n2t(vec2f(p.x / 31.0, p.y / 110.0), t, 31.0).r, n2t(vec2f(p.z / 31.0, p.y / 110.0), t, 31.0).r, wx);
  var c = vec3f(0.0);
  if (k == 5) {
    // Sandstone: red-brown and buff beds, pale thin ones, dark varnished ones. The thin beds show on faces; on a
    // slope they are under rubble of the mean colour.
    let steep = smoothstep(0.35, 0.8, 1.0 - n.y);
    c = mix(vec3f(0.27, 0.15, 0.1), vec3f(0.43, 0.29, 0.19), smoothstep(0.3, 0.7, s1));
    c = mix(c, vec3f(0.5, 0.4, 0.3), 0.4 * steep * smoothstep(0.52, 0.75, s2));
    c = mix(c, vec3f(0.17, 0.11, 0.09), 0.4 * steep * smoothstep(0.55, 0.8, 1.0 - s2) * smoothstep(0.4, 0.7, s1));
  } else if (k == 4) {
    c = mix(vec3f(0.028, 0.028, 0.034), vec3f(0.075, 0.068, 0.062), s2);
  } else {
    c = mix(vec3f(0.125, 0.12, 0.125), vec3f(0.29, 0.27, 0.25), smoothstep(0.3, 0.7, s1));
    c = mix(c, vec3f(0.36, 0.3, 0.24), 0.5 * smoothstep(0.58, 0.8, s2));
  }
  return c * (0.62 + 0.76 * face);
}
// Snow at p: above the snowline (which wanders, and dips in hollows where drifts lie), on slopes that hold it.
fn snowAt(p: vec3f, slope: f32, ax: vec4f, t: f32) -> f32 {
  let sn = u.v[15].z;
  if (sn > 50000.0) { return 0.0; }
  let wob = (n2(p.xz / 2100.0).r - 0.5) * 520.0 + (n2t(p.xz / 190.0, t, 190.0).r - 0.5) * 150.0;
  let line = sn + wob - 260.0 * smoothstep(0.3, 0.7, ax.g) - 240.0 * (0.8 - ax.r);
  let alt = smoothstep(line - 110.0, line + 110.0, p.y);
  // Steep faces shed it, less so high up where it plasters them, and in gullies.
  let holds = 1.0 - smoothstep(0.8, 1.25, slope - 0.35 * smoothstep(line + 200.0, line + 1200.0, p.y) - 0.3 * smoothstep(0.35, 0.7, ax.g));
  return alt * holds;
}
// b: terrBase; ax: terrAuxAt; slope: the baked land's (metres a metre); n: the surface normal.
fn terrMat(p: vec3f, n: vec3f, b: vec3f, ax: vec4f, slope: f32, t: f32) -> Mat {
  var M: Mat;
  let k = terrKind();
  let wl = u.v[10].x;
  let big = n2(p.xz / 2300.0);
  let mid = n2t(p.xz / 310.0, t, 310.0);
  let fine = n2t(p.xz / 23.0, t, 23.0);
  let dep = ax.b - 0.5;
  let rock = rockColor(k, p, n, t);
  // Bare rock where the land is steep, sooner where the weather cut deep; scree where it laid the rubble down.
  let sl = slope + (fine.r - 0.5) * 0.25 + (mid.g - 0.5) * 0.2 + min(max(-dep, 0.0) * 0.6, 0.12);
  var rw = smoothstep(0.62, 0.9, sl);
  let scree = smoothstep(0.015, 0.08, dep) * smoothstep(0.3, 0.55, slope) * (1.0 - rw);
  M.grain = 0.5; M.wet = 0.0; M.snow = 0.0;
  var c = rock;
  if (k == 5) {
    // Meadow, drier and yellower on open ridges, lush and dark in the gullies; forest; bare ground high up.
    let dry = sat(0.5 + (mid.r - 0.5) * 1.5 + (big.r - 0.5) * 1.4 + (ax.r - 0.82) * 1.6 - smoothstep(0.25, 0.6, ax.g) * 0.9 + slope * 0.4);
    var green = mix(vec3f(0.065, 0.13, 0.035), vec3f(0.3, 0.26, 0.11), dry) * (0.8 + 0.4 * fine.b);
    // Scrub: dark clumps, thicker where water gathers.
    let scrub = smoothstep(0.52, 0.66, fine.g + 0.25 * (mid.b - 0.5) + 0.2 * smoothstep(0.2, 0.6, ax.g) - 0.15 * dry);
    green = mix(green, vec3f(0.04, 0.07, 0.025), 0.75 * scrub * (1.0 - smoothstep(600.0, 2500.0, t) * 0.5));
    let high = smoothstep(1150.0, 1750.0, p.y + (mid.a - 0.5) * 300.0);
    green = mix(green, vec3f(0.27, 0.24, 0.13), high);
    rw = max(rw, high * smoothstep(0.35, 0.7, sl));
    let wood = mix(vec3f(0.025, 0.065, 0.02), vec3f(0.05, 0.1, 0.03), fine.g) * (0.8 + 0.4 * mid.b);
    var ground = mix(green, wood, smoothstep(0.15, 0.6, b.z));
    // Paddies: their banks are grass too, a shade darker, never bare striped rock.
    let pw = smoothstep(0.1, 0.5, -b.y);
    ground = mix(ground, mix(vec3f(0.12, 0.17, 0.05), vec3f(0.08, 0.16, 0.04), mid.r), pw);
    rw *= 1.0 - pw;
    let tal = mix(vec3f(0.34, 0.2, 0.13), vec3f(0.42, 0.3, 0.2), fine.r);
    rw *= 1.0 - 0.9 * smoothstep(0.5, 0.9, b.z);
    c = mix(mix(ground, tal, scree * (1.0 - pw) * (1.0 - smoothstep(0.2, 0.5, b.z))), rock, rw);
    // Sand and shingle along the waterline, dark and wet where the water just was.
    let shore = smoothstep(wl + 5.5, wl + 1.5, p.y + (fine.r - 0.5) * 2.0) * (1.0 - rw);
    c = mix(c, mix(vec3f(0.5, 0.43, 0.32), vec3f(0.4, 0.36, 0.3), mid.g), shore);
    M.wet = smoothstep(wl + 1.4, wl + 0.2, p.y);
    c *= 1.0 - 0.45 * M.wet;
    // The worn path along the spine.
    c = mix(c, vec3f(0.42, 0.34, 0.22), smoothstep(0.84, 0.94, ax.a));
    M.grain = mix(0.45, 1.0, rw);
  } else if (k == 2) {
    // A glacial valley: an outwash floor of grey gravel bars, moraine rubble, a band of dark forest and dull turf
    // under the snowline, rock above.
    let turf = mix(vec3f(0.09, 0.12, 0.05), vec3f(0.2, 0.19, 0.1), sat(0.5 + (mid.r - 0.5) * 1.6));
    let wood = vec3f(0.018, 0.04, 0.022) * (0.75 + 0.5 * fine.g);
    var ground = mix(turf, wood, smoothstep(0.15, 0.6, b.z));
    let bars = n2t(vec2f(p.x / 140.0, p.z / 520.0) + (mid.ba - 0.5) * 0.3, t, 140.0);
    let gravel = mix(vec3f(0.2, 0.2, 0.2), vec3f(0.36, 0.35, 0.33), bars.r) * (0.85 + 0.3 * fine.r);
    ground = mix(ground, gravel, ax.a * (1.0 - smoothstep(wl + 18.0, wl + 40.0, p.y)));
    let tal = mix(vec3f(0.2, 0.19, 0.18), vec3f(0.3, 0.28, 0.26), fine.r);
    c = mix(mix(ground, tal, scree * (1.0 - smoothstep(0.2, 0.5, b.z))), rock, rw);
    M.wet = smoothstep(wl + 1.2, wl + 0.2, p.y);
    c *= 1.0 - 0.4 * M.wet;
    M.grain = mix(0.5, 1.0, rw);
    // Ice: blue where it breaks, dirty along its edges.
    let ice = smoothstep(0.1, 0.5, -b.y);
    let blue = mix(vec3f(0.36, 0.5, 0.58), vec3f(0.62, 0.74, 0.8), fine.r);
    c = mix(c, mix(blue, vec3f(0.3, 0.29, 0.28), 0.5 * smoothstep(0.45, 0.25, -b.y) + 0.25 * smoothstep(0.55, 0.75, mid.b)), ice);
  } else if (k == 4) {
    // Basalt, black sand, a little moss on the flat tops.
    let moss = vec3f(0.03, 0.05, 0.022) * (0.7 + 0.6 * fine.g);
    let flat = (1.0 - rw) * smoothstep(wl + 6.0, wl + 14.0, p.y);
    c = mix(rock, moss, flat * smoothstep(0.4, 0.6, mid.r) * 0.8);
    c = mix(c, vec3f(0.035, 0.034, 0.036), smoothstep(wl + 4.0, wl + 1.0, p.y) * (1.0 - rw));
    M.wet = smoothstep(wl + 2.5, wl + 0.2, p.y);
    M.grain = 0.9;
  } else {
    let tal = mix(vec3f(0.17, 0.165, 0.16), vec3f(0.27, 0.255, 0.24), fine.r);
    c = mix(mix(tal, rock, 0.35), rock, max(rw, 0.3));
    M.grain = 1.0;
  }
  if (k != 5) {
    // Snow lies by the surface's own slope where crags stand out of the face, not only the face's.
    M.snow = snowAt(p, mix(slope, sqrt(max(1.0 - n.y * n.y, 0.0)) / max(n.y, 0.05), 0.6), ax, t);
    if (k == 2) { M.snow = max(M.snow * (1.0 - smoothstep(0.15, 0.6, b.z) * 0.6), smoothstep(0.1, 0.5, -b.y) * smoothstep(0.5, 0.62, fine.r + (p.y - wl) / 2500.0)); }
    let sc = mix(vec3f(0.8, 0.84, 0.9), vec3f(0.9, 0.92, 0.95), fine.b);
    c = mix(c, sc, M.snow);
    M.grain = mix(M.grain, 0.22, M.snow);
  }
  M.alb = c;
  return M;
}
// The colour of the land at p for something that only needs that (the bed under shallow water).
fn terrAlbedo(p: vec3f, n: vec3f, a: vec4f) -> vec3f {
  let t = length(p - eye());
  return terrMat(p, n, a.xyz, terrAuxAt(p.xz), sqrt(max(1.0 - n.y * n.y, 0.0)) / max(n.y, 0.05), t).alb;
}
fn shadeTerrain(p: vec3f, rd: vec3f, t: f32, cheap: bool) -> vec3f {
  let b = terrBase(p.xz);
  let ax = terrAuxAt(p.xz);
  let g = terrGrad(p.xz);
  var n = terrNormalAt(b, g, p.xz, t);
  let M = terrMat(p, n, b, ax, length(g), t);
  var alb = M.alb;
  // Grain finer than the cut surface: a tilt from two scales of noise, gone where a pixel covers them.
  let g0 = n2t(p.xz / 37.0, t, 37.0); let g1 = n2t(p.xz / 7.0, t, 7.0); let g2 = n2t(p.xz / 1.3, t, 1.3);
  n = normalize(n + M.grain * vec3f((g0.b - 0.5) * 0.45 + (g1.b - 0.5) * 0.5 + (g2.b - 0.5) * 0.35, 0.0, (g0.a - 0.5) * 0.45 + (g1.a - 0.5) * 0.5 + (g2.a - 0.5) * 0.35));
  let s = sunDir();
  var sh = 1.0;
  if (!cheap) { sh = softShadow(p + vec3f(0.0, 1.5, 0.0) + n * 1.0, s); }
  var pd = vec2f(0.0);
  if (terrKind() == 5) {
    pd = paddy(p.xz, terrPix(t) * length(g) / TERRACE);
    // The lip of each paddy: a soft bright band of grass.
    alb = mix(alb, vec3f(0.3, 0.38, 0.1), pd.y * 0.7);
  }
  let sc = sunColorAt(p);
  let ndl = dot(n, s);
  // Snow takes the light a little past the terminator (it scatters within), and warms where the low sun grazes it.
  let wrap = 0.25 * M.snow;
  let dif = sat((ndl + wrap) / (1.0 + wrap)) * sh;
  // The sky's light, less in hollows and under walls (baked), and a little of the sunlit land's own back up.
  let ao = mix(1.0, ax.r, 0.85) * mix(1.0, 0.7 + 0.3 * smoothstep(0.0, 0.5, 1.0 - ax.g), 0.6);
  let amb = (skyAmb() * (0.55 + 0.45 * n.y) + auroraAmb()) * ao;
  let bounce = sc * alb * (0.1 + 0.25 * (1.0 - ax.r)) * sat(0.5 - 0.5 * n.y + 0.3 * (1.0 - ax.r)) * max(s.y + 0.05, 0.0);
  var col = alb * (sc * dif + amb + lights(p, n)) + bounce;
  if (M.snow > 0.0 && !cheap) {
    let low = 1.0 - smoothstep(0.05, 0.4, s.y);
    col += alb * sc * M.snow * low * vec3f(1.0, 0.55, 0.4) * 0.22 * pow(sat(1.0 - abs(ndl)), 3.0) * (0.3 + 0.7 * sh);
    let hlf = normalize(s - rd);
    col += sc * M.snow * sh * pow(max(dot(n, hlf), 0.0), 70.0) * 0.5;
  }
  if (M.wet > 0.0 && !cheap) {
    let r = reflect(rd, n);
    let F = 0.03 + 0.5 * pow(1.0 - max(dot(n, -rd), 0.0), 5.0);
    col += M.wet * F * (skyColor(normalize(vec3f(r.x, abs(r.y) + 0.03, r.z)), false) * 0.7 + sc * sh * pow(max(dot(r, s), 0.0), 200.0) * 4.0);
  }
  if (pd.x > 0.0) {
    // A flooded paddy: still water mirroring the sky and the sun, a little stirred, over dark mud.
    let ripple = textureSampleLevel(noise2, repS, p.xz / 6.0 + vec2f(tnow() * 0.02, 0.0), 0.0).ba - 0.5;
    let wn = normalize(vec3f(ripple.x * 0.03, 1.0, ripple.y * 0.03));
    let r = reflect(rd, wn);
    let F = 0.02 + 0.98 * pow(1.0 - max(dot(wn, -rd), 0.0), 5.0);
    let mud = vec3f(0.05, 0.045, 0.03) * (sc * max(s.y, 0.0) + skyAmb()) * 0.6;
    let glint = sc * pow(max(dot(r, s), 0.0), 900.0) * 30.0 * sh;
    // Seen from above, the water mostly mirrors the warm low sky (as a camera exposed for the sunlit land sees it).
    let sk = skyColor(normalize(vec3f(r.x, mix(max(r.y, 0.0), 0.06, 0.5), r.z)), false) * 0.7;
    col = mix(col, mix(mud, sk + glint, max(F, 0.5)), pd.x);
  }
  return col;
}

`;

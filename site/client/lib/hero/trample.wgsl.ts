/**
 * The grass where a body goes through it (trample.ts has the why and the CPU half). Two pieces of WGSL:
 *
 * TRAMPLE_VS, in every module that draws the plants (and so in the probes' copy of SCENE): the bodies' capsules and
 * each rooted plant's bend as group 0 bindings 7 and 8, and `trample`, which a plant's vertex goes through after
 * `plant`: the bend (a way on the ground, an angle) applied about the root, length kept, the wind's sway still in it;
 * then, near a body, each vertex put out of every capsule it is in (a ribbon's edge against a leg), unless it is in
 * the last centimetre and a half over the ground, under a body lying there.
 *
 * TRAMPLE_CS, the compute pass `Engine.render` runs before the shadow pass, one thread a rooted plant: the least bend
 * that keeps its middle line (the three segments the picture draws) out of every capsule, by a margin, the way away
 * from the body; and what it remembers of being pressed (how far, which way, when it was let go, how long it was
 * held down), from which it springs back: a damped spring of about a second, each blade a little after its
 * neighbour and at its own stiffness, or, pressed long (lain on), a slow rise over half a minute: a nest.
 */

/** Rooted plants never go into a body by more than this (metres): the solve's margin is wider. */
export const TRAMPLE_SKIN = 0.004;
/** Under a body lying on the ground, the last this much over the ground is not asked to be out of it (metres). */
export const TRAMPLE_FLOOR = 0.015;
/**
 * Held pressed down (bent a radian or more) longer than the first of these (seconds), a plant comes back partly slowly;
 * longer than the second, all slowly (a nest: half a minute).
 */
export const TRAMPLE_NEST = [0.6, 3] as const;

// Layout of `bodyCaps` (trample.ts `Trample.data`): [0] the time, the step since the last frame, how many capsules, 1 to
// forget; [1 + k] body k's bounding sphere (centre, radius; radius < 0: not there); [5 + k] its capsules, first and
// how many; [9 + 2 i] capsule i's end a and radius, [10 + 2 i] its end b and whose.
export const TRAMPLE_VS = /* wgsl */ `
@group(0) @binding(7) var<storage, read> bodyCaps: array<vec4f>;
// Each rooted plant's bend now: the way on the ground (x, z), the angle, and how much of it is at the root (trFold),
// plus 2 if a body is within reach of it; then what it remembers (TRAMPLE_CS).
@group(0) @binding(8) var<storage, read> trampled: array<vec4f>;
const TR_SKIN = ${TRAMPLE_SKIN};
const TR_FLOOR = ${TRAMPLE_FLOOR};
// Lain flat, a blade's height over the ground: half the floor, so the ground's dips between two of its vertices (a
// few millimetres) do not lift it over the floor. As low as TR_LOW, by a body, a vertex lies flat.
const TR_LIE = ${TRAMPLE_FLOOR * 0.5};
const TR_LOW = 0.02;
// The bend: from the root, the angle grows along the blade (a curve) for a little bend, and is all at the root (a
// fold) as it nears flat (the bend that lays it on the ground, flat), so a blade pressed flat lies flat. How much of
// it is at the root: r. A point c of the middle line (from the root) bent by th toward d: its own lean along d is
// kept as the angle it starts at, and its distance from the root is kept; it goes no lower than TR_LIE over the ground
// (bent further, it lies there: a blade that leans another way, or curves, lies down all along).
fn trFold(th: f32, flat: f32) -> f32 { return mix(0.3, 1.0, smoothstep(0.45, 0.95, th / max(flat, 0.3))); }
fn trBend(c: vec3f, H: f32, d: vec2f, th: f32, r: f32) -> vec3f {
  let u = dot(c.xz, d);
  let ac = c.xz - u * d;
  let l = length(vec2f(u, c.y));
  let a = min(atan2(u, max(c.y, 1e-4)) + th * r, acos(clamp(TR_LIE / max(l, 1e-4), 0.0, 1.0)));
  let b = th * (1.0 - r) / max(H, 0.02);
  var q = l * vec2f(sin(a), cos(a));
  if (b * l > 1e-3) { q = vec2f(cos(a) - cos(a + b * l), sin(a + b * l) - sin(a)) / b; }
  return vec3f(ac.x + q.x * d.x, q.y, ac.y + q.x * d.y);
}
// How far a point p of a plant rooted at root (the ground there g0) is moved down to lie on the ground where it falls
// away, the lower the more: lying, it follows the ground down; standing, it is as the bend has it. (Where the ground
// rises, a slab say, it goes under it, out of sight: lifted onto a slab it would stand up at its edge.)
fn trDrape(p: vec3f, root: vec3f, g0: f32) -> f32 {
  let low = 1.0 - smoothstep(TR_LIE, 3.0 * TR_LIE, p.y - root.y);
  return select(0.0, min(groundAt(p.xz).x - g0, 0.0) * low, low > 0.0);
}
// How far the bend turns the blade at c (for its normal).
fn trTurn(c: vec3f, H: f32, th: f32, r: f32) -> f32 {
  return th * (r + (1.0 - r) * min(length(c) / max(H, 0.02), 1.0));
}
// The closest point of segment a..b to p.
fn trOnSeg(p: vec3f, a: vec3f, b: vec3f) -> vec3f {
  let ab = b - a;
  return a + ab * clamp(dot(p - a, ab) / max(dot(ab, ab), 1e-12), 0.0, 1.0);
}
// The distance between segments p0..p1 and q0..q1.
fn trSegSeg(p0: vec3f, p1: vec3f, q0: vec3f, q1: vec3f) -> f32 {
  let u = p1 - p0;
  let v = q1 - q0;
  let w = p0 - q0;
  let a = dot(u, u);
  let e = dot(v, v);
  let f = dot(v, w);
  var s = 0.0;
  var t = 0.0;
  if (a < 1e-12) {
    t = clamp(f / max(e, 1e-12), 0.0, 1.0);
  } else {
    let c = dot(u, w);
    if (e < 1e-12) {
      s = clamp(-c / a, 0.0, 1.0);
    } else {
      let b = dot(u, v);
      let den = a * e - b * b;
      s = select(0.0, clamp((b * f - c * e) / den, 0.0, 1.0), den > 1e-12);
      t = (b * s + f) / e;
      if (t < 0.0) { t = 0.0; s = clamp(-c / a, 0.0, 1.0); } else if (t > 1.0) { t = 1.0; s = clamp((b - c) / a, 0.0, 1.0); }
    }
  }
  return length(p0 + u * s - q0 - v * t);
}
// Which bodies (a bit each) are within reach of a point, reach metres round it.
fn trNear(p: vec3f, reach: f32) -> u32 {
  var near = 0u;
  for (var k = 0u; k < 4u; k++) {
    let s = bodyCaps[1u + k];
    if (s.w >= 0.0 && distance(p, s.xyz) < s.w + reach) { near |= 1u << k; }
  }
  return near;
}
// A rooted plant's vertex (after plant: p) bent as TRAMPLE_CS has its bend, then put out of the bodies. ix: the
// instance; v, i0, i1 as plant had them.
fn trample(p: Plant, v: vec4f, i0: vec4f, i1: vec4f, ix: u32) -> Plant {
  if (i1.w >= 0.5) { return p; }
  let bend = trampled[ix * 2u];
  let near = bend.w > 1.5;
  if (bend.z < 1e-4 && !near) { return p; }
  let r = bend.w - select(0.0, 2.0, near);
  var o = p;
  let H = i0.w;
  // (What is across the blade, or round a flower's middle, is kept level; its middle line is bent. A frond's z is
  // its middle line's arch, a head's is round its middle.)
  let cy = cos(i1.x);
  let sy = sin(i1.x);
  let wl = vec2f(v.x, select(0.0, v.z, i1.z >= 50.0)) * H;
  let side = vec3f(wl.x * cy + wl.y * sy, 0.0, -wl.x * sy + wl.y * cy);
  let c = p.pos - i0.xyz - side;
  if (bend.z >= 1e-4) {
    let d = bend.xy;
    o.pos = i0.xyz + trBend(c, H, d, bend.z, r) + side;
    // Lying, it lies on the ground as the ground goes (down a slope from its root, not over it in the air).
    o.pos.y += trDrape(o.pos, i0.xyz, groundAt(i0.xz).x);
    let f = trTurn(c, H, bend.z, r);
    let nd = dot(o.nrm.xz, d);
    let nr = vec2f(nd * cos(f) + o.nrm.y * sin(f), -nd * sin(f) + o.nrm.y * cos(f));
    o.nrm = vec3f(o.nrm.x + (nr.x - nd) * d.x, nr.y, o.nrm.z + (nr.x - nd) * d.y);
  }
  if (near) {
    // The shorter way out: off the capsule, or down onto the ground (lying under a body, where the ground falls away
    // from its root, say). Low under a body's middle it goes down whichever is shorter: put out sideways, it would
    // stand off the body's underside while its neighbour lay flat, and the blade between them would cut through the
    // body. (Twice over: put out of one capsule, a vertex may be in the next.) Anything over where it would lie goes,
    // though the floor is a little higher: the blade between two vertices just under the floor may rise over it. And
    // as low as TR_LOW, within a third of the plant of a body (as far as its neighbours along it), it lies down too: a
    // blade from beside a paw to under it is flat, not standing off the paw's side and cutting through it to lie
    // beneath. (A centimetre lower: nothing to see.)
    let g = groundAt(o.pos.xz).x;
    let bodies = trNear(o.pos, 0.02);
    for (var twice = 0; twice < 2; twice++) {
      for (var k = 0u; k < 4u; k++) {
        if ((bodies & (1u << k)) == 0u) { continue; }
        let rg = bodyCaps[5u + k];
        for (var i = u32(rg.x); i < u32(rg.x + rg.y); i++) {
          let A = bodyCaps[9u + 2u * i];
          let B = bodyCaps[10u + 2u * i];
          let q = trOnSeg(o.pos, A.xyz, B.xyz);
          let dv = o.pos - q;
          let dl = length(dv);
          let want = A.w + TR_SKIN * 0.5;
          let lie = o.pos.y - (g + TR_LIE);
          if (lie > 0.0005 && lie < TR_LOW && dl < want + H / 3.0) {
            o.pos.y = g + TR_LIE;
          } else if (dl < want && lie > 0.0005) {
            if (lie < want - dl || (dv.y < -0.5 * dl && o.pos.y - g < want)) {
              o.pos.y = g + TR_LIE;
            } else {
              o.pos = q + select(vec3f(0.0, 1.0, 0.0), dv / dl, dl > 1e-6) * want;
              o.pos.y = max(o.pos.y, g + 0.002);
            }
          }
        }
      }
    }
  }
  return o;
}
`;

/**
 * The compute pass: one thread a rooted plant (`trInst`: the plants' instances, three vec4s each; `trState`: two
 * vec4s each, the bend now (what TRAMPLE_VS reads) and what it remembers: the bend it was let go at as a way times an
 * angle (x, y), the second it was let go (z), how long it was held pressed down (w, seconds)).
 */
export const TRAMPLE_CS = /* wgsl */ `
@group(1) @binding(0) var<storage, read> trInst: array<vec4f>;
@group(1) @binding(1) var<storage, read_write> trState: array<vec4f>;
const TR_MARGIN = 0.012;
// Pressed flat, a plant is bent this much further than flat (rad): as the wind moves it, it stays lying, as the bend stops
// there (trBend).
const TR_OVER = 0.3;
const TR_NEST = vec2f(${TRAMPLE_NEST[0]}, ${TRAMPLE_NEST[1]});
// Whether p (on the plane of a triangle p0 p1 p2 with normal n) is inside it.
fn trInTri(p: vec3f, p0: vec3f, p1: vec3f, p2: vec3f, n: vec3f) -> bool {
  return dot(cross(p1 - p0, p - p0), n) >= 0.0 && dot(cross(p2 - p1, p - p1), n) >= 0.0 && dot(cross(p0 - p2, p - p2), n) >= 0.0;
}
// The distance from segment a..b to the triangle p0 p1 p2 inside (its edges are the caller's).
fn trSegFace(a: vec3f, b: vec3f, p0: vec3f, p1: vec3f, p2: vec3f) -> f32 {
  let n0 = cross(p1 - p0, p2 - p0);
  let nl = length(n0);
  if (nl < 1e-9) { return 1e9; }
  let n = n0 / nl;
  let da = dot(a - p0, n);
  let db = dot(b - p0, n);
  if (da * db < 0.0 && trInTri(a + (b - a) * (da / (da - db)), p0, p1, p2, n)) { return 0.0; }
  var best = 1e9;
  if (trInTri(a - da * n, p0, p1, p2, n)) { best = abs(da); }
  if (trInTri(b - db * n, p0, p1, p2, n)) { best = min(best, abs(db)); }
  return best;
}
// The distance from segment a..b to the quad l0 r0 r1 l1 (two triangles, folded along l0..r1 if it is not flat).
fn trSegQuad(a: vec3f, b: vec3f, l0: vec3f, r0: vec3f, r1: vec3f, l1: vec3f) -> f32 {
  var best = min(trSegFace(a, b, l0, r0, r1), trSegFace(a, b, l0, r1, l1));
  best = min(best, min(trSegSeg(a, b, l0, r0), trSegSeg(a, b, r0, r1)));
  best = min(best, min(trSegSeg(a, b, r1, l1), trSegSeg(a, b, l1, l0)));
  return min(best, trSegSeg(a, b, l0, r1));
}
// Whether a quad goes into a body named in near (within its capsules and TR_MARGIN).
fn trQuadIn(l0: vec3f, r0: vec3f, r1: vec3f, l1: vec3f, near: u32) -> bool {
  for (var k = 0u; k < 4u; k++) {
    if ((near & (1u << k)) == 0u) { continue; }
    let rg = bodyCaps[5u + k];
    for (var i = u32(rg.x); i < u32(rg.x + rg.y); i++) {
      let A = bodyCaps[9u + 2u * i];
      if (trSegQuad(A.xyz, bodyCaps[10u + 2u * i].xyz, l0, r0, r1, l1) < A.w + TR_MARGIN) { return true; }
    }
  }
  return false;
}
// Whether the plant, bent by th toward d, goes into a body named in near, above gy: its middle line (root, then pts)
// as a ribbon, side across from it each way at the root and at each of pts (kept level, as the bend keeps it), and a
// flower's head (head: its half-width, of the height; 0 for none) as a level square round the tip. (A ribbon, not
// lines: a leg goes between a blade's middle and its edge, and an arm between a frond's.)
fn trInside(root: vec3f, pts: array<vec3f, 3>, side: array<vec3f, 4>, head: f32, H: f32, d: vec2f, th: f32, flat: f32, near: u32, g0: f32) -> bool {
  // Its middle line bent and lying on the ground as TRAMPLE_VS draws it, and the floor: the lowest under any of it
  // (the ground steps up at a slab's edge, and what is over the ground on this side of it is over the floor).
  var line: array<vec3f, 4>;
  line[0] = root;
  var low = g0;
  let r = trFold(th, flat);
  for (var j = 1u; j < 4u; j++) {
    line[j] = root + trBend(pts[j - 1u], H, d, th, r);
    let g = groundAt(line[j].xz).x;
    line[j].y += min(g - g0, 0.0) * (1.0 - smoothstep(TR_LIE, 3.0 * TR_LIE, line[j].y - root.y));
    low = min(low, g);
  }
  let gy = low + TR_FLOOR;
  for (var j = 0u; j < 3u; j++) {
    var l0 = line[j] - side[j];
    var r0 = line[j] + side[j];
    var l1 = line[j + 1u] - side[j + 1u];
    var r1 = line[j + 1u] + side[j + 1u];
    // (What is under the floor is cut off: each edge from where it rises over it. hl0 and the rest: how far over.)
    let hl0 = l0.y - gy;
    let hr0 = r0.y - gy;
    let hl1 = l1.y - gy;
    let hr1 = r1.y - gy;
    if (max(hl0, hl1) <= 0.0 && max(hr0, hr1) <= 0.0) { continue; }
    if (hl0 < 0.0) { l0 = mix(l0, l1, clamp(-hl0 / max(hl1 - hl0, 1e-6), 0.0, 1.0)); }
    if (hl1 < 0.0) { l1 = mix(l1, l0, clamp(-hl1 / max(hl0 - hl1, 1e-6), 0.0, 1.0)); }
    if (hr0 < 0.0) { r0 = mix(r0, r1, clamp(-hr0 / max(hr1 - hr0, 1e-6), 0.0, 1.0)); }
    if (hr1 < 0.0) { r1 = mix(r1, r0, clamp(-hr1 / max(hr0 - hr1, 1e-6), 0.0, 1.0)); }
    if (trQuadIn(l0, r0, r1, l1, near)) { return true; }
  }
  if (head > 0.0 && line[3].y > gy - 0.03 * H) {
    let u = normalize(side[1]) * H * head;
    let v = vec3f(-u.z, 0.0, u.x);
    let c = line[3] + vec3f(0.0, 0.02 * H, 0.0);
    if (trQuadIn(c - u - v, c + u - v, c + u + v, c - u + v, near)) { return true; }
  }
  return false;
}
// The bend toward d that lays it flat (all along, TR_LIE over the ground: under the floor), from its lean now.
fn trFlat(pts: array<vec3f, 3>, H: f32, d: vec2f) -> f32 {
  var most = 0.3;
  for (var j = 0u; j < 3u; j++) {
    let l = length(vec2f(dot(pts[j].xz, d), pts[j].y));
    most = max(most, acos(clamp(TR_LIE / max(l, 1e-4), 0.0, 1.0)) - atan2(dot(pts[j].xz, d), max(pts[j].y, 1e-4)));
  }
  return min(most, 3.0);
}
// How much of the bend it was let go at a blade still has, age seconds after, having been held down dwell seconds.
fn trRecover(age: f32, dwell: f32, key: f32) -> f32 {
  let h = hash11(key * 5.17);
  // (Each lets go a little after its neighbour, and springs at its own rate.)
  let tau = age - 0.22 * h;
  if (tau <= 0.0) { return 1.0; }
  let w = 6.2831853 / (0.75 + 0.4 * hash11(key * 2.31));
  let z = 0.55;
  let wd = w * sqrt(1.0 - z * z);
  let spring = exp(-z * w * tau) * (cos(wd * tau) + z * w / wd * sin(wd * tau));
  // Lain on, it stays down, rising slowly over half a minute.
  let slow = exp(-pow(tau / (12.0 + 10.0 * h), 1.7));
  return mix(spring, slow, smoothstep(TR_NEST.x, TR_NEST.y, dwell));
}
@compute @workgroup_size(64) fn trampleStep(@builtin(global_invocation_id) id: vec3u) {
  let ix = id.x;
  if (ix >= arrayLength(&trState) / 2u) { return; }
  let i0 = trInst[ix * 3u];
  var i1 = trInst[ix * 3u + 1u];
  let i2 = trInst[ix * 3u + 2u];
  if (i1.w >= 0.5) { return; }
  let hd = bodyCaps[0];
  var mem = trState[ix * 2u + 1u];
  if (hd.w > 0.5) { mem = vec4f(0.0, 0.0, -1e4, 0.0); }
  // (A flower's head is solved as its stem: the same place, height and number, so it stays on it.)
  i1.z -= step(50.0, i1.z) * 100.530965;
  let H = i0.w;
  let root = i0.xyz;
  let key = i1.z;
  let near = trNear(root, H * 1.05 + TR_MARGIN);
  let held = mem.xy * trRecover(hd.x - mem.z, mem.w, key);
  let hl = length(held);
  var th = hl;
  var dn = select(vec2f(1.0, 0.0), held / hl, hl > 1e-6);
  // (A blade upright and alone: nothing to do.)
  if (near == 0u && hl < 1e-4) {
    trState[ix * 2u] = vec4f(1.0, 0.0, 0.0, 0.0);
    trState[ix * 2u + 1u] = mem;
    return;
  }
  // Its middle line as the picture draws it (a third, two thirds, the tip), as the wind has it now. (A fern's frond
  // arches out, and each leaflet sways as its foot on the stem does: plants.ts.)
  let fern = i2.w < 0.7;
  var pts: array<vec3f, 3>;
  for (var j = 0u; j < 3u; j++) {
    let s = select(f32(j + 1u) / 3.0, array<f32, 3>(0.333, 0.667, 0.994)[j], fern);
    let w = select(s, array<f32, 3>(0.229, 0.614, 0.871)[j], fern);
    pts[j] = plant(vec4f(0.0, s, select(0.0, 0.55 * s * s, fern), w), i0, i1, i2, 1.0).pos - root;
  }
  var flat = trFlat(pts, H, dn);
  if (near != 0u) {
    // How far across it reaches at the root, a third, two thirds and the tip, of its height (plants.ts: a blade
    // narrowing to its tip; a frond's leaflets, widest in its middle), and a stem's flower round its tip.
    var wide = array<f32, 4>(0.13, 0.105, 0.059, 0.026);
    if (fern) { wide = array<f32, 4>(0.0, 0.34, 0.34, 0.2); }
    let head = select(0.0, 0.125, i2.w >= 0.7 && i2.w < 0.95);
    let across = vec3f(cos(i1.x), 0.0, -sin(i1.x)) * H;
    let side = array<vec3f, 4>(across * wide[0], across * wide[1], across * wide[2], across * wide[3]);

    // The way away from the body: from the nearest points of the capsules' middles, the nearer the more.
    let mid = root + 0.5 * (pts[0] + pts[1]);
    var away = vec2f(0.0);
    var core = vec2f(0.0);
    for (var k = 0u; k < 4u; k++) {
      if ((near & (1u << k)) == 0u) { continue; }
      let rg = bodyCaps[5u + k];
      core += mid.xz - bodyCaps[1u + k].xz;
      for (var i = u32(rg.x); i < u32(rg.x + rg.y); i++) {
        let A = bodyCaps[9u + 2u * i];
        let dv = mid - trOnSeg(mid, A.xyz, bodyCaps[10u + 2u * i].xyz);
        let w = max(A.w + 0.6 * H + TR_MARGIN - length(dv), 0.0);
        away += normalize(dv.xz + 1e-4 * normalize(mid.xz - bodyCaps[1u + k].xz + vec2f(1e-5, 0.0))) * w * w;
      }
    }
    if (dot(away, away) < 1e-12) { away = core; }
    let d = select(vec2f(1.0, 0.0), normalize(away), dot(away, away) > 1e-12);
    let top = trFlat(pts, H, d);
    let gy = groundAt(root.xz).x;
    let gn = gy;
    if (trInside(root, pts, side, head, H, d, 0.0, top, near, gy)) {
      // The least bend that clears it; none does (the body is over its root), flat (under the floor's last
      // centimetre and a half, where a body lying is on the grass).
      var lo = 0.0;
      var hi = top + TR_OVER;
      for (var t = 0.06; t < top; t += 0.06) {
        if (!trInside(root, pts, side, head, H, d, t, top, near, gy)) { hi = t; break; }
        lo = t;
      }
      for (var it = 0; it < 5; it++) {
        let m = 0.5 * (lo + hi);
        if (trInside(root, pts, side, head, H, d, m, top, near, gy)) { lo = m; } else { hi = m; }
      }
      // Held further already (it was bent more), and clear that way: it stays as it was while the body is on it. Not
      // clear that way, it goes the body's way, bent as far as it was if that is clear too (no jump up).
      if (hi >= hl || trInside(root, pts, side, head, H, dn, hl, flat, near, gn)) {
        th = select(hi, min(hl, top + TR_OVER), hl > hi && !trInside(root, pts, side, head, H, d, min(hl, top + TR_OVER), top, near, gy));
        dn = d;
        flat = top;
        // (How long it was held down counts from when it was last up: forgetting it as it comes up would change how
        // it comes up, a jump.)
        mem = vec4f(d * th, hd.x, select(mem.w, 0.0, hl < 0.01) + hd.y * step(1.0, th));
      } else {
        // (Held as it is: the body is still on it, and it does not spring back from under it.)
        mem = vec4f(dn * hl, hd.x, mem.w + hd.y * step(1.0, hl));
      }
    } else if (hl > 1e-4 && trInside(root, pts, side, head, H, dn, hl, flat, near, gn)) {
      // Clear standing, but a body has come down on it as it lies bent (a foot on a blade still springing back): it is
      // pressed further down its own way, to clear it, or flat.
      var lo = hl;
      var hi = flat + TR_OVER;
      for (var t = hl + 0.06; t < flat; t += 0.06) {
        if (!trInside(root, pts, side, head, H, dn, t, flat, near, gn)) { hi = t; break; }
        lo = t;
      }
      for (var it = 0; it < 5; it++) {
        let m = 0.5 * (lo + hi);
        if (trInside(root, pts, side, head, H, dn, m, flat, near, gn)) { lo = m; } else { hi = m; }
      }
      th = hi;
      mem = vec4f(dn * th, hd.x, mem.w + hd.y * step(1.0, th));
    }
  }
  trState[ix * 2u] = vec4f(dn, th, trFold(th, flat) + select(0.0, 2.0, near != 0u));
  trState[ix * 2u + 1u] = mem;
}
`;

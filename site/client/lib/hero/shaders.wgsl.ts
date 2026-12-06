/**
 * The WGSL of the fire keeper diorama (client/lib/hero/engine.ts runs it). Five kinds of draw and two full-screen
 * passes:
 *
 *   solid     the one mesh of every built part (mesh.ts), each vertex moved by its bone
 *   plant     instanced blades, fronds and leaves, bent by the wind in the vertex shader
 *   card      instanced camera-facing cards: the flat print-style flames, sparks, steam, fireflies
 *   (solid and plant also draw depth-only into the sun's shadow map)
 *   compose   ink lines (between outline ids, at depth steps and at creases), ambient occlusion
 *   present   the tilt-shift blur at the picture's top and bottom, paper grain, the model's shadow on the page
 *
 * The scene pass writes two targets: colour (lit, sRGB-encoded; alpha says how far above white the pixel goes on a
 * screen that can show it, `hot`) and `mark` (view-space normal xy, a spare,
 * and the outline id / 255). Depth is the depth buffer itself, read by the full-screen passes.
 *
 * The uniform block `G` is laid out by engine.ts (`U` there names every offset); keep the two in step.
 */
import { EYE, REEL } from './motion';
import { AIR_WGSL } from './flow';
import { GUST, WIND_WGSL } from './wind';
import { TRAMPLE_CS, TRAMPLE_VS } from './trample.wgsl';
import { BONE, BONES, CATWALK, FLOOR, GLASS, GLASS_KINDS, MUD, PAD, PLACES, POOLS, PRINTS, ROBOT_PRINT, FOX_PRINT, ROOF, SLAB, SOLIDS, SPILLS } from './world';

/** The spare mark (solidF) that says a pixel is a bird's: compose quantises it to BIRD_PALETTE alone. */
export const BIRD_MARK = 0.005;

/** The big things that stand in the firebox's light and throw a shadow in it (world.ts SOLIDS, as boxes). */
const BLOCKS = SOLIDS.filter((s) => ['machine', 'cabinets', 'socket', 'desk', 'crate', 'drum', 'drum-lying', 'stove', 'post', 'husk-terminal'].includes(s.name));

/** A number as WGSL writes a float. */
const f = (v: number) => (Number.isInteger(v) ? `${v}.0` : `${+v.toFixed(5)}`);

/**
 * Above white, on a screen that has the range (engine.ts `Engine.hdr`), times paper white's light: the scene's own
 * lights (the fire's core, sparks, a lamp's glass, the screen's letters, a flash's palest) go up to `fire`, and
 * lightning's channel alone above that, up to `bolt`. composeF's alpha carries it: 0..`scene` is the scene's
 * lift (0 white, `scene` the fire's peak), `scene`..1 the bolt's (presentF `aboveWhite`, the one curve).
 */
export const HDR = { fire: 4, bolt: 8, scene: 0.8 } as const;

export const COMMON = /* wgsl */ `
struct Light { pos: vec4f, col: vec4f };
struct G {
  viewProj: mat4x4f,
  sunProj: mat4x4f,
  camRight: vec4f,   // w: world units per internal pixel
  camUp: vec4f,      // w: the camera's place on the world's art-pixel grid, rightwards, mod 4
  camFwd: vec4f,     // w: half the depth range, world units
  camPos: vec4f,     // w: the same, downwards
  sunDir: vec4f,     // to the sun; w: time, seconds
  sunCol: vec4f,     // w: how near the stroke whose bolt is drawn, 1 overhead .. 0 at sky.ts BOLT_FAR (its size)
  skyCol: vec4f,     // w: how bright the cloud is lit from inside by a stroke, any distance, 0..1 (sheet lightning)
  gndCol: vec4f,     // w: the height of standing water (the flagstones' top), which the mirror image is taken about
  wind: vec4f,       // xz the way it blows, z its strength (wind.ts works the gusts out from these); w spare
  ptr: vec4f,        // the pointer on the ground (world), w: strength
  res: vec4f,        // internal width, height, and their inverses
  misc: vec4f,       // x: screen scroll, y: typing 0..1, z: shadow texel (world), w: focus band
  shade: vec4f,      // x: device pixels to an art pixel, y: light shafts 0..1, zw: the picture's slide when enlarged, device pixels
  hover: vec4f,      // x: the thing under the pointer, its WHO (mesh.ts), 0 for nothing; y: 1 the check's plant; z: 1 no ink (Engine.inkOff); w spare
  hoverR: vec4f,     // the bolt (composeF boltAt): x its channel's brightness now, 0..1, y its shape, z where across the picture (0..1); w: how many of the rain's petals have fallen, 0..1
  fire: vec4f,       // the firebox door, for the heat above it; w: 1 while the scene is drawn as the water mirrors it
  wx: vec4f,         // weather: rain falling, wetness, how full the hollows are, fog and mist (each 0..1)
  wx2: vec4f,        // x: mist lifting, y: how far the cloud shadows have slid, z: cloud cover, w: 1 if water mirrors
  lit: array<vec4f, 4>,
  lights: array<Light, 12>,
  rings: array<vec4f, 6>,  // where something stepped in water: x, z, when (the smooth clock), how hard
  walk: array<vec4f, 2>,   // the robot and the fox: x, z, half their width, their top (y)
  bones: array<mat4x4f, ${BONES}>,
  roof: array<vec4f, ${(ROOF.nx * ROOF.nz) / 4}>,
  quiet: vec4f,      // the quiet side of the picture (engine.ts View.quiet): 1 where a*u + b*v is past w, 0 before z
  spin: array<vec4f, 2>,   // the tape unit's reels (motion.ts): angle, speed (radians a second), the tape's radius on it
  hdr: vec4f,        // x: 1 when the canvas has the range above white (HDR); y: 1 shows where, 2 the dimmed look; z spare; w: a near flash, 0..1
  mood: vec4f,       // the weather felt (engine.ts): x a storm's cold and weight, y the relief of clearing, z fog's hush, w the dark of the hour, 0..1
  prints: array<vec4f, ${PRINTS}>,  // footprints, newest first (behave.ts Sim.print): x, z, when (the smooth clock), code
};
@group(0) @binding(0) var<uniform> g: G;
// The ivy's hanging strands, point by point (ivy.ts Ropes, engine.ts writes them each frame): xyz where the point is.
@group(0) @binding(5) var<storage, read> ivyNodes: array<vec4f>;

// A world point on the picture. While the mirror image is drawn (fire.w) the world is turned over about the water's
// plane first: the same camera then sees, at each pixel, exactly what the water there throws back.
fn clipOf(w: vec3f) -> vec4f {
  var p = w;
  if (g.fire.w > 0.5) { p.y = 2.0 * g.gndCol.w - p.y; }
  return g.viewProj * vec4f(p, 1.0);
}
// In the mirror image nothing at or under the water's plane is drawn (it would hide what the water mirrors).
// (The mirror image also leaves out the wood far behind the clearing: the sky lies in the water there.)
fn sunk(p: vec3f) -> bool { return g.fire.w > 0.5 && (p.y < g.gndCol.w + 0.004 || p.x + p.z < -12.0); }
fn hash21(p: vec2f) -> f32 {
  var q = fract(p * vec2f(123.34, 456.21));
  q += dot(q, q + 45.32);
  return fract(q.x * q.y);
}
fn hash11(x: f32) -> f32 { return fract(sin(x * 91.3458) * 47453.5453); }
fn vnoise(p: vec2f) -> f32 {
  let i = floor(p);
  let f = fract(p);
  let u = f * f * (3.0 - 2.0 * f);
  return mix(mix(hash21(i), hash21(i + vec2f(1.0, 0.0)), u.x), mix(hash21(i + vec2f(0.0, 1.0)), hash21(i + vec2f(1.0, 1.0)), u.x), u.y);
}
fn litOf(i: u32) -> f32 { return g.lit[i / 4u][i % 4u]; }
// The colour target's alpha: how far above white a pixel goes where the screen can show it (0 not at all, 1 the
// hottest: presentF). In the mirror image alpha is how much of the pixel is covered, so nothing is said there.
fn hot(h: f32) -> f32 { return select(1.0 - 0.8 * clamp(h, 0.0, 1.0), 1.0, g.fire.w > 0.5); }
fn toLinear(c: vec3f) -> vec3f { return pow(c, vec3f(2.2)); }

// The one wind: the gust fronts that everything the wind moves reads (wind.ts).
${WIND_WGSL}${AIR_WGSL}// The quiet side: the part of the picture the page's words lie over (the right of a wide picture, the top of a tall
// one). 0 outside it, 1 well inside. There the wood stands in deep shade: big dark shapes, nothing bright, little
// motion; its depth is in a few steps of value, not in detail.
fn quietAt(wpos: vec3f) -> f32 {
  let d = wpos - g.camPos.xyz;
  let uv = vec2f(0.5) + vec2f(dot(d, g.camRight.xyz), -dot(d, g.camUp.xyz)) / (g.camRight.w * g.res.xy);
  return smoothstep(g.quiet.z, g.quiet.w, dot(uv, g.quiet.xy));
}
// The fire in the wind, as it feels and not as a flue would do it. x: how hard the gust is on the flame now (it
// lays the flame over and flattens it, tears the sparks off downwind, makes the coals flare and the light gutter);
// y: the lull after it (the gust gone, the flame stands back up a little taller and the light swells: it breathes).
// Felt even in a fair breeze, most in a storm, hardly in fog.
fn draught() -> vec2f {
  let amt = clamp(0.3 + 0.55 * (g.wind.z - 0.6), 0.0, 1.0);
  let now = gustWide(g.fire.xyz, 0.12, 0.07) * amt;
  let late = gustWide(g.fire.xyz, 1.1, 0.22) * amt;
  return vec2f(now, max(late - now, 0.0));
}
// The fire's light in the wind: it gutters while a front is on it and swells back after.
fn gutter() -> f32 { let d = draught(); return 1.0 - 0.34 * d.x + 0.3 * d.y; }
// How high the roof over a place (x, z) is: the catwalk's deck, the underside of a crown; 0 under open sky.
fn roofAt(p: vec2f) -> f32 {
  let c = vec2i(floor(p - vec2f(${f(ROOF.x0)}, ${f(ROOF.z0)})));
  if (c.x < 0 || c.y < 0 || c.x >= ${ROOF.nx} || c.y >= ${ROOF.nz}) { return select(0.0, 5.5, p.y < ${f(ROOF.z0)}); }
  let i = c.y * ${ROOF.nx} + c.x;
  return g.roof[i / 4][i % 4];
}
// ---- The rain's drops. ----
// Each drop falls as the physics has it: 5 to 9 m/s straight down (the heavier the faster) plus the wind where it is,
// which is the grass's own gust field. So calm rain is all but upright, a shower leans a little, and only a storm's
// gust front lays it over, for as long as the front takes to pass. The drops stand in eight slabs across the view,
// one behind another through the clearing; in a slab they fall in columns an art pixel wide, each at its own depth,
// so where they land is scattered over the ground and not in rows. The streaks in the air (compose) and what a drop
// does where it lands (landing, drawn on the surface) are worked out from the same columns: streak, hit and
// splash are one thing.
const SHEETS = 8;
const SHEET_GAP = 2.25;
struct Drops { size: f32, speed: f32, lean: f32, cw: f32, len: f32, gap: f32, dens: f32 };
// The wind's push on the rain across the picture, m/s, at a place across it (one front for the whole depth).
fn rainBlow(u: f32) -> f32 {
  let p = g.camRight.xz * u;
  return dot(g.wind.xy, g.camRight.xz) * 0.59 * g.wind.z * g.wind.z * g.wind.z * (0.45 + 0.75 * gustAt(vec3f(p.x, ${f(FLOOR)}, p.y)));
}
fn dropsOf(k: i32, u: f32, blow: f32) -> Drops {
  let fk = f32(k);
  let hard = clamp(g.wx.x, 0.0, 1.0);
  // (Above 1: the sky opening after a near crack, Weather.pour: more drops and a little bigger; none falls faster.)
  let opens = clamp((g.wx.x - 1.0) / 0.35, 0.0, 1.0);
  var d: Drops;
  // Each slab has drops of its own, fine to heavy, and how they fall never changes: their speed and their spacing are
  // the slab's whatever the rain does. (They once followed how hard it rained. But a drop's place in its column is
  // the clock times its speed over its spacing, so while a shower came on every drop moved by the clock times the
  // change, up the sky, metres a second at a large clock; and as it eased they raced down past half their spacing,
  // which the eye also reads as rising. scripts/hero-rain-check.ts.) How hard it rains is how many fall (dens), and
  // how big they look, how long a streak and how big a splash (size, len): none of which moves a drop.
  let r = hash11(fk * 3.7 + 1.0);
  let heavy = 0.3 + 0.7 * r;
  d.speed = 4.0 + 5.5 * heavy;
  d.gap = max(d.speed * 0.011 * (0.5 + heavy), g.camRight.w * 1.6);
  // (Fine drizzle looks small and the wind carries it; a storm's drops are heavy and steep.)
  d.size = heavy * mix(0.55, 1.0, hard) * (1.0 + 0.2 * opens);
  // (Not all parallel: a degree or two between slabs and across the picture.)
  d.lean = blow / d.speed + (hash11(fk * 7.1 + 2.0) - 0.5) * 0.06 + 0.03 * sin(u * 0.21 + fk * 1.9);
  d.cw = g.camRight.w * (10.0 + 2.0 * f32(k % 3));
  // (A streak is as long as its drop falls in a ninetieth of a second: dots and short dashes in drizzle.)
  d.len = max(d.speed * 0.011 * (0.5 + d.size), g.camRight.w * 1.6);
  // (In drizzle the slabs of heavy drops are thinner still.)
  d.dens = min(1.0, hard * mix(0.45, 0.85, fk / 7.0) * (1.0 - 0.6 * (1.0 - hard) * r) * (1.0 + 0.45 * opens));
  return d;
}
// Where the drops of column col of slab k are, at a height yy above the floor: whose place it is (n: the drops of a
// column are numbered, one place each, gap apart) and how far above that drop's head (ph). The streaks (compose),
// what lands (landing) and the check that no drop ever goes up (scripts/hero-rain-check.ts) all ask this one.
struct Fall { n: f32, ph: f32, gap: f32 };
fn fallAt(k: i32, col: f32, yy: f32, d: Drops) -> Fall {
  let fk = f32(k);
  let h = hash11(col * 1.37 + fk * 11.0);
  var o: Fall;
  o.gap = d.gap * (9.0 + 8.0 * h);
  let fall = (yy + d.speed * g.sunDir.w) / o.gap + h * 17.0;
  o.n = floor(fall);
  o.ph = fract(fall) * o.gap;
  return o;
}
// Whether drop n of the column falls at all: how many do is how hard it rains.
fn dropFalls(k: i32, col: f32, n: f32, d: Drops) -> bool { return hash11(n * 3.1 + col * 0.71 + f32(k)) < d.dens; }
// What the drops do where they land, seen at a point p of a top. On water (kind 0): the hit, a dimple and a tiny
// crown thrown up and out, the drop that jumps back up and falls (the Worthington jet), then one or two rings
// that spread, thin and break up, pushing the mirror image as they pass. On stone and earth (1): a flat burst of
// specks and a dark wet dot. On iron and wood (2): a brighter, quicker spatter. All in whole art pixels.
// speck: bright pixels; dark: the dimple or the wet dot; ring: a ring's crest; push: which way a ring pushes the
// mirror image (world x, z; art pixels).
struct Hit { speck: f32, dark: f32, ring: f32, push: vec2f };
fn landing(p: vec3f, kind: i32) -> Hit {
  var o: Hit;
  o.speck = 0.0; o.dark = 0.0; o.ring = 0.0; o.push = vec2f(0.0);
  if (g.wx.x <= 0.004) { return o; }
  let t = g.sunDir.w;
  let mpp = g.camRight.w;
  let cosP = length(g.camFwd.xz);
  let eyeH = -g.camFwd.xz / cosP;
  let sinP = -g.camFwd.y;
  let u = dot(p.xz, g.camRight.xz);
  let e0 = dot(p.xz, eyeH);
  let yy = p.y - ${f(FLOOR)};
  let blow = rainBlow(u);
  let R = select(3.0 * mpp, 0.36, kind == 0);
  let J = select(2, 8, kind == 0);
  for (var k = 0; k < SHEETS; k++) {
    let fk = f32(k);
    let base = -8.2 + fk * SHEET_GAP;
    if (abs(e0 - base) > 0.5 * SHEET_GAP + R) { continue; }
    let d = dropsOf(k, u, blow);
    let qc = floor((u + yy * d.lean + fk * 3.17) / d.cw);
    let span = i32(ceil((R + 0.65 * abs(d.lean)) / d.cw));
    for (var dc = -span; dc <= span; dc++) {
      let col = qc + f32(dc);
      let dl = (hash11(col * 2.3 + fk * 5.7) - 0.5) * SHEET_GAP;
      let dE = e0 - (base + dl);
      let du = u - (col * d.cw + 0.5 * mpp - fk * 3.17 - (yy - dl * sinP / cosP) * d.lean);
      if (abs(dE) > R || abs(du) > R) { continue; }
      if (roofAt(p.xz - g.camRight.xz * du - eyeH * dE) > p.y + 0.3) { continue; }
      let fa = fallAt(k, col, yy, d);
      let gap = fa.gap;
      let n0 = fa.n;
      let ph = fa.ph;
      let sx = round(du / mpp);
      let sy = round(-dE * sinP / mpp);
      let rs = max(length(vec2f(du, dE)), 1e-4);
      for (var j = 0; j < J; j++) {
        let id = (n0 - f32(j)) * 3.1 + col * 0.71 + fk;
        if (!dropFalls(k, col, n0 - f32(j), d)) { continue; }
        let a = (ph + f32(j) * gap) / d.speed;
        let big = step(0.38, d.size);
        if (kind == 0) {
          if (a < 0.3 && abs(sx) < 2.5 && sy > -0.5 && sy < 2.5) {
            if (a < 0.045) { if (sx == 0.0 && sy == 0.0) { o.speck = max(o.speck, 1.0); } }
            else if (a < 0.11) {
              if (abs(sx) == 1.0 && sy == 1.0) { o.speck = max(o.speck, 0.9 * big); }
              if (sx == 0.0 && sy == 0.0) { o.dark = 1.0; }
            } else if (a < 0.17) {
              if (abs(sx) == 2.0 && sy == 1.0) { o.speck = max(o.speck, 0.4 * big); }
              if (sx == 0.0 && sy == 1.0) { o.speck = max(o.speck, big); }
            } else if (a < 0.24) { if (sx == 0.0 && sy == 2.0) { o.speck = max(o.speck, big); } }
            else if (sx == 0.0 && sy == 1.0) { o.speck = max(o.speck, 0.7 * big); }
          }
          // (Every heavy drop leaves rings; of fine drizzle one in four does.)
          if (hash11(id + 5.3) > d.size * 1.3 - 0.1) { continue; }
          let life = 0.3 + 0.55 * d.size;
          for (var r = 0; r < 2; r++) {
            let ar = a - 0.07 - 0.17 * f32(r);
            if (ar <= 0.0 || ar >= life) { continue; }
            let rad = (0.05 + 0.3 * pow(ar, 0.75)) * (0.6 + 0.5 * d.size);
            let off = abs(rs - rad) / mpp;
            let fade = pow(1.0 - ar / life, 1.5) * select(1.0, 0.6, r == 1);
            // (As it thins it breaks into arcs.)
            let whole = step(ar / life, 0.4 + 0.6 * hash21(floor(vec2f(du, dE) / (3.0 * mpp)) + col));
            if (off < 0.5 + 0.5 * abs(dE) / rs) { o.ring = max(o.ring, fade * whole); }
            o.push += (g.camRight.xz * du + eyeH * dE) / rs * (1.0 - smoothstep(0.0, 2.2, off)) * fade * 2.0;
          }
        } else if (kind == 1) {
          if (a < 0.05) { if (sx == 0.0 && sy == 0.0) { o.speck = max(o.speck, 1.0); } }
          else if (a < 0.13) { if ((abs(sx) == 1.0 && sy == 0.0) || (sx == 0.0 && sy == 1.0)) { o.speck = max(o.speck, 0.7); } }
          if (a >= 0.05 && sx == 0.0 && sy == 0.0) { o.dark = max(o.dark, 1.0 - a / 0.5); }
        } else {
          if (a < 0.035) { if (sx == 0.0 && sy == 0.0) { o.speck = max(o.speck, 1.3); } }
          else if (a < 0.085) { if ((abs(sx) == 1.0 && sy == 1.0) || (abs(sx) == 2.0 && sy == 0.0)) { o.speck = max(o.speck, 1.0); } }
        }
      }
    }
  }
  return o;
}
// Gaps in the canopy: 1 where a shaft of light comes down through one, 0 in leaf shade. The gaps stay where they
// are up in the crowns (7 m), so a patch of light on the ground moves as the trees' shadows do when the sun does,
// and lies long when the sun is low.
fn gobo(p: vec3f) -> f32 {
  let s = g.sunDir.xyz;
  let q = p.xz + s.xz * ((7.0 - p.y) / max(s.y, 0.2));
  return smoothstep(0.6, 0.74, vnoise(q * 0.3 + vec2f(g.sunDir.w * 0.012, 3.0)));
}
// A cloud's shadow sliding over the wood: the share of the sun that gets through.
fn cloudAt(p: vec3f) -> f32 {
  // Their place is a distance handed in (wx2.y), not the clock times a pace: the pace changes with the wind.
  let c = g.wx2.z * 0.3;
  return mix(0.5, 1.0, smoothstep(0.34 + c, 0.6 + c, vnoise(p.xz * 0.085 + vec2f(g.wx2.y, -g.wx2.y * 0.44) + 7.0))) * mix(0.7, 1.0, gobo(p));
}
// Standing water: how far inside the water's edge a place on the pad is (above 0 in water, more toward a hollow's
// middle). The hollows are world.ts POOLS; water.ts poolAt is this same sum for the processor: keep them in step.
const NPOOL = ${POOLS.length};
const POOL_A = array<vec4f, NPOOL>(${POOLS.map((h) => `vec4f(${f(h.x)}, ${f(h.z)}, ${f(1 / h.rx)}, ${f(1 / h.rz)})`).join(', ')});
const POOL_B = array<vec4f, NPOOL>(${POOLS.map((h) => `vec4f(${f(Math.cos(h.yaw))}, ${f(Math.sin(h.yaw))}, ${f(h.base)}, ${f(h.order)})`).join(', ')});
fn poolFill(p: vec2f) -> vec2f {
  var best = -1.0;
  var fill = 0.0;
  var pa = POOL_A;
  var pb = POOL_B;
  for (var i = 0; i < NPOOL; i++) {
    let a = pa[i];
    let b = pb[i];
    let d = p - a.xy;
    let q = vec2f(d.x * b.x + d.y * b.y, -d.x * b.y + d.y * b.x) * a.zw;
    // (The rim wobbles, more toward the outside: nothing at the middle, so a dry hollow holds no water.)
    let rim = dot(q, q) * (1.0 + 0.3 * sin(q.x * 5.0 + f32(i) * 1.7) * sin(q.y * 4.0 + f32(i) * 0.9));
    let full = max(b.z, clamp(g.wx.z * 1.6 - 0.6 * b.w, 0.0, 1.0));
    if (full - rim > best) { best = full - rim; fill = full; }
  }
  // A full hollow runs over into the next: a thin stream.
  { let a = vec2f(${f(SPILLS[0].a[0])}, ${f(SPILLS[0].a[1])}); let ab = vec2f(${f(SPILLS[0].b[0])}, ${f(SPILLS[0].b[1])}) - a; let h = clamp(dot(p - a, ab) / dot(ab, ab), 0.0, 1.0);
    best = max(best, (${f(SPILLS[0].w)} * clamp((g.wx.z - ${f(SPILLS[0].from)}) / ${f(1 - SPILLS[0].from)}, 0.0, 1.0) - length(p - a - ab * h)) * 2.0); }
  return vec2f(best, fill);
}
fn poolDeep(p: vec2f) -> f32 { return poolFill(p).x; }
// The pad's flagstones (world.ts SLAB, PAD) do not lie level: each sits a little high or low and its edge is chipped,
// so the water's edge is not the hollow's smooth outline. It steps at the joints, and is ragged along each stone.
fn slabLift(p: vec2f) -> f32 {
  let cell = floor((p - vec2f(${f(PAD.x0)}, ${f(PAD.z0)})) / ${f(SLAB)});
  return (hash21(cell * 1.7 + 3.3) - 0.5) * 0.26 + (vnoise(p * 7.0) - 0.5) * 0.08;
}
// The sky as standing water shows it: never one flat colour. Paler toward the far side of the picture and deeper
// toward the eye, with the clouds' slow drift across it.
fn skyInWater(p: vec2f) -> vec3f {
  let band = 0.5 + 0.5 * sin(dot(p, vec2f(0.7071)) * 1.25 + 0.4);
  let cl = vnoise(p * 0.6 + vec2f(g.wx2.y, -g.wx2.y * 0.44) * 2.0 + 3.0);
  // (A stroke lights the cloud from inside, unevenly: its lit undersides flash in the pools, near or far.)
  let inside = vec3f(0.62, 0.72, 0.95) * g.skyCol.w * (0.25 + 0.75 * smoothstep(0.35, 0.75, cl));
  return g.skyCol.rgb * mix(1.45, 0.72, smoothstep(0.15, 0.85, 0.55 * band + 0.45 * cl)) + g.sunCol.rgb * 0.05 + inside;
}
// The one puddle that is mud (world.ts MUD), on the trodden way: how far inside its edge a place is.
fn mudDeep(p: vec2f) -> f32 {
  let d = p - vec2f(${f(MUD.x)}, ${f(MUD.z)});
  let q = vec2f(d.x * ${f(Math.cos(MUD.yaw))} + d.y * ${f(Math.sin(MUD.yaw))}, -d.x * ${f(Math.sin(MUD.yaw))} + d.y * ${f(Math.cos(MUD.yaw))}) * vec2f(${f(1 / MUD.rx)}, ${f(1 / MUD.rz)});
  let rim = dot(q, q) * (1.0 + 0.35 * sin(q.x * 4.3 + 1.0) * sin(q.y * 3.7 + 0.4)) + (vnoise(p * 9.0) - 0.5) * 0.28 + (vnoise(p * 2.6 + 7.0) - 0.5) * 0.5;
  return max(${f(MUD.base)}, clamp(g.wx.z * 1.5, 0.0, 1.0)) - rim;
}
// The footprints on the ground at p (g.prints: behave.ts Sim.print packs each): how much of a print is there, 0..1,
// with a clean edge. Each maker's trail is its own at a glance: the robot's a machine's boot stamped in two lines set
// wide apart (tread bars and a square heel block), the fox's a neat single-file row of paws (a pad and four toes),
// drawn larger than life. Each lasts about thirty seconds on dry ground (a minute in mud or after rain; rain falling washes
// them sooner), whole for the first half, then fading smoothly away; each walker's trail is its newest two dozen,
// the last few paler toward its end.
fn printsAt(p: vec2f) -> f32 {
  let t = g.sunDir.w;
  let wet = smoothstep(0.1, 0.7, g.wx.y);
  let wash = 1.0 + 1.5 * smoothstep(0.02, 0.3, g.wx.x);
  var dark = 0.0;
  var seen = vec2f(0.0);
  for (var k = 0u; k < ${PRINTS}u; k++) {
    let e = g.prints[k];
    let age = t - e.z;
    let code = u32(e.w);
    if ((code & 8192u) != 0u) {
      // The tail fire's scorch (behave.ts printsNow): a black ragged ring of burnt grass with a sooty middle, as dark
      // as its take, fading out over a minute from when it was put out. Not a print: left out of the trails' counts.
      let sd = p - e.xy;
      let sr = length(sd);
      if (age < 0.0 || age > 60.0 || sr > 0.34) { continue; }
      let edge = 0.21 + 0.05 * (vnoise(p * 19.0) - 0.5) + 0.03 * sin(atan2(sd.y, sd.x) * 5.0 + e.x * 7.0);
      let soot = (1.0 - smoothstep(edge * 0.6, edge, sr)) * (0.8 + 0.2 * vnoise(p * 47.0));
      dark = max(dark, soot * f32((code >> 1u) & 7u) / 7.0 * (1.0 - smoothstep(15.0, 60.0, age)));
      continue;
    }
    let take = f32((code >> 1u) & 7u) / 7.0;
    let life = mix(30.0, 60.0, max(wet, step(0.95, take))) / wash;
    if (age < 0.0 || age > life) { continue; }
    let fox = (code & 1u) == 1u;
    // (Newest first: the count is how many of this walker's prints are newer.)
    let n = select(seen.x, seen.y, fox);
    seen += select(vec2f(1.0, 0.0), vec2f(0.0, 1.0), fox);
    let d = p - e.xy;
    if (dot(d, d) > 0.05 || n >= 24.0) { continue; }
    let yaw = f32((code >> 4u) & 255u) * ${f((2 * Math.PI) / 256)};
    let side = select(-1.0, 1.0, (code & 4096u) != 0u);
    let q = vec2f(dot(d, vec2f(cos(yaw), -sin(yaw))), side * dot(d, vec2f(sin(yaw), cos(yaw))));
    var m = 0.0;
    if (!fox) {
      // A machine's boot, stamped: set out from the foot (a wide stance, q.y < 0 is outward), three straight tread
      // bars across the fore sole with clear gaps between, its toe corners cut, and a separate square heel block.
      let b = q + vec2f(0.0, ${f(ROBOT_PRINT.out)});
      let fore = step(abs(b.x - 0.08), 0.08) * step(abs(b.y), 0.056 - 0.8 * max(b.x - 0.13, 0.0));
      let bars = step(fract(b.x / 0.056), 0.6);
      let heel = step(abs(b.x + 0.085), 0.04) * step(abs(b.y), 0.046);
      m = max(fore * bars, heel);
    } else {
      // A fox's paw, drawn larger than life so the trail reads from afar: an oval heel pad, two front toes ahead of
      // two side toes, each with a claw nick past it. (Laid on the walk line: behave.ts puts them in single file.)
      let k = q / ${f(FOX_PRINT.scale)};
      let pad = (k + vec2f(0.012, 0.0)) / vec2f(0.022, 0.027);
      m = step(dot(pad, pad), 1.0);
      for (var j = 0; j < 4; j++) {
        let front = j == 1 || j == 2;
        let at = vec2f(select(0.024, 0.04, front), select(0.029, 0.011, front) * select(-1.0, 1.0, j >= 2));
        let toe = (k - at) / vec2f(0.011, 0.009);
        let claw = k - at - vec2f(0.017, 0.0);
        m = max(m, max(step(dot(toe, toe), 1.0), step(dot(claw, claw), 0.000016)));
      }
    }
    let fade = min(1.0 - smoothstep(0.5 * life, life, age), clamp((24.0 - n) / 5.0, 0.0, 1.0));
    dark = max(dark, m * take * fade);
  }
  return dark * mix(1.0, 1.1, wet);
}
// Ground with a print pressed in (amount from printsAt): its own colour, darker and a little greyer.
fn printed(c: vec3f, a: f32) -> vec3f {
  return mix(c, vec3f(dot(c, vec3f(0.3, 0.55, 0.15))), 0.5 * a) * (1.0 - 0.85 * min(a, 1.0));
}
// Whether a place is under the catwalk's deck, out of the rain (water.ts shelterAt knows the trees and the machine
// too; the shader needs only this, for the stone).
fn underDeck(p: vec3f) -> f32 {
  return step(${f(CATWALK.x0)}, p.x) * step(p.x, ${f(CATWALK.x1)}) * step(${f(CATWALK.z0)}, p.z) * step(p.z, ${f(CATWALK.z1)}) * step(p.y, ${f(CATWALK.y)});
}
// Which way water runs over the pad at a place: toward the nearest hollow's middle (xy), and how near it is (z, 0..1).
fn runTo(p: vec2f) -> vec3f {
  var pa = POOL_A;
  var best = vec3f(0.0, 0.0, 0.0);
  var bd = 1e9;
  for (var i = 0; i < NPOOL; i++) {
    let d = pa[i].xy - p;
    let l = length(d);
    if (l < bd) { bd = l; best = vec3f(d / max(l, 0.01), clamp(1.0 - l / 3.5, 0.0, 1.0)); }
  }
  return best;
}
// What a card's light number stands for: the story's sixteen fires and lamps, then the weather's own.
// 16 rain falling, 17 things dripping, 18 rain on the hot firebox.
fn litCard(slot: u32) -> f32 {
  if (slot < 16u) { return litOf(slot); }
  if (slot == 16u) { return g.wx.x; }
  if (slot == 17u || slot == 20u) { return clamp(g.wx.y * 1.6 - 0.15, 0.0, 1.0); }
  if (slot == 19u) { return g.hoverR.w; }
  return clamp(g.wx.x * 2.5, 0.0, 1.0) * (0.25 + 0.75 * litOf(0u));
}
// A leaf's water. It fills while things are wet (the open top of the canopy first, the sheltered leaves late), sags
// under it, then dumps: springs back up with a damped bounce and lets a drop go. Each leaf on its own slow clock,
// the period fixed (7 to 16 s): wetness changes how far it sags, never how fast. key: the leaf's own number;
// expo: how open to the sky it is, 0..1. Returns x: how loaded, 0..1; y: how far it hangs, radians; z: seconds
// since it last dumped; w: whether it carries water at all, 0..1.
fn leafLoad(key: f32, expo: f32) -> vec4f {
  if (g.wx.y < 0.002) { return vec4f(0.0); }
  // (Plain arithmetic on the leaf's own number, not a sine hash: water.ts leafDump is its twin and says when.)
  let period = 7.0 + 9.0 * fract(key * 3.183);
  let v = fract(g.sunDir.w / period + fract(key * 1.618));
  let s = v * period;
  let late = (1.0 - expo) * 0.55;
  let a = smoothstep(late, late + 0.25, g.wx.y);
  // One leaf in five is a heavy one (plants.ts lets the drops go from these): it hangs low as it fills, lets go
  // and swings well up past where it started before it settles. The rest do the same, slightly.
  let heavy = mix(0.35, 1.0, step(fract(key * 0.618), 0.2));
  // (It lets go from where it hung: the swing starts at the sag it had, so the leaf never jumps.)
  return vec4f(a * v * v, a * heavy * 0.85 * (v * v * v + exp(-s * 2.6) * cos(s * 9.0)), s, a);
}
// A raindrop striking a leaf or a blade: a quick dip and recover. The clock of possible strikes is the leaf's own and
// fixed (one every 0.9 to 2.6 s); how many of them are strikes follows the rain. 0 between strikes. The dip starts
// from rest, is deepest a fifth of a second in and is over in 0.4 s (one that began at full speed, or turned in a
// few frames, made every blade twitch in rain).
fn strike(key: f32, expo: f32) -> f32 {
  if (g.wx.x < 0.002) { return 0.0; }
  let every = 0.9 + 1.7 * hash11(key * 3.7);
  let c = g.sunDir.w / every + hash11(key * 5.1);
  let since = fract(c) * every;
  let hit = step(hash11(floor(c) * 1.37 + key * 9.1), g.wx.x * expo * 0.85);
  let k = sin(3.14159 * min(since / 0.4, 1.0));
  return hit * k * k;
}
// Every rate here is fixed and slow, and neighbours share most of their phase (phase, 0..TAU, counts for a fifth):
// the blades move as a field the eye can follow, and a gust changes how far they lean, never how fast they beat.
fn windAt(p: vec3f, phase: f32) -> vec2f {
  let t = g.sunDir.w;
  let dir = g.wind.xy;
  let along = dot(p.xz, dir);
  let across = dot(p.xz, vec2f(-dir.y, dir.x));
  let gust = gustAt(p);
  let ph = phase * 0.2;
  let sway = sin(t * 1.5 + ph + along * 0.9) * 0.5 + sin(t * 2.3 + ph * 1.7 + across * 0.6) * 0.25;
  var off = (dir * (0.2 + gust * 1.5 + sway * 0.5) + vec2f(-dir.y, dir.x) * sin(t * 1.8 + ph * 2.3 + along * 0.5) * 0.3) * clamp(g.wind.z, 0.0, 1.6);
  let away = p.xz - g.ptr.xz;
  let d2 = dot(away, away);
  off += normalize(away + vec2f(0.0001, 0.0)) * min(g.ptr.w, 0.8) * exp(-d2 * 0.9);
  return off;
}
`;

/** The vertex stage of the built mesh, shared by the scene and the shadow pass. */
const SOLID_VS_IO = /* wgsl */ `
struct SIn {
  @location(0) pos: vec3f,
  @location(1) nrm: vec4f,
  @location(2) col: vec4f,
  @location(3) aux: vec4u,
  @location(4) uv: vec2f,
};
`;

const PLANT_VS_IO = /* wgsl */ `
struct PIn {
  @location(0) v: vec4f,    // local position, w: 0 at the root to 1 at the tip
  @location(1) i0: vec4f,   // position, scale
  @location(2) i1: vec4f,   // yaw, pitch, phase, kind
  @location(3) i2: vec4f,   // colour (sRGB), wind amount
};
// sheen: how far the wind has turned it over to show its pale side, 0..1 (the travelling silver of a gust in the
// grass and the crowns). col: its colour (sRGB). seen: how much of it is drawn, 0..1 (a falling leaf before it lets
// go and as it crumbles). rest: a fallen leaf's middle (xyz) and how settled it is (w, 0 in the air to 1 lying):
// hero-wind-check asks that one lying is on the ground, not over it. side: a rooted plant's vertex's way across its
// middle line as drawn (across the blade, or round a flower's middle: what trample keeps level as it bends the rest).
struct Plant { pos: vec3f, nrm: vec3f, tip: f32, load: f32, sheen: f32, col: vec3f, seen: f32, rest: vec4f, side: vec3f };
// A hung wire (material 14) swings most at its middle: uv.x is the way along it, aux.z its length in decimetres.
// The gust takes it as it takes the crowns, each stretch as the front reaches it; in the lull it hangs nearly still.
fn hung(v: SIn) -> vec3f {
  if ((v.aux.y & 31u) != 14u) { return vec3f(0.0); }
  let k = sin(3.14159 * clamp(v.uv.x / (f32(v.aux.z) * 0.1), 0.0, 1.0));
  return vec3f(g.wind.x, -0.25, g.wind.y) * k * (0.01 + 0.05 * gustCrown(v.pos)) * min(g.wind.z, 1.8);
}
// q turned as the turn that takes the unit way a to the unit way b turns it (the shortest such turn).
fn turnBy(q: vec3f, a: vec3f, b: vec3f) -> vec3f {
  let c = dot(a, b);
  if (c < -0.999) { return q - 2.0 * dot(q, a) * a; }
  let v = cross(a, b);
  return q * c + cross(v, q) + v * dot(v, q) / (1.0 + c);
}
// Kinds: 0 rooted (blade, frond, flower): bends from the root. 1 hung (a leaf on a twig, or on a creeping stem of
// ivy): turns about where its stalk meets the stem, which never moves. 2 falling: a leaf that drops from where it
// hangs by i1.y metres, tumbling, then starts again. 3 a leaf on a hanging strand of ivy: on the strand's point
// i2.w (its whole part the point, its fraction the way on to the next), turned as the strand there is turned from
// hanging straight down. 4 a stretch of a hanging strand's stem, from its point i2.w to the next, i0.w wide.
// nod: 1 for the picture, 0 for the shadow it casts (a leaf's own small nodding is left out of its shadow, so the
// dapple on the ground moves with the bough and the sun only).
fn plant(v: vec4f, i0: vec4f, i1: vec4f, i2: vec4f, nod: f32) -> Plant {
  let t = g.sunDir.w;
  let kind = i1.w;
  let cy = cos(i1.x); let sy = sin(i1.x);
  var o: Plant;
  o.tip = v.w;
  o.load = 0.0;
  o.col = i2.rgb;
  o.seen = 1.0;
  // (The kind's fraction is how open to the sky the thing is, in steps of 0.4: plants.ts lays it there.)
  let expo = clamp(fract(i1.w) * 2.5, 0.0, 1.0);
  if (kind > 3.5) {
    // A stretch of a strand's stem: a ribbon between two of its points, turned to face the eye (the sun, in the
    // shadow: a ribbon edge-on to it would cast none).
    let k = u32(i2.w);
    let a = ivyNodes[k].xyz;
    let b = ivyNodes[k + 1u].xyz;
    let d = b - a;
    let look = select(g.camFwd.xyz, g.sunDir.xyz, nod < 0.5);
    let across = normalize(cross(d, look) + vec3f(0.0, 0.0, 1e-5));
    o.pos = mix(a, b, v.y) + across * v.x * i0.w * 0.5;
    o.nrm = normalize(cross(across, d));
    o.tip = 0.5;
    o.sheen = 0.0;
    return o;
  }
  if (kind < 0.5) {
    // A flower head (its number is past 50: plants.ts adds sixteen turns to its stem's): five petals round a centre
    // of another colour (gold, or brown in a yellow flower). It shuts in rain and as night comes, its petals folding
    // up into a bud, and opens again as the rain goes or the day comes.
    let bloom = step(50.0, i1.z);
    let key = i1.z - bloom * 100.530965;
    let shut = bloom * clamp(max(g.wx.x * 1.8, smoothstep(0.45, 0.85, g.mood.w)), 0.0, 1.0);
    let r = length(v.xz);
    let lp = vec3f(v.x * (1.0 - 0.6 * shut), 1.0 + (v.y - 1.0) * (1.0 - 0.4 * shut) + shut * 0.8 * r, v.z * (1.0 - 0.6 * shut)) * i0.w;
    let warm = step(0.8, i2.r) * step(i2.b, 0.4);
    o.col = mix(i2.rgb, mix(vec3f(0.95, 0.76, 0.23), vec3f(0.45, 0.27, 0.11), warm), bloom * (1.0 - smoothstep(0.0, 0.04, r)));
    // (In the lee of what stands upwind the grass hardly moves.)
    let lee = 1.0 - 0.75 * shelterAt(i0.xyz);
    let w = windAt(i0.xyz, key) * i2.w * (1.0 - 0.7 * quietAt(i0.xyz)) * lee;
    // Struck by a drop, a blade dips further the way it leans.
    let lean = i1.y * (1.0 + 0.45 * strike(key, expo));
    let k = v.w * v.w * i0.w * 0.55;
    var p = vec3f(lp.x * cy + lp.z * sy, lp.y, -lp.x * sy + lp.z * cy);
    // What is across it as drawn, which trample keeps level as it bends the rest: a blade's width, a head's petals
    // round its middle as drawn in when it shuts (taken as the open spread, the difference was bent as a lean, and a
    // shut bud's petals on the far side stood up off a flower pressed flat, into the foot on it). A frond's z is its
    // middle line's arch, bent with the rest.
    let across = vec2f(lp.x, bloom * lp.z);
    o.side = vec3f(across.x * cy + across.y * sy, 0.0, -across.x * sy + across.y * cy);
    // Rain beats it down: it leans further the way it leans already, and stands lower.
    let beat = g.wx.x * (0.25 + 0.75 * expo);
    let push = vec2f(sy, cy) * lean * (1.0 + 1.4 * beat) + w;
    p = vec3f(p.x + push.x * k, p.y * (1.0 - 0.35 * min(dot(push, push), 1.0) * v.w) * (1.0 - 0.14 * beat * v.w), p.z + push.y * k);
    o.pos = i0.xyz + p;
    o.nrm = normalize(vec3f(sy * 0.35 + push.x * 0.5, 1.0, cy * 0.35 + push.y * 0.5));
    o.sheen = gustAt(i0.xyz) * v.w * clamp(g.wind.z, 0.0, 1.5) * i2.w * (1.0 - 0.7 * quietAt(i0.xyz)) * lee;
    return o;
  }
  var base = i0.xyz;
  var pitch = i1.y;
  var yawc = cy; var yaws = sy;
  var size = i0.w;
  var wid = 1.0;
  var len = 1.0;
  var curl = 0.0;
  // (The turn the wind, or the strand it is on, gives the whole leaf about its stalk's foot: from turnA to turnB.)
  var turnA = vec3f(0.0, 1.0, 0.0);
  var turnB = turnA;
  if (kind > 2.5) {
    // A leaf on a hanging strand: where the strand is, turned as it is turned, nodding a little on its own stalk.
    let k = u32(i2.w);
    let a = ivyNodes[k].xyz;
    let b = ivyNodes[k + 1u].xyz;
    base = mix(a, b, fract(i2.w));
    turnA = vec3f(0.0, -1.0, 0.0);
    turnB = normalize(b - a + vec3f(0.0, -1e-5, 0.0));
    let amt = clamp(g.wind.z, 0.0, 1.6) * (1.0 - 0.6 * shelterAt(base));
    let ld = leafLoad(i1.z, expo);
    o.load = ld.x;
    pitch += (0.06 * sin(t * 1.9 + i1.z * 0.7) + 0.1 * gustCrown(base)) * amt * nod + ld.y;
    o.sheen = 0.5 * min(gustCrown(base) * amt, 1.0) * nod;
  } else if (kind > 1.5) {
    // A leaf of the great tree's. It lets go from its twig, comes down tumbling (carried as far as the gust was hard
    // when it let go, round what stands), and comes to lie: sunk between the blades of the grass, tilted against
    // them and darker under their tips, or flat on a slab or a crate. There it browns and curls for the rest of its
    // life (a minute or two), a strong front now and then lifting it and tumbling it a step downwind, and at the end
    // it crumbles into the ground; then the next lets go from the same twig. Its spin and flutter die away as it
    // lands: the spin is the sum of what it has turned so far, so it slows to a stop and never unwinds.
    let key = i1.z;
    let life = 70.0 + 50.0 * hash11(key * 1.9);
    // (ts: seconds since it let go; tLet: the second it let go, worked out from which life it is in so it is the same
    // number every frame: t - ts wobbles in the last digits, and the count of fronts since it lay down with it.)
    let lives = t / life + hash11(key * 3.7);
    let ts = fract(lives) * life;
    let tLet = (floor(lives) - hash11(key * 3.7)) * life;
    let fallS = 6.0 + 1.6 * i1.y;
    let fall = smoothstep(0.0, fallS, ts);
    let a0 = fallS - 2.5;
    let land = smoothstep(a0, fallS, ts);
    let lay = max(ts - fallS, 0.0);
    let a = t * 1.3 + key * 6.0;
    // Its kind (the tree it came from): broad, narrow and long, or round.
    let sp = fract(key * 0.37);
    wid = select(select(1.3, 0.6, sp < 0.66), 1.0, sp < 0.33);
    len = select(select(0.85, 1.25, sp < 0.66), 1.0, sp < 0.33);
    // (Carried downwind as the wind blew when it let go, as far as the gust then was hard: a gust strips a run of them
    // and throws them far. Nothing it asks changes after, so a lying leaf lies still, whatever the wind does since.)
    let dLet = windDirAt(tLet);
    let reach = fall * (0.4 + 0.6 * hash11(key * 4.1)) * (1.0 + 3.0 * gustWideDir(i0.xyz, tLet - 0.7, dLet, 0.22));
    let side = (hash11(key * 8.3) - 0.5) * 0.8 * fall;
    var p = vec3f(i0.x + dLet.x * reach - dLet.y * side, 0.0, i0.z + dLet.y * reach + dLet.x * side) + vec3f(sin(a) * 0.35, 0.0, cos(a * 0.8) * 0.3) * fall * (1.0 - land);
    // A strong front lifts some of the lying leaves and tumbles them a step downwind (each front that has passed since
    // it came to rest, the last one now). Whether a front lifts this leaf is yes or no, from how strong that front is
    // across the wind where the leaf lay and the leaf's own number, never from the wind now: a somersault then always
    // ends a whole turn round, and a hop made long ago is never undone.
    let dir = g.wind.xy;
    let along = dot(p.xz, dir);
    let across = dot(p.xz, vec2f(-dir.y, dir.x));
    let sNow = frontS(along, across, t);
    let latest = floor(sNow);
    // (Which front it lay down under is asked of the wind as it blew then, so the count only changes as fronts pass.)
    let tLay = tLet + fallS;
    let dLay = windDirAt(tLay);
    let sLay = select(frontS(dot(p.xz, dLay), dot(p.xz, vec2f(-dLay.y, dLay.x)), tLay), sNow, lay <= 0.0);
    let passed = i32(clamp(floor(sLay) - latest, 0.0, 16.0));
    let prog = smoothstep(0.0, 1.4, frontAt(p).x);
    var hop = 0.0;
    var arc = 0.0;
    var flip = 0.0;
    var turn = 0.0;
    for (var k = 0; k < passed; k++) {
      let m = latest + f32(k);
      let lift = step(0.55, vnoise(vec2f(dot(p.xz, vec2f(-dLay.y, dLay.x)) * 0.35, m))) * step(hash11(m * 1.37 + key * 7.1), 0.45);
      let l = lift * (0.25 + 0.45 * hash11(m * 2.1 + key));
      let sg = sign(hash11(m * 3.3 + key) - 0.5);
      let f = select(1.0, prog, k == 0);
      hop += l * f;
      turn += lift * sg * 3.14159 * f;
      if (k == 0) {
        arc = 0.35 * l * sin(3.14159 * prog);
        flip = lift * sg * 6.28318 * prog;
      }
    }
    p += vec3f(dir.x, 0.0, dir.y) * hop;
    // (It comes down onto the ground where it is now, in the grass just on the ground among the blades' roots, on a
    // slab just on it, and is kept out of what stands by leafOut, smoothly.)
    let end = smoothstep(life - 9.0, life, ts);
    let out = leafOut(vec3f(p.x, mix(i0.y, groundAt(p.xz).x, fall) + arc, p.z));
    let gr = groundAt(out.xz);
    base = vec3f(out.x, mix(i0.y, gr.x + 0.004 + 0.008 * gr.y - 0.05 * end, fall) + arc, out.z);
    let aging = smoothstep(fallS, life * 0.85, ts);
    curl = 0.25 * land + 0.75 * aging;
    o.col = mix(i2.rgb, vec3f(0.44, 0.29, 0.14) * (0.8 + 0.4 * hash11(key * 5.3)), 0.75 * aging) * (1.0 - 0.35 * gr.y * land);
    o.rest = vec4f(base, land * (1.0 - step(0.001, arc)));
    // Lying, it is tilted against the blades in the grass, near flat on a slab.
    let tilt = 1.5708 + (hash11(key * 2.9) - 0.5) * mix(0.15, 0.8, gr.y);
    pitch = mix(1.2 + sin(a * 1.7) * 0.9, tilt, land) + flip;
    let x = clamp((ts - a0) / 2.5, 0.0, 1.0);
    let roll = 1.17 * (min(ts, a0) + 2.5 * (x - x * x * x + 0.5 * x * x * x * x)) + turn;
    o.seen = smoothstep(0.0, 0.6, ts) * (1.0 - end) * out.w;
    size *= o.seen;
    let ya = i1.x + roll;
    yawc = cos(ya); yaws = sin(ya);
  } else {
    // A leaf on a twig. The bough it hangs from sways slowly, its leaves together; a gust, a beat after it crossed
    // the grass, bends the bough over and holds it there while it lasts; the leaf itself only nods. Every rate is
    // fixed and only the reach changes: a rate that follows the gust makes each leaf's phase race as the gust rises
    // and falls, faster the longer the clock has run (the leaves shook like mad). At most about 0.4 rad a second.
    let dir = g.wind.xy;
    let along = dot(i0.xz, dir);
    let gl = gustCrown(i0.xyz);
    let bough = sin(t * 0.8 + along * 0.45 + i0.y * 0.3) * 0.6 + sin(t * 0.47 - along * 0.2 + i0.y * 0.5 + 1.7) * 0.4;
    let own = sin(t * 1.7 + i1.z * 0.5 + along * 1.1) * nod;
    let away = i0.xyz - g.ptr.xyz;
    let poke = min(g.ptr.w, 0.8) * exp(-dot(away, away) * 0.9);
    let amt = i2.w * clamp(g.wind.z, 0.0, 1.6);
    // Rain: a struck leaf dips and comes back; a wet one sags under its water, dumps it and springs up.
    let ld = leafLoad(i1.z, expo);
    o.load = ld.x;
    pitch += (0.07 * bough + 0.05 * own + 0.3 * gl) * amt + 0.3 * poke * i2.w + ld.y + 0.3 * strike(i1.z, expo) * nod;
    // The bough's sway and the gust lean the whole leaf downwind about its stalk's foot, which stays on the twig or
    // the stem: the leaf goes with the air, never off what holds it.
    let tipW = vec3f(sin(pitch) * sy, cos(pitch), sin(pitch) * cy);
    let push = vec3f(dir.x, -0.25, dir.y) * (0.035 * bough + 0.11 * gl) * amt * 4.0 + normalize(away + vec3f(0.0001, 0.0, 0.0)) * poke * 0.25 * i2.w;
    turnA = tipW;
    turnB = normalize(tipW + push);
    // (A gust turns the leaves over: the crown goes pale where the front is in it.)
    o.sheen = 0.6 * min(gl * amt, 1.0) * nod * (1.0 - 0.7 * quietAt(i0.xyz));
  }
  let cp = cos(pitch); let sp = sin(pitch);
  // (A fallen leaf of its own shape, curling as it dries: its sides rise off its middle.)
  let lp = vec3f(v.x * wid, v.y * len, v.z + curl * abs(v.x) * 0.8) * size;
  // The leaf lies in its local xy plane, stem at the origin: pitch about x, then yaw about y.
  let q = vec3f(lp.x, lp.y * cp - lp.z * sp, lp.y * sp + lp.z * cp);
  o.pos = base + turnBy(vec3f(q.x * yawc + q.z * yaws, q.y, -q.x * yaws + q.z * yawc), turnA, turnB);
  let n = vec3f(0.0, -sp, cp);
  o.nrm = turnBy(vec3f(n.z * yaws, n.y, n.z * yawc), turnA, turnB);
  return o;
}
${TRAMPLE_VS}`;

export const SHADOW = /* wgsl */ `
${COMMON}
${SOLID_VS_IO}
${PLANT_VS_IO}
@vertex fn solid(v: SIn) -> @builtin(position) vec4f {
  return g.sunProj * (g.bones[v.aux.x] * vec4f(v.pos + hung(v), 1.0));
}
@vertex fn plantV(@location(0) v: vec4f, @location(1) i0: vec4f, @location(2) i1: vec4f, @location(3) i2: vec4f, @builtin(instance_index) ix: u32) -> @builtin(position) vec4f {
  let p = trample(plant(v, i0, i1, i2, 0.0), i0, i1, ix);
  return g.sunProj * vec4f(p.pos, 1.0);
}
`;

/** The pass that bends the rooted plants out of the bodies and steps what they remember (trample.ts). */
export const TRAMPLE = /* wgsl */ `
${COMMON}
${SOLID_VS_IO}
${PLANT_VS_IO}
${TRAMPLE_CS}`;

/**
 * Rain's first drops on what faces the sky (solidF's wet): 1 on a drop, 0 between. Round drops scattered over the
 * thing's own ground plan (`lp`: its place before its bone moves it, so the drops stay on a walker): a cell of
 * `DROP_CELL` holds at most one, anywhere in it but wholly inside, so no drop is cut straight; more of them, and
 * bigger, the wetter (`wet`, 0..1); never under an art pixel across (`mpp`, metres an art pixel) and fewer the smaller
 * they come out, so a far look is not glitter. (Each 5 cm cell of the world's axes and heights wholly in or out made
 * one camouflage of dark blocks over all that faces the sky, the robot most, for the first 17 s of every shower.)
 * scripts/hero-drops-check.ts holds it to that.
 */
export const DROPS = /* wgsl */ `
const DROP_CELL = 0.06;
fn rainSpots(lp: vec3f, wet: f32, mpp: f32) -> f32 {
  let cell = floor(lp.xz / DROP_CELL);
  let k = hash21(cell + 2.7);
  let ctr = (cell + 0.3 + 0.4 * vec2f(hash21(cell + 5.1), hash21(cell + 9.3))) * DROP_CELL;
  let r = min(max(mpp * 0.8, (0.008 + 0.01 * k) * (0.7 + 0.3 * smoothstep(0.1, 0.5, wet))), 0.3 * DROP_CELL);
  let many = wet * 2.2 * clamp(0.006 / mpp, 0.35, 1.0);
  return step(hash21(cell + 17.3), many) * step(length(lp.xz - ctr), r);
}
`;

export const SCENE = /* wgsl */ `
${COMMON}
${DROPS}
@group(1) @binding(0) var shadowMap: texture_depth_2d;
@group(1) @binding(1) var shadowSamp: sampler_comparison;
@group(1) @binding(2) var atlas: texture_2d<f32>;
@group(1) @binding(3) var atlasSamp: sampler;
${SOLID_VS_IO}
${PLANT_VS_IO}

struct SOut {
  @builtin(position) clip: vec4f,
  @location(0) wpos: vec3f,
  @location(1) nrm: vec3f,
  @location(2) col: vec4f,
  @location(3) uv: vec2f,
  @location(4) @interpolate(flat) aux: vec4u,
  @location(5) lpos: vec3f,
};
struct FOut { @location(0) col: vec4f, @location(1) mark: vec4f };

@vertex fn solidV(v: SIn) -> SOut {
  var o: SOut;
  let m = g.bones[v.aux.x];
  let w = m * vec4f(v.pos + hung(v), 1.0);
  o.wpos = w.xyz;
  o.lpos = v.pos;
  o.nrm = (m * vec4f(v.nrm.xyz, 0.0)).xyz;
  o.col = v.col;
  o.uv = v.uv;
  // (aux.y's top three bits are the thing's WHO, mesh.ts: the fragment gets the material alone, and the WHO rides
  // above the outline id in aux.w, 256 a step, to the mark target.)
  o.aux = vec4u(v.aux.x, v.aux.y & 31u, v.aux.z, v.aux.w + 256u * (v.aux.y >> 5u));
  o.clip = clipOf(w.xyz);
  return o;
}
// The selection pass (engine.ts, sel): the thing under the pointer alone and whole, nothing in front of it, so its
// outline goes round all of it, the parts behind grass or a neighbour too. Every other vertex is put off the picture.
@vertex fn selV(v: SIn) -> @builtin(position) vec4f {
  if (f32(v.aux.y >> 5u) != g.hover.x) { return vec4f(2.0, 2.0, 2.0, 1.0); }
  return clipOf((g.bones[v.aux.x] * vec4f(v.pos + hung(v), 1.0)).xyz);
}
@fragment fn selF() -> @location(0) vec4f { return vec4f(1.0); }

fn shadowAt(wpos: vec3f, n: vec3f) -> f32 {
  let tex = g.misc.z;
  let ndl = clamp(dot(n, g.sunDir.xyz), 0.0, 1.0);
  let p = wpos + n * tex * (1.2 + 2.0 * (1.0 - ndl));
  let c = g.sunProj * vec4f(p, 1.0);
  let uv = c.xy * vec2f(0.5, -0.5) + 0.5;
  let d = c.z - 0.0006;
  let s = 1.0 / f32(textureDimensions(shadowMap).x);
  var sum = 0.0;
  sum += textureSampleCompareLevel(shadowMap, shadowSamp, uv + vec2f(-1.0, -1.0) * s, d);
  sum += textureSampleCompareLevel(shadowMap, shadowSamp, uv + vec2f(1.0, -1.0) * s, d);
  sum += textureSampleCompareLevel(shadowMap, shadowSamp, uv + vec2f(-1.0, 1.0) * s, d);
  sum += textureSampleCompareLevel(shadowMap, shadowSamp, uv + vec2f(1.0, 1.0) * s, d);
  return sum * 0.25;
}

// The light on a surface: a sun in two soft steps (an illustration's light, not a photograph's), shade that leans
// to indigo, a warm bounce from below, and the fires.
// The firebox's light has shape: the big things that stand in it (BLOCKS, as boxes) and the two who walk about
// throw shadows in it. 1 where the light at L reaches p, 0 where one of them stands between. (A place inside a box,
// or on the face of it that looks at the light, is not shadowed by that box.)
const NBLOCK = ${BLOCKS.length};
const BLOCK_A = array<vec4f, NBLOCK>(${BLOCKS.map((s) => `vec4f(${f(s.x)}, ${f(s.z)}, ${f(s.hx)}, ${f(s.hz)})`).join(', ')});
const BLOCK_B = array<vec4f, NBLOCK>(${BLOCKS.map((s) => `vec4f(${f(Math.cos(s.yaw))}, ${f(Math.sin(s.yaw))}, -0.2, ${f(FLOOR + s.h)})`).join(', ')});
fn fireShade(p: vec3f, L: vec3f) -> f32 {
  let len = max(length(L - p), 0.01);
  let d = (L - p) / len;
  var ba = BLOCK_A;
  var bb = BLOCK_B;
  for (var i = 0; i < NBLOCK + 2; i++) {
    var a = vec4f(0.0);
    var b = vec4f(1.0, 0.0, -0.2, -100.0);
    if (i < NBLOCK) { a = ba[i]; b = bb[i]; } else { let w = g.walk[i - NBLOCK]; a = vec4f(w.x, w.y, w.z, w.z); b.w = w.w; }
    let o = vec3f((p.x - a.x) * b.x - (p.z - a.y) * b.y, p.y, (p.x - a.x) * b.y + (p.z - a.y) * b.x);
    var dd = vec3f(d.x * b.x - d.z * b.y, d.y, d.x * b.y + d.z * b.x);
    dd = select(dd, vec3f(1e-4), abs(dd) < vec3f(1e-4));
    let lo = (vec3f(-a.z, b.z, -a.w) - o) / dd;
    let hi = (vec3f(a.z, b.w, a.w) - o) / dd;
    let t0 = max(max(min(lo.x, hi.x), min(lo.y, hi.y)), min(lo.z, hi.z));
    let t1 = min(min(max(lo.x, hi.x), max(lo.y, hi.y)), max(lo.z, hi.z));
    if (t1 > max(t0, 0.0) + 0.05 && t0 < len && t0 > -0.07) { return 0.0; }
  }
  return 1.0;
}
fn lightOn(alb: vec3f, n: vec3f, wpos: vec3f, bake: f32, wrap: f32) -> vec3f {
  let ndl = dot(n, g.sunDir.xyz);
  let sh = shadowAt(wpos, n);
  let ramp = 0.62 * smoothstep(-0.02 - wrap, 0.16 + wrap, ndl) + 0.38 * smoothstep(0.4, 0.78, ndl);
  let sun = g.sunCol.rgb * ramp * sh * cloudAt(wpos);
  let up = n.y * 0.5 + 0.5;
  // (On the quiet side the wood's own shade lies over everything; a little cool light is always left in it, so its
  // big shapes can be told apart at night and in a storm too.)
  let quiet = quietAt(wpos);
  let amb = mix(g.gndCol.rgb, g.skyCol.rgb, up) * bake * (1.0 - 0.5 * quiet) + vec3f(0.009, 0.016, 0.022) * (0.35 + 0.65 * up) * bake * quiet;
  var fire = vec3f(0.0);
  for (var i = 0u; i < 12u; i++) {
    let L = g.lights[i];
    let d = L.pos.xyz - wpos;
    let r2 = dot(d, d) / (L.pos.w * L.pos.w);
    let at = clamp(1.0 - r2, 0.0, 1.0);
    let nl = clamp(dot(n, normalize(d)) * 0.7 + 0.3, 0.0, 1.0);
    // Close to a flame its light dances; farther off it holds steady, so the lit ground does not crawl.
    let dance = 1.0 + 0.22 * at * at * sin(g.sunDir.w * 11.0 + f32(i) * 2.3) * sin(g.sunDir.w * 6.7 + f32(i));
    var reach = at * at * (0.3 + 0.7 * at) * nl * dance;
    // (A little of it comes round a thing by way of the ground and the air: a shadow in firelight is not black.)
    if (i == 0u && reach * L.col.r > 0.02) {
      reach *= mix(0.14, 1.0, fireShade(wpos, L.pos.xyz)) * gutter();
      // (The fire is behind the door's glass and its light comes out through it: the face round the glass, the
      // door's ring and bolts, the box's front, the gauges over it, stand beside its way out and get little of it.)
      let v = wpos - vec3f(${f(PLACES.doorGlass[0])}, ${f(PLACES.doorGlass[1])}, ${f(PLACES.doorGlass[3])});
      reach *= mix(0.15, 1.0, smoothstep(0.05, 0.35, v.z / max(length(v), 1e-3)));
    }
    fire += L.col.rgb * reach;
  }
  // However hard a fire burns it lights the near ground most: the sum is pressed, so far ground is not washed flat.
  fire = fire / (1.0 + 0.45 * max(fire.r, max(fire.g, fire.b)));
  return alb * (sun * (1.0 - 0.8 * quiet) + amb + fire * (0.4 + 0.6 * bake) * (1.0 - 0.5 * quiet));
}

// The birds' parts (every bone of each, world.ts BONE): their pixels keep to the birds' own colours (BIRD_MARK).
fn isBird(b: u32) -> bool { return ${Object.entries(BONE).filter(([name]) => name.startsWith('bird')).map(([, v]) => `b == ${v}u`).join(' || ')}; }
// A bird's spare mark: compose quantises its pixels to BIRD_PALETTE alone.
const BIRD_MARK = ${f(BIRD_MARK)};

fn encode(c: vec3f) -> vec3f {
  // A soft shoulder, then sRGB.
  let x = c * (1.0 + c * 0.12) / (1.0 + c * 0.42);
  return pow(clamp(x, vec3f(0.0), vec3f(1.0)), vec3f(1.0 / 2.2));
}
fn markOf(n: vec3f, id: u32, spare: f32) -> vec4f {
  // (w: the outline id plus 256 times the WHO, whole numbers: the target is rgba16float, exact to 2048. compose
  // takes them apart: idOf, whoOf.)
  return vec4f(dot(n, g.camRight.xyz) * 0.5 + 0.5, dot(n, g.camUp.xyz) * 0.5 + 0.5, spare, f32(id));
}

// Standing water: dark, a strip of sky across it, rings where drops fall (a few always, many in rain), and every
// light near it thrown back in broken streaks. The scene's own mirror image is laid over it later (compose).
struct Water { alb: vec3f, emit: vec3f };
fn waterLook(wpos: vec3f, n: vec3f) -> Water {
  let t = g.sunDir.w;
  let rip = vnoise(wpos.xz * vec2f(9.0, 3.0) + vec2f(t * 0.3, 0.0));
  let sky = smoothstep(0.55, 0.62, vnoise(wpos.xz * 2.2 + 4.0) + rip * 0.12);
  let ring = 0.0;
  var o: Water;
  o.alb = mix(toLinear(vec3f(0.1, 0.2, 0.24)), toLinear(vec3f(0.42, 0.66, 0.7)), max(sky * (1.0 - 0.6 * g.wx2.w), ring));
  let streak = smoothstep(0.42, 0.7, rip + vnoise(wpos.xz * vec2f(22.0, 5.0) + vec2f(0.0, t * 0.5)) * 0.5);
  var back = g.sunCol.rgb * 0.35 * shadowAt(wpos, n) * step(0.8, rip + ring);
  for (var k = 0u; k < 12u; k++) {
    let L = g.lights[k];
    let dl = L.pos.xyz - wpos;
    let at = clamp(1.0 - dot(dl, dl) / (L.pos.w * L.pos.w * 2.2), 0.0, 1.0);
    back += L.col.rgb * at * at * mix(0.5, 0.1, g.wx2.w) * streak;
  }
  // (Where the water mirrors the scene the lights are in the mirror image: only a little of the streaks is kept.)
  o.emit = back;
  return o;
}

// The fire behind the firebox door's glass is a fire in a box, seen through the glass: three split logs stacked on a
// grate in a bed of coals, one fire standing up off them, and the box's firebrick round it all, bathed in its light.
// Places are metres from the glass's middle (x right, y up) and s, how far behind the glass; the look through a
// point d0 of the glass runs (d0 + run * s, s). All of it is in the palette's flat steps. level is the fire's
// brightness now (lit 0: story.ts, motion.ts flicker): the fire stands as high as that and the box is lit by it, so
// its light on the stone, its image in the water and its sound all move with it. rgb: the colour (already
// encoded), a: 1; heat: how far above white.
struct Flame { col: vec4f, heat: f32 };
// How deep the bore through the firebox door's iron is, that the fire is seen through behind the glass (metres).
const DOOR_BORE = 0.1;
// The box: its bed (the top of the coals), its back wall and its left wall (the look runs left and down, so the
// right wall and the roof are never seen), and the heart of the fire, where its light comes from (x, y, s).
const BOX_BED = -0.72;
const BOX_BACK = 0.95;
const BOX_LEFT = -1.15;
const BOX_CORE = vec3f(-0.5, -0.45, 0.5);
// The fire's four steps: red at its edge, orange, yellow, and a white heart.
const FIRE_RED = vec3f(0.8392, 0.251, 0.1098);
const FIRE_ORANGE = vec3f(0.9333, 0.4784, 0.1686);
const FIRE_YELLOW = vec3f(0.9647, 0.7725, 0.3529);
const FIRE_WHITE = vec3f(1.0, 0.9647, 0.8471);
// Width left inside a lick. The round heel sits down in the fuel and narrows to a point.
fn flameLick(x: f32, y: f32, width: f32, height: f32) -> f32 {
  let u = (y + 0.17) / (height + 0.17);
  return width * (1.0 - u) * smoothstep(0.0, 0.2, u) - abs(x);
}
fn fireShape(p: vec2f, phase: f32) -> f32 {
  let y = p.y;
  if (y < -0.17 || y > 1.26) { return -1.0; }
  let t = g.sunDir.w * 2.7 + phase;
  let x = p.x - y * (0.10 + 0.29 * sin(6.6 * y - t));
  let crown = 0.90 + 0.09 * sin(t * 0.72);
  let middle = flameLick(x, y, 0.84, crown);
  let left = flameLick(x + 0.53 + y * (0.18 + 0.22 * sin(t + 4.3 * y)), y, 0.48, 0.55 + 0.14 * sin(t + 2.0));
  let right = flameLick(x - 0.50 - y * (0.17 + 0.18 * sin(5.2 * y - 0.77 * t)), y, 0.44, 0.63 + 0.12 * sin(0.83 * t));
  // A ribbon drawn out of the central tip: overlaps at birth, narrows at the neck, shrinks to zero aloft.
  let life = fract(t * 0.18);
  let lift = y - (crown - 0.065 + life * 0.32);
  let detached = 0.15 * (1.0 - life) * smoothstep(0.0, 0.15, life)
    - length(vec2f(x - life * 0.14 - lift * 0.6, lift * 0.85));
  let sides = max(left, right);
  let neck = max(0.0, 0.45 - abs(middle - sides));
  return max(max(middle, sides) + neck * neck / 1.8, detached);
}
// Log-local coordinates are across the bark, up through the split face, and along the fibres.
struct Billet { center: vec3f, dir: vec3f, halfLen: f32, radius: f32 };
const WOOD = array(
  Billet(vec3f(-0.74, -0.651, 0.55), vec3f(0.28, 0.025, -0.96), 0.31, 0.099),
  Billet(vec3f(-0.28, -0.645, 0.56), vec3f(0.08, 0.015, -1.0), 0.29, 0.109),
  Billet(vec3f(-0.50, -0.524, 0.445), vec3f(1.0, 0.025, -0.12), 0.36, 0.098),
  Billet(vec3f(-0.61, -0.507, 0.36), vec3f(-0.54, 0.42, -0.73), 0.065, 0.032),
  Billet(vec3f(-0.28, -0.48, 0.45), vec3f(0.48, 0.75, 0.39), 0.058, 0.028)
);
fn logBasis(w: Billet) -> mat3x3f {
  let axis = normalize(w.dir);
  let side = normalize(cross(axis, vec3f(0.0, 1.0, 0.0)));
  return mat3x3f(side, cross(side, axis), axis);
}
// Each plane clips the ray against a tapered wedge: one cleaved face, faceted bark, two cuts on the broken end.
const LOG_PLANES = array(
  vec4f(-0.26,  1.0, 0.0, 0.58), vec4f(-1.0,  0.22, 0.0, 0.86),
  vec4f(-0.8,  -0.7, 0.0, 0.76), vec4f(0.1,  -1.0,  0.0, 0.76),
  vec4f( 0.82, -0.6, 0.0, 0.88), vec4f(1.0,   0.36, 0.0, 0.85),
  vec4f( 0.20,  0.30, 1.0, 0.0), vec4f(-0.55, -0.18, 1.0, 0.0),
  vec4f( 0.13, -0.25,-1.0, 0.0)
);
fn logHit(o: vec3f, D: vec3f, w: Billet, limit: f32) -> vec2f {
  var s0 = 0.0;
  var s1 = limit;
  var face = 0;
  for (var k = 0; k < 9; k++) {
    let plane = LOG_PLANES[k];
    let shoulder = w.radius * plane.w;
    let n = vec3f(plane.xy, plane.z + 0.19 * shoulder / w.halfLen);
    let d = select(shoulder, w.halfLen, k >= 6);
    let no = dot(n, o);
    let nd = dot(n, D);
    if (abs(nd) < 1e-5) { if (no > d) { return vec2f(limit, 0.0); } continue; }
    let sk = (d - no) / nd;
    if (nd < 0.0) { if (sk > s0) { s0 = sk; face = k; } } else { s1 = min(s1, sk); }
    if (s0 > s1) { return vec2f(limit, 0.0); }
  }
  return vec2f(s0, f32(face));
}
fn fireBox(d0: vec2f, run: vec2f, level: f32) -> Flame {
  var o: Flame;
  let lv = clamp(level, 0.0, 1.4);
  if (lv == 0.0) { return o; }
  let t = g.sunDir.w;
  let mpp = g.camRight.w;
  let dr = draught();
  let O = vec3f(d0, 0.0);
  let D = vec3f(run, 1.0);
  // The first solid thing the look meets: the back wall, the left wall or the bed, then a log in front of those.
  var s = BOX_BACK;
  var what = 0;
  var N = vec3f(0.0, 0.0, -1.0);
  if (run.x < 0.0) { let sl = (BOX_LEFT - d0.x) / run.x; if (sl < s) { s = sl; what = 1; N = vec3f(1.0, 0.0, 0.0); } }
  if (run.y < 0.0) { let sb = (BOX_BED - d0.y) / run.y; if (sb < s) { s = sb; what = 2; N = vec3f(0.0, 1.0, 0.0); } }
  var woodPos = vec3f(0.0);
  var woodFace = 0;
  for (var k = 0; k < 5; k++) {
    let w = WOOD[k];
    // Most glass pixels pass above the stack. Reject them before clipping against individual facets.
    let offset = O - w.center;
    let closest = offset + D * clamp(-dot(offset, D) / dot(D, D), 0.0, s);
    if (dot(closest, closest) > (w.halfLen + w.radius) * (w.halfLen + w.radius)) { continue; }
    let basis = logBasis(w);
    let origin = offset * basis;
    let ray = D * basis;
    let hit = logHit(origin, ray, w, s);
    if (hit.x < s) {
      s = hit.x; what = 3 + k; woodFace = i32(hit.y);
      woodPos = origin + ray * s;
      N = normalize(basis * LOG_PLANES[woodFace].xyz);
    }
  }
  // Two ribbons rise out of the gap in the stack. The forward one curls around the crosspiece.
  let tall = (0.42 + 0.52 * min(lv, 1.0)) * (1.0 + 0.25 * dr.y);
  let heat = smoothstep(0.015, 0.24, lv);
  for (var j = 0; j < 2; j++) {
    let fs = select(0.53, 0.66, j == 1);
    if (fs >= s) { continue; }
    let root = select(vec2f(-0.53, BOX_BED + 0.18), vec2f(-0.73, BOX_BED + 0.10), j == 1);
    let q = d0 + run * fs - root;
    let half = select(0.32, 0.21, j == 1);
    let H = select(0.78, 0.61, j == 1) * tall * (1.0 - 0.4 * dr.x + 0.3 * dr.y);
    let ph = select(0.0, 2.6, j == 1);
    let y = q.y / H;
    let lean = dr.x * 0.5 * g.wind.x * H * max(y, 0.0) * max(y, 0.0);
    let v = fireShape(vec2f((q.x - lean) / half * select(1.0, -1.0, j == 1), y), ph);
    if (v <= 0.0) { continue; }
    // Grade the very same silhouette from its edge in. The hottest band spreads across the low belly.
    var band = i32(v > 0.035);
    let belly = v + 0.30 * (1.0 - smoothstep(0.12, 0.62, y)) - 0.54 * (1.0 - heat);
    if (v > 0.09 && belly > 0.24) { band = 2; }
    if (v > 0.16 && belly > 0.45) { band = 3; }
    if (j == 1) { band = min(band, 2); }
    var c = FIRE_RED;
    if (band == 1) { c = FIRE_ORANGE; o.heat = 0.06; }
    if (band == 2) { c = FIRE_YELLOW; o.heat = 0.3; }
    if (band == 3) { c = FIRE_WHITE; o.heat = 0.8; }
    o.col = vec4f(c, 1.0);
    return o;
  }
  // Sparks off the fire: each rises in its own column on its plane, one art pixel, cooling as it goes.
  if (s > 0.5) {
    let q = d0 + run * 0.5 - vec2f(-0.5, BOX_BED + 0.16);
    let cx = floor(q.x * 14.0);
    let h1 = hash11(cx * 7.3 + 1.0);
    let cyc = t * (0.45 + 0.5 * h1) + h1 * 9.0;
    let life = fract(cyc);
    let sx = (cx + 0.5) / 14.0 + 0.02 * sin(life * 9.0 + h1 * 30.0);
    let sy = 0.5 * tall + life * (0.3 + 0.4 * tall);
    if (abs(sx) < 0.25 && hash11(floor(cyc) * 3.1 + cx) > 0.72 - 0.3 * dr.x && abs(q.x - sx) < 0.75 * mpp && abs(q.y - sy) < 0.62 * mpp) {
      o.col = vec4f(select(select(FIRE_YELLOW, FIRE_ORANGE, life > 0.35), FIRE_RED, life > 0.7), 1.0);
      o.heat = select(0.0, 0.3, life < 0.35);
      return o;
    }
  }
  // What the look met, in the fire's light: in flat steps, as the fire is now, brightest near it, darker in the
  // box's corners, and softly unsteady with it (never a flash).
  let P = O + D * s;
  let L = BOX_CORE + vec3f(0.0, 0.25, 0.0) - P;
  let dl = length(L);
  let face = 0.4 + 0.6 * max(dot(N, L / dl), 0.0);
  let e3 = vec3f(P.x - BOX_LEFT, P.y - BOX_BED, BOX_BACK - P.z);
  var edge = min(e3.y, e3.z);
  if (what == 0) { edge = min(e3.x, e3.y); }
  if (what == 2) { edge = min(e3.x, e3.z); }
  let corner = select(0.4 + 0.6 * smoothstep(0.0, 0.3, edge), 1.0, what > 2);
  let flick = 0.92 + 0.08 * vnoise(vec2f(t * 1.3, 4.0));
  let light = clamp(lv * 1.6, 0.0, 1.0) * flick * face * corner / (1.0 + 1.2 * dl * dl);
  let lit = floor(clamp(light * 2.2, 0.0, 1.0) * 3.0 + 0.5) / 3.0;
  var c = vec3f(0.0);
  if (what < 2) {
    // Firebrick, its courses 7 cm high and bricks 21 cm, the joints a step darker where they are wide enough to see:
    // warm orange near the fire, dark red farther, sooted black in the corners.
    let along = select(P.x, P.z, what == 1);
    let row = floor((P.y - BOX_BED) / 0.07);
    let bx = fract(along / 0.21 + 0.5 * fract(row * 0.5));
    let by = fract((P.y - BOX_BED) / 0.07);
    let joint = (step(bx, 0.06) + step(by, 0.14)) * step(mpp, 0.01);
    let kiln = hash21(vec2f(floor(along / 0.21 + 0.5 * fract(row * 0.5)), row));
    let wash = corner * (1.0 - smoothstep(0.30, 0.99, length((P - BOX_CORE) * vec3f(1.05, 0.93, 0.8))));
    let brick = clamp(floor(0.7 + 4.1 * wash + 0.48 * kiln) / 4.0, 0.0, 1.0);
    c = mix(vec3f(0.19, 0.09, 0.10), vec3f(1.0, 0.55, 0.21), brick);
    c *= (1.0 - 0.21 * min(joint, 1.0)) * (0.46 + 0.54 * clamp(lv * 1.6, 0.0, 1.0));
    if (what == 0) {
      let smoke = P.y - BOX_BED + 0.09 * vnoise(P.xy * 9.0);
      let soot = floor(3.0 * smoothstep(0.24, 0.47, smoke)) / 3.0;
      c = mix(c, vec3f(0.14, 0.085, 0.10), 0.83 * soot);
    }
  } else if (what == 2) {
    // The bed: coals between the grate's bars, glowing under the fire (each lump on its own slow beat, flaring a
    // little in a gust), grey ash where it is cool, the bars dark iron.
    let q = vec2f(P.x, P.z);
    let lump = vnoise(q * 15.0 + 3.0);
    let cell = floor(q * 7.0);
    let beat = 0.5 + 0.5 * sin(t * (0.5 + 0.7 * hash21(cell)) + hash21(cell + 7.0) * 6.28);
    let near = 1.0 - clamp(length((q - BOX_CORE.xz) * vec2f(1.0, 1.3)) / 0.7, 0.0, 1.0);
    let coal = lump * near * (0.6 + 0.4 * beat) * (0.4 + 0.6 * min(lv, 1.0)) * (1.0 + 0.4 * dr.x);
    c = select(vec3f(0.11, 0.075, 0.075), vec3f(0.36, 0.14, 0.09), lit > 0.5);
    if (near < 0.3 && vnoise(q * 31.0) > 0.55) { c = select(vec3f(0.24, 0.22, 0.22), vec3f(0.45, 0.36, 0.31), lit > 0.5); }
    if (coal > 0.12) { c = FIRE_RED; }
    if (coal > 0.28) { c = FIRE_ORANGE; o.heat = 0.06; }
    if (coal > 0.45) { c = FIRE_YELLOW; o.heat = 0.25; }
    if (step(abs(fract(P.x / 0.13) - 0.5), 0.12) * step(P.z, 0.62) > 0.5) { c = select(vec3f(0.07, 0.05, 0.06), vec3f(0.3, 0.12, 0.08), lit > 0.5); o.heat = 0.0; }
  } else {
    let w = WOOD[what - 3];
    let a = woodPos.z / w.halfLen;
    let section = woodPos.xy / (w.radius * (1.0 - 0.19 * a));
    let warp = vnoise(vec2f(woodPos.z * 7.0, f32(what)));
    if (woodFace == 0) {
      // Fibres sweep around a small knot on the split plane; a few torn fibres catch the light.
      let knot = vec2f((a + 0.27) * 5.6, (section.x - 0.18) * 2.9);
      let fibre = section.x * 2.1 + warp * 0.75 + 0.92 / (1.0 + dot(knot, knot));
      c = vec3f(0.61, 0.34, 0.17);
      if (fract(fibre) < 0.20 && warp > 0.20) { c = vec3f(0.43, 0.20, 0.11); }
      if (section.x < -0.54 || (fract(fibre + 0.15) < 0.15 && warp > 0.42)) { c = vec3f(0.78, 0.48, 0.24); }
      if (dot(knot, knot) < 0.13) { c = vec3f(0.32, 0.15, 0.10); }
    } else if (woodFace >= 6) {
      let pith = section - vec2f(0.21, 0.72);
      let rings = length(pith * vec2f(1.0, 0.92)) + 0.04 * section.x;
      c = select(vec3f(0.49, 0.28, 0.16), vec3f(0.38, 0.20, 0.13), woodFace == 7);
      c *= 1.0 - 0.11 * step(fract(rings * 2.65), 0.19);
      if (abs(pith.x + pith.y * 0.37) < 0.045 * rings || rings > 1.26 + 0.10 * section.x) { c *= 0.46; }
    } else {
      // Long bark plates broken by short checks. Only fissures facing the coals carry an ember.
      let furrow = section.y * 1.65 + section.x * 0.53 + 0.63 * warp;
      let plate = floor(furrow);
      let check = fract(a * 1.65 + 0.21 * section.y + 0.60 * hash11(plate + f32(what)));
      let seam = min(abs(fract(furrow) - 0.5), 1.7 * abs(check - 0.5));
      c = select(vec3f(0.32, 0.19, 0.14), vec3f(0.22, 0.13, 0.12), woodFace == 2 || woodFace == 3);
      if (fract(furrow) > 0.62 && warp > 0.28) { c += vec3f(0.09, 0.06, 0.035); }
      if (seam < 0.12) { c = vec3f(0.125, 0.086, 0.09); }
      if (seam < 0.085 && P.y < BOX_BED + 0.115 + 0.025 * warp) {
        c = mix(FIRE_RED, FIRE_ORANGE, step(0.43, warp)) * clamp(lv * 1.8, 0.0, 1.0);
        o.heat = 0.06 * min(lv, 1.0);
      }
    }
    c *= 0.80 + 0.20 * min(lv * 1.45, 1.0);
  }
  o.col = vec4f(c, 1.0);
  return o;
}

// How much of the eye's time (motion.ts EYE) a mark on a turning wheel spends over the place d radians behind it:
// the mark is h0 to each side, it has come arc radians in that time, and there is one every period. Still, that
// is the mark itself; turning, a streak that thins as it lengthens; once the streak is a whole period long, an even
// ring. This is what the eye sees of a wheel, where a frame alone would show it standing or running backward.
fn smear(d0: f32, h0: f32, arc: f32, period: f32) -> f32 {
  if (arc >= period) { return 2.0 * h0 / period; }
  let a = max(arc, 0.03);
  let d = d0 - period * floor(d0 / period);
  var cover = 0.0;
  for (var j = -1; j <= 1; j++) {
    let dj = d + f32(j) * period;
    cover += max(0.0, min(dj + h0, a) - max(dj - h0, 0.0));
  }
  return min(cover / a, 1.0);
}

// Glass: one material for every pane and cover, a level per kind (world.ts GLASS_KINDS, where each is said and why).
// keep: how much of what is behind it comes through; add: the light the glass itself shows (what it reflects, its
// highlight, its rim, the rain on it); hl: how much of that is the highlight (lifted a little on an HDR screen).
struct GlassAt { kind: i32, q: vec2f, edge: f32 };
struct GlassHit { keep: vec3f, add: vec3f, hl: f32 };
const NGLASS = ${GLASS_KINDS.length};
const GLASS_A = array<vec4f, NGLASS>(${GLASS_KINDS.map((k) => `vec4f(${k.tint.map(f).join(', ')}, ${f(k.reflect)})`).join(', ')});
const GLASS_B = array<vec4f, NGLASS>(${GLASS_KINDS.map((k) => `vec4f(${f(k.blur)}, ${f(k.dome)}, ${f(k.grime)}, ${f(k.depth)})`).join(', ')});
const GLASS_S = array<f32, NGLASS>(${GLASS_KINDS.map((k) => f(k.shape)).join(', ')});
// Which glass a surface is (kind -1: none), and where on its pane: q from -1 to 1 across it (x along, y up), edge 0
// in its middle and 1 at its frame (0 where it has no frame to speak of).
fn glassHere(mat: u32, param: u32, wpos: vec3f, uv: vec2f) -> GlassAt {
  var o: GlassAt;
  o.kind = -1;
  let tw = vec4f(${PLACES.tapeWindow.map(f).join(', ')});
  if (mat == 3u && param == 0u) {
    o.kind = ${GLASS.door};
    o.q = (wpos.xy - vec2f(${f(PLACES.doorGlass[0])}, ${f(PLACES.doorGlass[1])})) / ${f(PLACES.doorGlass[2])};
    o.edge = length(o.q);
  } else if (mat == 3u && param >= 2u && param <= 8u) {
    o.kind = ${GLASS.lamp};
  } else if (mat == 2u) {
    o.kind = ${GLASS.crt};
    o.q = vec2f(uv.x * 2.0 - 1.0, 1.0 - 2.0 * uv.y);
    o.edge = max(abs(o.q.x), abs(o.q.y));
  } else if (mat == 15u || (mat == 16u && param == ${GLASS.tape}u)) {
    o.kind = ${GLASS.tape};
    o.q = (wpos.xy - tw.xy) / tw.zw;
    o.edge = max(abs(o.q.x), abs(o.q.y));
  } else if (mat == 16u) {
    o.kind = i32(param);
    if (param == ${GLASS.gauge}u) {
      var c = vec2f(${f(PLACES.needles[0][0])}, ${f(PLACES.needles[0][1])});
${PLACES.needles
	.slice(1)
	.map((p) => `      if (abs(wpos.x - ${f(p[0])}) < abs(wpos.x - c.x)) { c = vec2f(${f(p[0])}, ${f(p[1])}); }`)
	.join('\n')}
      o.q = (wpos.xy - c) / 0.17;
      o.edge = length(o.q);
    }
  }
  return o;
}
// What a glass shows at a point. n0: the surface's normal; behind: the light behind it (a bead of rain gathers it);
// runs: whether to draw water running down it (where the rain on upright things does not already).
fn glassAt(at: GlassAt, wpos: vec3f, n0: vec3f, behind: vec3f, runs: bool) -> GlassHit {
  var ga = GLASS_A;
  var gb = GLASS_B;
  var gs = GLASS_S;
  let A = ga[at.kind];
  let B = gb[at.kind];
  let shape = gs[at.kind];
  let refl = A.w;
  let q = at.q;
  let edge = at.edge;
  let t = g.sunDir.w;
  let mpp = g.camRight.w;
  // The pane's own axes (all the glass here stands upright, or nearly), and a domed cover's normal bulging out.
  let tx = normalize(select(cross(vec3f(0.0, 1.0, 0.0), n0), g.camRight.xyz, abs(n0.y) > 0.9));
  let ty = cross(n0, tx);
  let n = normalize(n0 + (tx * q.x + ty * q.y) * B.y * 0.7);
  let E = -g.camFwd.xyz;
  let c = clamp(dot(n, E), 0.0, 1.0);
  // A quarter of it face on, all of it at a grazing look.
  let fres = refl * (0.25 + 0.75 * pow(1.0 - c, 3.0));
  let r = reflect(g.camFwd.xyz, n);
  // What it reflects, as the pools do: the sky above, the ground before it, the sun, the lamps and the fire in front
  // of it (not what is behind it: the door's own fire), sharp or soft by the kind.
  let sharp = mix(40.0, 3.0, B.x);
  var env = mix(g.gndCol.rgb * 0.55, g.skyCol.rgb * 1.2, smoothstep(-0.35, 0.4, r.y));
  env += g.sunCol.rgb * pow(max(dot(r, g.sunDir.xyz), 0.0), sharp) * (1.4 - B.x);
  for (var k = 0u; k < 12u; k++) {
    let L = g.lights[k];
    let dl = L.pos.xyz - wpos;
    if (dot(dl, n0) < 0.3) { continue; }
    let a = clamp(1.0 - dot(dl, dl) / (L.pos.w * L.pos.w * 2.2), 0.0, 1.0);
    env += L.col.rgb * a * a * (0.12 + pow(max(dot(r, normalize(dl)), 0.0), sharp));
  }
  // The robot or the fox standing close before it, lit by the sky and the fire, as the pools show them.
  for (var w = 0; w < 2; w++) {
    let W = g.walk[w];
    let rr = select(r, vec3f(1e-4), abs(r) < vec3f(1e-4));
    let lo = (vec3f(W.x - W.z, ${f(FLOOR)}, W.y - W.z) - wpos) / rr;
    let hi = (vec3f(W.x + W.z, W.w, W.y + W.z) - wpos) / rr;
    let t0 = max(max(min(lo.x, hi.x), min(lo.y, hi.y)), min(lo.z, hi.z));
    let t1 = min(min(max(lo.x, hi.x), max(lo.y, hi.y)), max(lo.z, hi.z));
    if (t1 > max(t0, 0.0) && t0 < 2.4) {
      let p = wpos + r * max(t0, 0.0);
      let F = g.lights[0];
      let d0 = F.pos.xyz - p;
      let a0 = clamp(1.0 - dot(d0, d0) / (F.pos.w * F.pos.w), 0.0, 1.0);
      let body = select(toLinear(vec3f(0.8, 0.45, 0.22)), toLinear(vec3f(0.86, 0.84, 0.76)), w == 0);
      env = mix(env, body * (g.skyCol.rgb * 0.8 + g.sunCol.rgb * 0.45 + F.col.rgb * a0 * a0), 0.85 * (1.0 - smoothstep(1.2, 2.4, t0)));
    }
  }
  // What is behind it is set back: tinted (toward the frame most, where the glass is seen through its thickness),
  // darker at the frame, and cut by the frame's shadow on the side the eye looks past (up and right).
  var keep = mix(vec3f(1.0), A.xyz, 0.45 + 0.55 * edge * edge) * (1.0 - 0.3 * smoothstep(0.7, 1.0, edge)) * (1.0 - fres);
  keep *= 1.0 - 0.75 * B.w * smoothstep(0.8, 0.97, length(q + vec2f(0.09, 0.08)));
  var add = env * fres;
  // The highlight: a fixed shape, not a reflection of anything in particular, so it stays put while what is behind
  // flickers. Brighter at a grazing look.
  var hl = 0.0;
  if (shape < 0.5) {
    // Two streaks across a flat pane, up and to the left of its middle: a broad one and a thin one, steep on the
    // picture (the pane's x is foreshortened and runs down to the right there).
    let d = q.x * 0.874 - q.y * 0.486;
    let along = q.x * 0.486 + q.y * 0.874;
    hl = (step(abs(d + 0.46), 0.05) * step(abs(along - 0.05), 0.5) + step(abs(d + 0.27), 0.018) * step(abs(along + 0.05), 0.38)) * step(edge, 0.9);
  } else if (shape < 1.5) {
    // A domed cover: a crisp dot up and to the left, and an arc low on the right inside the rim.
    let rho = length(q);
    let dotS = step(length(q - vec2f(-0.36, 0.4)), 0.13 + 0.08 * B.x);
    let arc = step(0.66, rho) * step(rho, 0.8) * step(0.5, (q.x * 0.6 - q.y * 0.8) / max(rho, 1e-3));
    hl = max(dotS, 0.4 * arc);
  } else if (shape < 2.5) {
    // Frosted or dusty: a soft sheen where it turns up toward the sky and the eye.
    hl = 0.35 * smoothstep(0.35, 0.95, dot(n, normalize(E + vec3f(0.0, 1.0, 0.0))));
  } else {
    // Curved glass: one spot, where it turns to the eye (a little to the left), on its upper part.
    let hn = normalize(vec2f(n.x, n.z) + vec2f(1e-5));
    let he = normalize(vec2f(E.x, E.z) + vec2f(0.25 * E.z, -0.25 * E.x));
    hl = step(0.985, dot(hn, he)) * step(0.15, n.y);
  }
  // What glass collects. In a frame: soot, thickest where the top meets the frame, a brown film (the fire behind it
  // shows through it dull and brown, the sky lies faint on it). Loose (the dead hardware): fine pale dust all over.
  // Either dulls what is behind it and what it reflects, and the highlight goes under it.
  let P = vec2f(dot(wpos, tx), wpos.y);
  let gn = vnoise(P * 9.0) * 0.65 + vnoise(P * 23.0 + 5.0) * 0.35;
  let framed = step(0.001, edge);
  let corner = smoothstep(0.5, 0.95, edge) * smoothstep(-0.15, 0.6, q.y);
  let soot = framed * B.z * clamp(corner * 2.0, 0.0, 1.0) * smoothstep(0.25, 0.6, gn);
  let dust = (1.0 - framed) * B.z * (0.35 + 0.4 * smoothstep(0.3, 0.8, vnoise(P * 31.0) * 0.6 + vnoise(P * 70.0 + 3.0) * 0.4));
  keep *= (1.0 - 0.8 * soot) * (1.0 - 0.35 * dust);
  add = add * (1.0 - 0.6 * max(soot, dust)) + (g.lights[0].col.rgb * 0.05 + g.skyCol.rgb * 0.08) * soot + (g.skyCol.rgb * 0.12 + g.sunCol.rgb * 0.03) * dust + g.skyCol.rgb * 0.035 * B.z * framed * smoothstep(0.4, 0.8, gn);
  let soot2 = max(soot, dust);
  hl *= (1.0 - soot2) * (refl / 0.15) * (0.55 + 0.45 * pow(1.0 - c, 1.5));
  // (The surface is over what is behind it: under a highlight less comes through, so it reads over a bright fire too.)
  keep *= 1.0 - 0.6 * min(hl, 1.0);
  // (Pale whatever it lies over: the sky's colour, the sun's, and a little of what it reflects.)
  add += (g.skyCol.rgb * 1.3 + g.sunCol.rgb * 0.35 + env * 0.4 + vec3f(0.04)) * hl * 0.5;
  // A pale rim where the glass meets its frame, lit by the sky and by what shines through its thickness.
  if (B.w > 0.0) {
    let rim = step(0.9, edge) * step(edge, 0.975) * (0.4 + 0.6 * step(0.0, q.y - q.x));
    add += (env * 0.45 + behind * 0.3 + vec3f(0.02)) * rim * (refl / 0.15);
    keep *= 1.0 - 0.45 * rim;
  }
  // Rain: beads on the outside, each dark round its edge with a bright point on its low side (it gathers the light
  // behind the glass, and the sky); in falling rain some run, a bright head and a trail that catches the light.
  let wet = g.wx.y;
  if (wet > 0.01) {
    // (Scattered, not on a grid: one cell in two or fewer holds one, anywhere in it, most small, a few large.)
    let cs = 0.045;
    let cell = floor(P / cs);
    let hs = hash21(cell + 2.2);
    let ctr = (cell + 0.15 + 0.7 * vec2f(hash21(cell + 4.1), hash21(cell + 8.7))) * cs;
    let rb = max(mpp * (0.7 + 1.4 * hs * hs), 0.003 + 0.009 * hs * hs * hs);
    // (Fewer the smaller they come out on the picture: a bead is never less than a pixel, and a far pane of
    // one-pixel beads is glitter.)
    let on = step(hash21(cell + 17.3), 0.5 * wet * clamp(0.007 / mpp, 0.25, 1.0)) * step(length(P - ctr), rb);
    let low = step(length(P - ctr + vec2f(0.0, rb * 0.4)), rb * 0.55);
    keep *= 1.0 - 0.3 * on;
    add += (behind * 0.8 + env * 0.6 + vec3f(0.03)) * on * low;
    if (runs && g.wx.x > 0.004) {
      let lane = floor(P.x / 0.04);
      let hc = hash11(lane * 3.7 + 1.0);
      let lx = (lane + 0.2 + 0.6 * hc) * 0.04;
      let gap = 0.8 + 1.4 * hash11(lane * 7.9);
      let u = fract((P.y + t * (0.15 + 0.35 * hash11(lane * 5.1))) / gap + hc * 7.0);
      let run = step(hash11(lane * 9.3 + 2.0), 0.6 * wet) * step(abs(P.x - lx), mpp * 0.55);
      let head = step(u * gap, mpp * 2.0);
      let trail = 1.0 - smoothstep(0.0, 0.3, u);
      keep *= 1.0 - 0.3 * run * head;
      add += (behind * 0.5 + env * 0.4 + vec3f(0.02)) * run * max(head, 0.35 * trail);
    }
  }
  var o: GlassHit;
  o.keep = keep;
  o.add = add;
  o.hl = hl;
  return o;
}

@fragment fn solidF(i: SOut, @builtin(front_facing) front: bool) -> FOut {
  if (sunk(i.wpos)) { discard; }
  var n = normalize(i.nrm);
  if (!front) { n = -n; }
  var alb = toLinear(i.col.rgb);
  var emit = vec3f(0.0);
  let mat = i.aux.y;
  let t = g.sunDir.w;
  var bake = i.col.a;
  var wrap = 0.0;
  var water = 0.0;
  var spare = 0.0;
  // Above white, where the screen can show it (hot); and a colour painted as it is, unlit (rgb encoded, a: how much).
  var heat = 0.0;
  var paint = vec4f(0.0);
  if (mat == 5u) {
    // Wood: grain lines along uv.x, a little slow wander, darker knots.
    let gy = i.uv.y * 34.0 + vnoise(vec2f(i.uv.x * 2.3, i.uv.y * 9.0)) * 2.2;
    let line = smoothstep(0.42, 0.5, abs(fract(gy) - 0.5));
    let streak = vnoise(vec2f(i.uv.x * 1.1 + 7.0, i.uv.y * 21.0));
    alb *= 1.0 - 0.16 * line * (0.4 + 0.6 * vnoise(vec2f(i.uv.x * 5.0, floor(gy)))) - 0.12 * (streak - 0.5);
  } else if (mat == 7u) {
    let s = vnoise(i.wpos.xz * 9.0) * 0.6 + vnoise(i.wpos.xz * 31.0) * 0.4;
    alb = printed(alb * (0.9 + 0.2 * s), printsAt(i.wpos.xz));
  } else if (mat == 8u) {
    let s = vnoise(i.lpos.xz * 23.0 + i.lpos.y * 17.0);
    let pit = smoothstep(0.72, 0.8, vnoise(i.lpos.xy * 61.0 + i.lpos.z * 43.0));
    alb *= 0.9 + 0.18 * s - 0.14 * pit;
    let moss = smoothstep(0.35, 0.8, n.y) * smoothstep(0.38, 0.62, vnoise(i.wpos.xz * 3.1 + i.wpos.y * 2.0) + f32(i.aux.z) / 255.0 - 0.3);
    alb = mix(alb, toLinear(vec3f(0.42, 0.5, 0.27)) * (0.8 + 0.4 * vnoise(i.wpos.xz * 40.0)), moss * 0.85);
    // (The slabs' tops take a print in their dust, or a wet one after rain.)
    if (n.y > 0.8 && abs(i.wpos.y - ${f(FLOOR)}) < 0.06) { alb = printed(alb, printsAt(i.wpos.xz)); }
  } else if (mat == 6u) {
    // The cut side of the slice: turf, dark soil, then rock in uneven bands with a few stones showing.
    let depth = i.uv.y;
    let wob = vnoise(vec2f(i.uv.x * 1.4, depth * 0.7)) * 0.5 + vnoise(vec2f(i.uv.x * 5.0, 3.0)) * 0.12;
    let soil = toLinear(vec3f(0.36, 0.25, 0.18));
    let clay = toLinear(vec3f(0.62, 0.42, 0.27));
    let rock = toLinear(vec3f(0.5, 0.46, 0.42));
    let dark = toLinear(vec3f(0.3, 0.28, 0.29));
    let d = depth + wob;
    var c = soil;
    c = mix(c, clay, smoothstep(0.42, 0.46, d));
    c = mix(c, rock, smoothstep(0.86, 0.9, d));
    c = mix(c, dark, smoothstep(1.5, 1.54, d) * (1.0 - smoothstep(1.72, 1.76, d)));
    c = mix(c, rock * 0.82, smoothstep(2.1, 2.14, d));
    let band = fract(d * 5.0 + vnoise(i.uv * 3.0) * 0.6);
    c *= 1.0 - 0.1 * smoothstep(0.86, 0.94, band) * smoothstep(0.8, 1.0, d);
    let cell = floor(i.uv * vec2f(3.1, 3.7));
    let cp = (cell + 0.5 + (vec2f(hash21(cell), hash21(cell + 9.1)) - 0.5) * 0.7) / vec2f(3.1, 3.7);
    let sd = length((i.uv - cp) * vec2f(1.0, 1.5)) - 0.03 - 0.07 * hash21(cell + 3.3);
    let stone = (1.0 - smoothstep(0.0, 0.012, sd)) * step(0.55, hash21(cell + 1.7)) * smoothstep(0.3, 0.5, depth);
    c = mix(c, mix(rock, clay, hash21(cell + 5.5) * 0.5) * 1.12, stone);
    c *= 0.86 + 0.28 * vnoise(i.uv * vec2f(17.0, 23.0));
    alb = c;
  } else if (mat == 1u) {
    // Water, the way a print draws it: a flat pale indigo with pale lines that run with the stream.
    let u = i.uv.x - t * 0.55;
    let v = i.uv.y;
    let wav = v * 9.0 + sin(u * 2.1 + v * 3.0) * 0.6 + vnoise(vec2f(u * 1.3, v * 2.0)) * 1.6;
    let dash = smoothstep(0.35, 0.6, vnoise(vec2f(u * 0.9 + floor(wav) * 3.7, floor(wav))));
    let ln = (1.0 - smoothstep(0.08, 0.16, abs(fract(wav) - 0.5))) * dash;
    let deep = toLinear(vec3f(0.3, 0.46, 0.6));
    let pale = toLinear(vec3f(0.86, 0.92, 0.93));
    alb = mix(mix(deep, alb, 0.5), pale, ln * 0.85);
    let edge = smoothstep(0.38, 0.5, abs(v - 0.5));
    let foam = edge * smoothstep(0.4, 0.7, vnoise(vec2f(u * 4.0, v * 14.0)));
    alb = mix(alb, pale, foam * 0.8 + f32(i.aux.z) / 255.0 * smoothstep(0.3, 0.75, vnoise(vec2f(u * 5.0, v * 9.0))));
    wrap = 0.3;
  } else if (mat == 2u) {
    // The terminal: lines of code that scroll, a cursor, on dark glass that glows.
    let uv = i.uv;
    let rows = 6.0;
    let y = uv.y * rows + g.misc.x;
    let row = floor(y);
    let fy = fract(y);
    let ind = floor(hash21(vec2f(row, 1.0)) * 3.0) * 0.09;
    let lenr = 0.25 + 0.6 * hash21(vec2f(row, 2.0));
    let x = uv.x - 0.07 - ind;
    let word = step(0.22, hash21(vec2f(floor(x * 14.0), row)));
    var on = step(0.0, x) * step(x, lenr) * word * step(0.28, fy) * step(fy, 0.72);
    // The line being typed grows; its cursor blinks.
    let last = floor(g.misc.x + rows - 1.0);
    let typed = g.misc.y * lenr;
    if (row >= last) { on *= step(x, typed) * step(row, last); }
    let cur = step(abs(x - typed - 0.02), 0.012) * step(0.2, fy) * step(fy, 0.8) * step(abs(row - last), 0.1) * step(0.5, fract(t * 1.6));
    let hue = hash21(vec2f(row, floor(x * 26.0) * 0.0 + 4.0));
    let ink = mix(vec3f(0.45, 1.0, 0.62), vec3f(1.0, 0.7, 0.3), step(0.74, hue));
    let scan = 1.0;
    let glass = vec3f(0.06, 0.05, 0.05);
    alb = glass;
    spare = 0.02;
    emit = (ink * max(on, cur) * 1.5 + vec3f(0.02, 0.1, 0.06)) * scan * smoothstep(0.0, 0.04, min(min(uv.x, 1.0 - uv.x), min(uv.y, 1.0 - uv.y)));
    heat = 0.17 * max(on, cur);
  } else if (mat == 3u) {
    let k = litOf(i.aux.z);
    // Coals breathe: a slow swell under the quick flutter (the fire and its embers; lamps only flutter).
    let breath = select(1.0, 0.82 + 0.18 * sin(t * 1.9) + 0.1 * sin(t * 3.1 + i.wpos.x * 4.0), i.aux.z < 2u);
    let fl = (0.85 + 0.15 * sin(t * 9.0 + f32(i.aux.z) * 2.1) * sin(t * 5.3 + f32(i.aux.z))) * breath;
    emit = toLinear(vec3f(1.0, 0.62, 0.22)) * k * fl * 1.7;
    alb = mix(alb, toLinear(vec3f(1.0, 0.8, 0.5)), k * 0.6);
    // (A lamp's glass: the post's most of all.)
    heat = clamp(k * fl, 0.0, 1.0) * select(select(0.2, 0.33, i.aux.z == 8u), 0.1, i.aux.z == 1u);
    if (i.aux.z == 0u) {
      // The firebox's glass: the hot dark of the box behind the fire, red at the top and orange low, in flat bands,
      // as bright as the fire is now and no more (no beat of its own). The flame is painted over it.
      let burn = k * gutter();
      let low = clamp((g.fire.y + 0.5 - i.wpos.y) / 0.9, 0.0, 1.0);
      let band = floor(low * 4.0 + 0.3 * sin(i.wpos.x * 7.0 + t * 0.7)) / 4.0;
      // (A low fire's glass is not half as bright as a blaze's: the box is hot either way.)
      emit = mix(toLinear(vec3f(0.3, 0.07, 0.07)), toLinear(vec3f(0.58, 0.14, 0.08)), band) * pow(clamp(burn, 0.0, 1.4), 0.55) * 0.8;
      spare = 0.02;
      alb = mix(alb, toLinear(vec3f(0.2, 0.06, 0.05)), clamp(k, 0.0, 1.0) * 0.9);
      // The fire is not on the glass: it stands back in the box, seen through the bore in the door's iron (DOOR_BORE
      // deep, as round as the glass). Each point of the glass looks along the eye's look (run: the step across the
      // door for each metre into it), and where the look hits the bore's side before its far edge it sees that wall:
      // a crescent on the side the eye looks past (low and left), the fire cut by it. (The look never turns, the
      // view only pans, so the fire is placed where it shows through the glass's middle: no plane of its own.)
      let c0 = vec2f(${f(PLACES.doorGlass[0])}, ${f(PLACES.doorGlass[1])});
      let R = ${f(PLACES.doorGlass[2])};
      let run = g.camFwd.xy / max(-g.camFwd.z, 0.2);
      let d0 = i.wpos.xy - c0;
      let rb = length(d0 + run * DOOR_BORE) / R;
      // Behind the glass, the box and the fire in it (fireBox). Just past the bore's far edge the box is in the
      // door's shadow, a step darker.
      let fb = fireBox(d0, run, burn);
      var fire = fb.col.rgb * (1.0 - 0.45 * step(0.86, rb));
      heat = fb.heat * (1.0 - step(0.86, rb));
      if (rb > 1.0) {
        // The bore's wall: dark iron, lit by the fire from within the deeper it goes (where on it the look lands:
        // u, 0 at the glass, 1 at the far edge), in three flat steps, and a dark line along its far edge.
        let A = dot(run, run);
        let B = 2.0 * dot(d0, run);
        let C = dot(d0, d0) - R * R;
        let u = clamp((-B + sqrt(max(B * B - 4.0 * A * C, 0.0))) / (2.0 * A) / DOOR_BORE, 0.0, 1.0);
        let lit = floor(u * 3.0) / 2.0 * pow(clamp(burn, 0.0, 1.4), 0.55);
        fire = mix(vec3f(0.086, 0.063, 0.075), vec3f(0.36, 0.14, 0.09), clamp(lit, 0.0, 1.0) * 0.7);
        if ((rb - 1.0) * R < 1.2 * g.camRight.w) { fire = vec3f(0.07, 0.05, 0.06); }
        heat = 0.0;
      }
      paint = vec4f(fire, clamp(burn * 5.0, 0.0, 1.0));
    }
  } else if (mat == 15u) {
    // A tape reel behind its window: a cream flange with three openings, the dark tape showing through them as far
    // out as it is wound. It turns as the eye would see it (smear): slowly, three openings; fast, three streaks
    // that lengthen; rewinding, an even ring with a faint slow shimmer in it.
    let S = g.spin[min(i.aux.z, 1u)];
    let q = i.wpos.xy - select(vec2f(${f(PLACES.reels[0][0])}, ${f(PLACES.reels[0][1])}), vec2f(${f(PLACES.reels[1][0])}, ${f(PLACES.reels[1][1])}), i.aux.z > 0u);
    let r = length(q);
    if (r > 0.2) { discard; }
    let third = 2.0943951;
    let arc = abs(S.y) * ${f(EYE)};
    let sg = select(1.0, -1.0, S.y < 0.0);
    var open = smear((S.x - atan2(q.y, q.x)) * sg, 0.5, arc, third) * step(0.085, r) * step(r, 0.172);
    // (The shimmer drifts slowly the way the reel turns, never faster: a steady texture, not a beat.)
    open *= 1.0 + 0.14 * sin(3.0 * atan2(q.y, q.x) - sg * t * 1.3) * smoothstep(0.7 * third, third, arc);
    // (Mixed as paint, not as light: the ring is then a plain half-and-half dither of the flange and the dark.)
    let behind = select(vec3f(0.07, 0.065, 0.1), vec3f(0.29, 0.165, 0.15), r < S.z);
    alb = toLinear(mix(pow(alb, vec3f(1.0 / 2.2)), behind, clamp(open, 0.0, 1.0)));
    // The hub, and the screw in it.
    if (r < ${f(REEL.hub)} - 0.012) { alb = toLinear(vec3f(0.66, 0.59, 0.48)); }
    if (r < 0.022) { alb = toLinear(vec3f(0.12, 0.11, 0.17)); }
  } else if (mat == 4u) {
    let tx = textureSampleLevel(atlas, atlasSamp, i.uv, 0.0);
    alb = mix(alb, toLinear(tx.rgb), tx.a);
  } else if (mat == 9u) {
    let k = f32(i.aux.z) / 255.0;
    emit = toLinear(vec3f(1.0, 0.7, 0.4)) * 0.35 * k;
    wrap = 0.4;
  } else if (mat == 11u) {
    // Old iron: mottled, rust that runs down from seams and gathers low, moss on what faces the sky.
    let k = f32(i.aux.z) / 255.0;
    let s = vnoise(i.wpos.xy * 9.0 + i.wpos.z * 7.0);
    let run = vnoise(vec2f((i.wpos.x + i.wpos.z) * 7.0, i.wpos.y * 1.1));
    let rust = smoothstep(0.42, 0.7, run * 0.7 + s * 0.3 + k * 0.6 - 0.25);
    alb *= 0.86 + 0.26 * s;
    alb = mix(alb, toLinear(mix(vec3f(0.56, 0.31, 0.17), vec3f(0.71, 0.42, 0.2), s)), rust * 0.85);
    let moss = smoothstep(0.5, 0.9, n.y) * smoothstep(0.4, 0.6, vnoise(i.wpos.xz * 2.3) + k * 0.4);
    alb = mix(alb, toLinear(vec3f(0.3, 0.48, 0.25)), moss * 0.8);
  } else if (mat == 12u) {
    // A panel of small lamps: a grid, each on its own slow blink, a few red.
    let cell = floor(i.uv * vec2f(f32(i.aux.z & 15u) + 2.0, f32(i.aux.z >> 4u) + 1.0));
    let f = fract(i.uv * vec2f(f32(i.aux.z & 15u) + 2.0, f32(i.aux.z >> 4u) + 1.0));
    let dot2 = step(abs(f.x - 0.5), 0.22) * step(abs(f.y - 0.5), 0.26);
    let h = hash21(cell + 3.1);
    let on = step(0.45, fract(h * 7.0 + floor(t * (0.5 + h)) * 0.37)) * (0.35 + 0.65 * litOf(15u));
    let lamp = mix(mix(vec3f(1.0, 0.72, 0.25), vec3f(0.4, 1.0, 0.6), step(0.6, h)), vec3f(1.0, 0.25, 0.15), step(0.88, h));
    alb = mix(alb, vec3f(0.03, 0.03, 0.04), dot2);
    emit = lamp * dot2 * on * 1.3;
  } else if (mat == 13u) {
    let wl = waterLook(i.wpos, n);
    alb = wl.alb;
    emit = wl.emit;
    wrap = 0.3;
    water = 1.0;
    spare = 0.34;
  } else if (mat == 10u) {
    let s = vnoise(i.wpos.xz * 14.0 + i.wpos.y * 9.0);
    alb *= 0.88 + 0.24 * s;
  }
  // Rain on what faces the sky: first spots a few centimetres across, more until they join and the thing is dark
  // and shining.
  // (Stone, wood, iron and bare ground; not the crowns' masses, which are plain and high.)
  var wetK = 0.0;
  var sheen = vec3f(0.0);
  if (g.wx.y > 0.004 && n.y > 0.55 && water < 0.5 && ((mat == 0u && i.wpos.y < 2.6) || mat == 5u || mat == 7u || mat == 8u || mat == 10u || mat == 11u || mat == 12u)) {
    // (In spots only while rain is falling on it: the first drops (DROPS). Damp that nothing is raining on, fog's dew
    // or a shower's drying, is even: fog is wet 0.25 and no rain.)
    let spots = rainSpots(i.lpos, g.wx.y, g.camRight.w);
    let falling = smoothstep(0.004, 0.06, g.wx.x);
    let wet = mix(smoothstep(0.0, 0.75, g.wx.y), mix(spots, 1.0, smoothstep(0.4, 0.75, g.wx.y)), falling) * smoothstep(0.55, 0.8, n.y);
    wetK = wet;
    alb *= mix(1.0, 0.5, wet);
    // The sheen: the sky, and each lamp and fire where the eye would see it thrown back.
    let r = reflect(g.camFwd.xyz, n);
    sheen = g.skyCol.rgb * 0.07;
    for (var k = 0u; k < 12u; k++) {
      let L = g.lights[k];
      let dl = L.pos.xyz - i.wpos;
      let at = clamp(1.0 - dot(dl, dl) / (L.pos.w * L.pos.w * 1.6), 0.0, 1.0);
      let sp = max(dot(r, normalize(dl)), 0.0);
      sheen += L.col.rgb * at * at * (sp * sp * sp * sp * sp * sp) * 0.22;
    }
    emit += sheen * wet * step(0.5, vnoise(i.wpos.xz * vec2f(26.0, 7.0)) + 0.25 * g.wx.y);
    // A near stroke thrown back by the wet (sunDir and sunCol are the stroke's while it lights the ground, sky.ts
    // envAt): cold glints from its side for the instant it lasts, a little above white.
    if (g.hdr.w > 0.004) {
      let glint = pow(max(dot(r, g.sunDir.xyz), 0.0), 14.0) * wet * g.hdr.w * step(0.4, vnoise(i.wpos.xz * vec2f(31.0, 11.0)));
      emit += g.sunCol.rgb * glint * 2.4;
      heat = max(heat, 0.5 * glint);
    }
    // Under each warm light a long soft streak of it lies on the wet ground toward the eye (the wet-night
    // reflection), broken into dashes; the pool's true mirror image is besides this.
    if (n.y > 0.9) {
      let toEye = -normalize(g.camFwd.xz);
      for (var k = 0; k < 2; k++) {
        let src = select(g.lights[6].pos.xyz, g.fire.xyz, k == 0);
        let col = select(g.lights[6].col.rgb, g.lights[0].col.rgb, k == 0);
        let dv = i.wpos.xz - src.xz;
        let s = dot(dv, toEye);
        let lat = dot(dv, vec2f(toEye.y, -toEye.x));
        let sm = max(src.y - i.wpos.y, 0.1) * 1.22;
        let w = 0.2 + 0.12 * max(s, 0.0);
        let along = smoothstep(0.1 * sm, 0.8 * sm, s) * (1.0 - smoothstep(1.0 * sm, 2.6 * sm, s));
        let dash = 0.45 + 0.55 * step(0.42, vnoise(vec2f(lat * 9.0, s * 26.0)));
        emit += col * exp(-(lat * lat) / (w * w)) * along * dash * wet * 0.13;
      }
    }
    // Drops bursting on it, where their streaks end: a flat burst of specks and a dark wet dot on stone and earth, a
    // brighter, quicker spatter on iron and wood. (A speck is seen by the light there is: pale under the sky, gold by
    // the fire, next to nothing in the dark.)
    if (n.y > 0.9 && g.wx.x > 0.004) {
      let hit = landing(i.wpos, select(1, 2, mat == 5u || mat == 11u || mat == 12u));
      alb = mix(alb * (1.0 - 0.3 * hit.dark), vec3f(1.5), min(hit.speck, 1.0));
      emit += g.skyCol.rgb * 0.5 * hit.speck;
    }
  } else if (g.wx.y > 0.004 && abs(n.y) < 0.35 && i.wpos.y < 3.2 && (mat == 0u || mat == 3u || mat == 4u || mat == 5u || mat == 2u)) {
    // Water running down what stands upright (the cabinets, the terminal's glass, the firebox door): in thin
    // columns, each with its own pace, a pale drop at the head of a dark wet trail. Which columns run follows the
    // wet; how fast each runs never changes.
    let along = dot(i.wpos.xz, vec2f(-n.z, n.x));
    let cid = floor(along * 38.0) + floor(n.x * 2.0 + 0.5) * 57.0;
    let h = hash11(cid * 1.31);
    let on = step(h, 0.62 * g.wx.y);
    let pace = 0.22 + 0.5 * hash11(cid * 2.7);
    let gap = 1.3 + 1.8 * hash11(cid * 5.3);
    let u = fract((i.wpos.y + t * pace) / gap + h * 9.0);
    let trail = on * (1.0 - smoothstep(0.0, 0.45, u));
    alb *= mix(1.0, 0.56, trail);
    let head = on * step(u * gap, 0.07) * clamp(g.wx.x * 4.0, 0.25, 1.0);
    // The wet face throws the lamps and the fire back, in the running columns most.
    let r = reflect(g.camFwd.xyz, n);
    var glint = g.skyCol.rgb * 0.5;
    for (var k = 0u; k < 12u; k++) {
      let L = g.lights[k];
      let dl = L.pos.xyz - i.wpos;
      let at = clamp(1.0 - dot(dl, dl) / (L.pos.w * L.pos.w * 1.6), 0.0, 1.0);
      glint += L.col.rgb * at * at * (0.35 + 0.65 * pow(max(dot(r, normalize(dl)), 0.0), 4.0));
    }
    emit += glint * (head * 0.9 + trail * 0.06 * g.wx.y);
  }
  // The pad's hollows: water stands in them (two never dry; a shower fills the rest, each from its middle out).
  let padY = i.wpos.y - g.gndCol.w;
  // (A joint between two flagstones that the water covers: its walls are under water, dark, not pale stone.)
  if (n.y < 0.5 && padY < 0.0 && padY > -0.25 && poolDeep(i.wpos.xz) > 0.0) { alb *= 0.3; }
  if (n.y > 0.9 && padY < 0.02 && padY > -0.25) {
    // A pool is a small body of water, not a sheet of mirror. Its edge follows the stones: each flagstone sits a
    // little high or low and is chipped (slabLift), and the joints between them lie lower, so the water runs up
    // them ahead of the pool and stays in them as it dries.
    let pf = poolFill(i.wpos.xz);
    let has = clamp(pf.y * 6.0, 0.0, 1.0);
    let deep = pf.x + select(slabLift(i.wpos.xz), 0.2, padY < -0.02) * has;
    // Round a pool the stone is dark with wet for a hand's width, rain or not.
    if (deep <= 0.0 && abs(padY) < 0.02) { alb *= mix(0.62, 1.0, smoothstep(0.0, 0.14, -deep)); }
    if (deep > 0.0) {
      water = smoothstep(0.0, 0.012, deep);
      let fade = g.wx2.w;
      // How deep: the shallows at the edge show the wet stone and its joints with only a faint image on them; the
      // image strengthens toward the deep middle, where the bottom is lost.
      let depth = smoothstep(0.0, 0.55, deep);
      let shallow = 1.0 - smoothstep(0.0, 0.3, deep);
      // The bottom: the stone, silt lying in drifts on it, a few leaves sunk and gone dark.
      var bed = alb * mix(1.0, 0.75, 1.0 - wetK);
      bed = mix(bed, toLinear(vec3f(0.34, 0.28, 0.18)), 0.5 * smoothstep(0.5, 0.78, vnoise(i.wpos.xz * 3.1 + 11.0)));
      bed *= 1.0 - 0.22 * step(0.74, hash21(floor(i.wpos.xz * 31.0) + 2.0));
      let lc = floor(i.wpos.xz / 0.27);
      let lh = hash21(lc + 5.5);
      let lp = (fract(i.wpos.xz / 0.27) - 0.5 - (vec2f(hash21(lc + 1.1), hash21(lc + 2.2)) - 0.5) * 0.5) * 0.27;
      let la = lh * 40.0;
      let lq = vec2f(lp.x * cos(la) + lp.y * sin(la), -lp.x * sin(la) + lp.y * cos(la)) / vec2f(0.06, 0.028);
      let sunkLeaf = step(dot(lq, lq), 1.0) * step(lh, 0.3);
      bed = mix(bed, mix(toLinear(vec3f(0.3, 0.19, 0.1)), toLinear(vec3f(0.23, 0.27, 0.12)), step(0.14, lh)), sunkLeaf * 0.85);
      // The water's own colour: clear, a cool dark tea that deepens with the depth; darker at night, so what gives
      // light glows in it.
      let dayK = mix(0.55, 1.0, clamp(dot(g.skyCol.rgb, vec3f(0.33)) * 3.2 - 0.3, 0.0, 1.0));
      let under = bed * mix(vec3f(0.74, 0.76, 0.7), vec3f(0.13, 0.18, 0.17), depth) * dayK;
      // A leaf or a petal afloat: one to a stretch of water, drifting a hand's width about its place and turning slowly.
      let fc = floor(i.wpos.xz / 0.95);
      let fh = hash21(fc + 8.8);
      let fo = (fc + 0.5 + 0.2 * vec2f(sin(t * 0.11 + fh * 30.0), cos(t * 0.083 + fh * 17.0))) * 0.95;
      let fa = fh * 20.0 + t * 0.14 * (fh * 4.0 - 1.0);
      let fd = i.wpos.xz - fo;
      let fq = vec2f(fd.x * cos(fa) + fd.y * sin(fa), -fd.x * sin(fa) + fd.y * cos(fa)) / vec2f(0.085, 0.045);
      let afloat = step(dot(fq, fq), 1.0) * step(fh, 0.5) * step(0.07, deep);
      let leafCol = mix(mix(toLinear(vec3f(0.78, 0.6, 0.22)), toLinear(vec3f(0.62, 0.3, 0.14)), step(0.2, fh)), toLinear(vec3f(0.92, 0.62, 0.66)), step(0.38, fh));
      // The thin bright line where the water climbs the stone: only on the side that faces the light.
      var rim = 0.0;
      if (deep < 0.05) {
        let grad = vec2f(poolDeep(i.wpos.xz + vec2f(0.05, 0.0)) - pf.x, poolDeep(i.wpos.xz + vec2f(0.0, 0.05)) - pf.x);
        let facing = smoothstep(0.05, 0.6, dot(normalize(grad + vec2f(1e-5)), normalize(g.sunDir.xz + vec2f(1e-5))));
        rim = (1.0 - smoothstep(0.008, 0.045, deep)) * step(0.0005, deep) * facing;
      }
      // How much of the pixel is what the water throws back. With a mirror image (g.wx2.w, eased in as the stone
      // gets wet) compose lays it in; without one (fair weather, a phone) it is the sky alone, laid in here.
      let mir = mix(0.16, 0.96, depth) * (1.0 - rim) * (1.0 - afloat);
      // (Where the water mirrors the scene, compose draws the drops' rings and crowns over the mirror image.)
      var hit: Hit;
      hit.speck = 0.0; hit.dark = 0.0; hit.ring = 0.0;
      if (fade < 0.99) { hit = landing(vec3f(i.wpos.x, g.gndCol.w, i.wpos.z), 0); }
      let ring = hit.ring * (1.0 - afloat);
      let wl = waterLook(i.wpos, n);
      alb = mix(mix(under * (1.0 - mir * (1.0 - fade)), leafCol, afloat), vec3f(1.5), min(hit.speck, 1.0) * (1.0 - fade));
      // (With no image of what stands over it, most of the water is taken to mirror the dark of the trees: the sky
      // shows in it only in soft-edged reaches.)
      let open = mix(0.28, 1.0, smoothstep(0.3, 0.75, vnoise(i.wpos.xz * 1.1 + 5.0)));
      emit = emit * fade + wl.emit * 0.1 * mir + skyInWater(i.wpos.xz) * open * mir * (1.0 - fade)
        + (g.skyCol.rgb * 0.9 + vec3f(0.04)) * ring * (1.0 - fade)
        + (g.skyCol.rgb * 1.2 + g.sunCol.rgb * 0.45 + vec3f(0.05) + sheen * 2.0) * rim;
      wrap = mix(0.3, wrap, fade);
      spare = mix(0.34 * step(0.5, water), 0.22 + 0.26 * mir * fade, step(0.001, fade));
    } else if (g.wx2.w > 0.001 && wetK > 0.0 && abs(padY) < 0.02) {
      // Wet stone that is not under water: a faint, smeared mirror image for its sheen (compose).
      spare = 0.06 + 0.12 * wetK;
      alb *= mix(1.0, 0.8, wetK);
    } else if (padY < -0.02 && g.wx.y > 0.2) {
      // Between the flagstones the water runs to the nearest hollow: glints going that way, while it rains and
      // for as long as the hollows are still filling.
      let run = runTo(i.wpos.xz);
      let ph = dot(i.wpos.xz, run.xy) * 5.0 - t * 1.1 + hash21(floor(i.wpos.xz * 3.0)) * 6.0;
      let flow = clamp(g.wx.x * 2.5 + 0.4 * g.wx.y, 0.0, 1.0) * (0.3 + 0.7 * run.z);
      alb *= 0.6;
      emit += (g.skyCol.rgb * 0.9 + vec3f(0.05)) * step(0.8, fract(ph)) * flow;
    }
  }
  // The puddle on the trodden way is mud: opaque brown water that mirrors nothing, only a pale sheen of sky that
  // moves on it and the rings of drops; round it a soft dark rim of wet earth. (It is what makes the stone pools clear.)
  if (mat == 7u && i.wpos.z > 3.3) {
    let md = mudDeep(i.wpos.xz);
    if (md > 0.0) {
      let inK = smoothstep(0.0, 0.05, md);
      let sheenK = smoothstep(0.5, 0.62, vnoise(i.wpos.xz * vec2f(5.0, 2.2) + vec2f(t * 0.05, 3.0)) + 0.25 * smoothstep(0.0, 0.5, md));
      let hit = landing(i.wpos, 0);
      let ring = hit.ring;
      n = normalize(mix(n, vec3f(0.0, 1.0, 0.0), inK));
      alb = mix(alb * 0.5, mix(toLinear(vec3f(0.3, 0.21, 0.13)), toLinear(vec3f(0.47, 0.36, 0.22)), smoothstep(0.0, 0.5, md)), inK);
      alb = mix(alb * (1.0 - 0.35 * hit.dark), vec3f(1.2), min(hit.speck, 1.0) * inK);
      emit = emit * (1.0 - inK) + (g.skyCol.rgb * (0.03 + 0.13 * sheenK) + (g.skyCol.rgb * 0.4 + vec3f(0.03)) * ring) * inK;
      wrap = 0.3;
    } else {
      alb *= mix(0.5, 1.0, smoothstep(0.0, 0.22, -md));
    }
  }
  // Glass over whatever this is (glassAt): over its lit colour, its glow and what is painted on it alike. (Water runs
  // down the door and MAT.glass here; the rest already has it from the rain on upright things.)
  let gat = glassHere(mat, i.aux.z, i.wpos, i.uv);
  if (gat.kind >= 0) {
    let gl = glassAt(gat, i.wpos, n, mix(emit, toLinear(paint.rgb), paint.a), mat == 16u || gat.kind == ${GLASS.door});
    alb *= gl.keep;
    emit = emit * gl.keep + gl.add;
    if (paint.a > 0.0) { paint = vec4f(pow(clamp(toLinear(paint.rgb) * gl.keep + gl.add, vec3f(0.0), vec3f(1.0)), vec3f(1.0 / 2.2)), paint.a); }
    heat = max(heat, 0.3 * gl.hl);
  }
  // Water takes little of the light that falls on it: what it shows is what it mirrors.
  let c = lightOn(alb, n, i.wpos, bake, wrap) + emit;
  var o: FOut;
  o.col = vec4f(mix(encode(c), paint.rgb, paint.a), hot(heat));
  // The spare mark: 0 a solid; 0.02 glass that glows (the firebox door, the terminal's screen: rain is not drawn across it); 0.06 to 0.18 wet flagstone (how wet); 0.22 to 0.48 standing water (how much of it is
  // mirror); 1 plants; BIRD_MARK a bird.
  if (isBird(i.aux.x)) { spare = BIRD_MARK; }
  o.mark = markOf(n, i.aux.w, spare);
  return o;
}

struct POut {
  @builtin(position) clip: vec4f,
  @location(0) wpos: vec3f,
  @location(1) nrm: vec3f,
  @location(2) col: vec4f,
  @location(3) tip: f32,
  @location(4) load: f32,
};
@vertex fn plantV(@location(0) v: vec4f, @location(1) i0: vec4f, @location(2) i1: vec4f, @location(3) i2: vec4f, @builtin(instance_index) ix: u32) -> POut {
  // (Bent out of the bodies that go through it: trample.ts.)
  let p = trample(plant(v, i0, i1, i2, 1.0), i0, i1, ix);
  var o: POut;
  o.wpos = p.pos;
  o.nrm = p.nrm;
  // The wind seen in the grass and the crowns: where a gust is, they turn over and show their pale side, a band of
  // light that runs across the clearing with the front (the grass first, the crowns a beat after).
  o.col = vec4f(p.col * (1.0 + 0.5 * p.sheen) + vec3f(0.11, 0.12, 0.07) * p.sheen, i1.w);
  o.tip = p.tip;
  o.load = p.load;
  o.clip = clipOf(p.pos);
  return o;
}
@fragment fn plantF(i: POut, @builtin(front_facing) front: bool) -> FOut {
  if (sunk(i.wpos)) { discard; }
  var n = normalize(i.nrm);
  if (i.col.a > 0.5) {
    // A leaf is lit from either side, and mostly as the canopy it belongs to: lean its normal up. Its side turns
    // over smoothly as it tips past the sun (a hard turn made a leaf blink when it nodded or the sun moved).
    n = normalize(n * clamp(dot(n, g.sunDir.xyz) * 5.0, -1.0, 1.0) + vec3f(0.0, 0.9, 0.0));
  }
  var alb = toLinear(i.col.rgb);
  // Rooted things are darker at the root, where the others shade them.
  let root = select(1.0, 0.55 + 0.45 * smoothstep(0.0, 0.7, i.tip), i.col.a < 0.5);
  alb *= root;
  // A leaf carrying water is darker, and the water gathers pale at its tip before it lets go.
  alb *= mix(1.0, 0.7, i.load);
  var c = lightOn(alb, n, i.wpos, mix(0.75, 1.0, i.tip), 0.35);
  c += (g.skyCol.rgb * 0.25 + vec3f(0.015)) * step(0.9, i.load) * step(0.88, i.tip) * step(0.5, i.col.a);
  var o: FOut;
  o.col = vec4f(encode(c), 1.0);
  o.mark = markOf(n, 0u, 1.0);
  return o;
}

// ---- cards: the flat fire ----
struct CIn {
  @location(0) corner: vec2f,
  @location(1) i0: vec4f,   // position, size
  @location(2) i1: vec4f,   // kind, phase, lit index, aspect
  @location(3) i2: vec4f,   // colour, strength
};
struct COut {
  @builtin(position) clip: vec4f,
  @location(0) uv: vec2f,
  @location(1) @interpolate(flat) k: vec4f,
  @location(2) @interpolate(flat) col: vec4f,
  @location(3) wp: vec3f,
  @location(4) dep: f32,
};
struct CFOut { @location(0) col: vec4f, @location(1) mark: vec4f, @builtin(frag_depth) depth: f32 };
// Where a card is and how it is drawn, kind by kind: cardV draws it, and the checks' probes ask it
// (client/lib/hero/probe.ts), so a check asserts what is drawn.
struct Carried {
  pos: vec3f,
  size: f32,
  prog: f32,
  lit: f32,
  flap: f32,
  flat: f32,
  // The card's long axis across the picture, and its width over its length (a wind line lies along the flow).
  axis: vec2f,
  thin: f32,
  // A wind line: the run of it in the world for each unit of its length across the picture.
  seg: vec3f,
};
fn carried(i0: vec4f, i1: vec4f, i2: vec4f) -> Carried {
  var c: Carried;
  let lit = litCard(u32(i1.z));
  var size = i0.w;
  var pos = i0.xyz;
  let t = g.sunDir.w;
  var prog = i1.y;
  var flap = 1.0;
  var flat = 0.0;
  var axis = vec2f(1.0, 0.0);
  var thin = 1.0;
  var seg = vec3f(0.0);
  // What the air carries goes round what stands (carry) and never into it (keepOut). How much of it keepOut lets show:
  // one deep in a tall thing, or where the way out of it is not one way, is not drawn.
  var show = 1.0;
  if (i1.x < 0.5) { size *= lit; }
  if (i1.x > 0.5 && i1.x < 1.5) {
    // A spark or firefly: wanders, and winks.
    let a = t * 0.6 + i1.y * 40.0;
    pos += vec3f(sin(a * 1.3), sin(a * 0.9 + 1.0) * 0.6, cos(a * 1.1)) * 0.25 * i2.w;
    // (A gust shoves the motes and the fireflies downwind together, and they drift back in the lull.)
    let shove = 0.5 * gustCrown(pos) * min(g.wind.z, 1.8);
    pos = carry(pos, shove) + vec3f(0.0, 0.06 * shove, 0.0);
    let ko = keepOut(pos);
    pos = ko.xyz;
    show = ko.w;
    size *= (0.55 + 0.45 * sin(t * 2.3 + i1.y * 17.0)) * max(lit, i1.w);
  }
  if (i1.x > 1.5 && i1.x < 2.5) {
    // Steam: rises and widens over its life, again and again.
    // With i1.w set it is smoke: it climbs that many times higher, leans with the wind, and needs its fire.
    // Each puff goes as hard as the gust was when it left the stack, so a gust tears the column over sideways and
    // the kink climbs it; in the lull the smoke stands up again.
    let u = fract(t * 0.22 + i1.y);
    let blown = 0.6 + gustWide(i0.xyz, u / 0.22, 0.07) * min(g.wind.z, 1.8);
    let rise = (0.9 + i1.w * 0.9) * (1.0 - 0.3 * min(blown - 0.6, 1.0) * step(0.5, i1.w));
    let half = vec3f(0.0, 0.5 * u * rise, 0.0);
    pos = carry(pos + half, u * (0.3 + u) * i1.w * 0.5 * blown) + half + vec3f(sin(u * 5.0 + i1.y * 9.0) * 0.08, 0.0, 0.0);
    let ko = keepOut(pos);
    pos = ko.xyz;
    show = ko.w;
    size *= (0.5 + u) * sin(u * 3.14159) * select(1.0, clamp(lit, 0.0, 1.0), i1.w > 0.5);
  }
  if (i1.x > 2.5 && i1.x < 3.5) {
    // An ember: rises from its fire and dies, only while that fire burns.
    // Thrown up and out, slowed, carried off by the wind, and gone dark before it lands.
    let life = 1.6 + 1.4 * hash11(i1.y * 3.0);
    let u = fract(t / life + i1.y * 7.0);
    let a = i1.y * 50.0 + floor(t / life + i1.y * 7.0) * 2.4;
    let s = u * life;
    let out = 0.25 + 0.6 * hash11(a);
    // (One thrown out in a gust streams off low and far downwind: how hard the gust was as it left.)
    let tore = gustWide(i0.xyz, s, 0.07) * min(g.wind.z, 1.8);
    let reach = 0.25 + 0.6 * tore;
    var half = vec3f(0.0, 0.5 * ((1.9 + 1.2 * hash11(a + 1.0)) * s - 0.75 * s * s) * (1.0 - 0.45 * min(tore, 1.0)), 0.0);
    var way = vec3f(sin(a), 0.0, cos(a));
    // (w: one out of an opening low in the firebox's face, the grate: thrown out through it, to the eye's side, and it
    // climbs w metres at most. Higher it would cross the door's glass, and nothing of the fire is drawn over that.)
    if (i1.w > 0.0) {
      way = vec3f(0.7 * sin(a), 0.0, 0.4 + 0.6 * abs(cos(a)));
      if (half.y > 0.0) { half.y = 0.5 * i1.w * (1.0 - exp(-2.0 * half.y / i1.w)); }
    }
    let thrown = way * out * s * (1.0 - 0.4 * tore);
    pos = carry(pos + thrown + half, s * (0.6 * tore + 0.6 * s) * reach) + half;
    let ko = keepOut(pos);
    pos = ko.xyz;
    show = ko.w;
    size *= lit * (1.0 - u * u) * step(0.02, u) * (0.8 + 0.2 * sin(t * 7.0 + a));
    // (How far through its life: it cools as it goes, cardF.)
    prog = u;
  }
  if (i1.x > 12.5) {
    // A worm (birds.ts wormCards): it lies where it is put; cardV lays the card along it.
  } else if (i1.x > 11.5) {
    // A night visitor's eye (story.ts TAPETUM): it stays where it is put.
  } else if (i1.x > 10.5) {
    // Dust off the dry path as a front crosses it: a few grains skitter up and downwind, low, and settle; none once
    // the path is wet.
    let fr = frontAt(pos);
    let sn = fr.x - 0.3 * hash11(i1.y * 7.0);
    let take = step(hash11(fr.y * 1.7 + i1.y * 13.0), clamp((g.wind.z - 0.45) * 0.9, 0.0, 0.9));
    let on = take * step(0.0, sn) * step(sn, 1.4) * (1.0 - smoothstep(0.08, 0.35, g.wx.y));
    let hop = 0.3 * (0.4 + hash11(i1.y * 5.0)) * sin(clamp(sn / 1.4, 0.0, 1.0) * 3.14159);
    pos = carrySince(pos, clamp(sn, 0.0, 1.4) * (1.6 + 0.9 * hash11(i1.y * 3.0)), t - max(sn, 0.0), false) + vec3f(0.12 * sin(sn * 5.0 + i1.y * 9.0), hop, 0.12 * cos(sn * 4.0 + i1.y * 7.0));
    let ko = keepOut(pos);
    pos = ko.xyz;
    show = ko.w;
    size *= on * (1.0 - sn / 1.4);
  } else if (i1.x > 9.5) {
    // A wind line: the way an illustrator draws wind, a stroke that rides a gust front across the clearing. It draws
    // itself on, curls at its head, and its tail follows it off. A few to a front, more in a harder wind, none in a
    // calm or in fog; never in the water's mirror (it is a mark on the picture, not a thing in the air). It rides the
    // air round what stands and lies along the flow where it is.
    let fr = frontAt(pos);
    let take = step(hash11(fr.y * 2.3 + i1.y * 17.0), clamp((g.wind.z - 0.62) * 1.1, 0.0, 0.6));
    prog = fr.x / 1.8;
    let run = min(fr.x, 1.8) * ${f(GUST.speed)};
    let hy = pos.y;
    pos = carrySince(pos, run, t - fr.x, true) + vec3f(0.0, 0.05 * run, 0.0);
    let ko = keepOutAt(pos, hy);
    pos = ko.xyz;
    show = ko.w;
    size *= take * step(prog, 1.0) * step(g.fire.w, 0.5);
    let fl = airAt(pos) + g.wind.xy * 0.05;
    let v3 = normalize(vec3f(fl.x, 0.0, fl.y));
    let sd = vec2f(dot(v3, g.camRight.xyz), dot(v3, g.camUp.xyz));
    axis = normalize(sd + vec2f(0.0001, 0.0));
    seg = v3 / max(length(sd), 0.35);
    thin = 0.4;
  } else if (i1.x > 8.5) {
    // A petal (or a leaf) knocked down by the rain: it comes down as the fallen count passes its number, then lies
    // where it fell, stuck to the wet stone. On standing water it floats: it drifts with the wind and circles slowly.
    let mine = hash11(i1.y * 4.1);
    let down = clamp((lit - mine) / 0.03, 0.0, 1.0);
    let fl = smoothstep(0.0, 0.03, poolDeep(pos.xz));
    let a = t * 0.33 + i1.y * 40.0;
    pos += vec3f(cos(a), 0.0, sin(a)) * 0.07 * fl + vec3f(g.wind.x, 0.0, g.wind.y) * 0.06 * sin(t * 0.21 + i1.y * 9.0) * fl;
    pos += vec3f(sin(down * 9.0 + i1.y * 20.0) * 0.25, 1.6, cos(down * 7.0 + i1.y * 13.0) * 0.25) * (1.0 - down) * (1.0 - down);
    // (On its way down it comes to rest on what it meets; where it lies was chosen clear of everything.)
    if (down < 1.0) { pos = keepOut(pos).xyz; }
    size *= step(0.001, down);
    flat = 1.0;
    prog = i1.y * 40.0 + t * 0.2 * fl;
  } else if (i1.x > 6.5) {
    // A drip (7) and the splash where it lands (8). A drip hangs, lets go, falls i1.w metres and is gone. One let
    // go by a leaf (i2.w 1 and up: 1 plus how open the leaf is) goes when that leaf dumps its water, on the leaf's
    // own clock; one off an edge gathers and goes on its own.
    var since = 0.0;
    var on = lit;
    if (i2.w > 0.5) {
      let ld = leafLoad(i1.y, i2.w - 1.0);
      since = ld.z;
      on = ld.w;
    } else {
      let u = fract(t * (0.35 + 0.3 * hash11(i1.y * 5.0)) + i1.y * 9.0);
      since = (u - 0.45) * 1.6;
      on = lit * smoothstep(0.0, 0.4, u);
    }
    let fall = 4.9 * max(since, 0.0) * max(since, 0.0);
    if (i1.x > 7.5) {
      prog = (since - sqrt(i1.w / 4.9)) / 0.32;
      size *= on * step(0.0, prog) * step(prog, 1.0);
    } else {
      pos.y -= min(fall, i1.w);
      size *= on * step(fall, i1.w);
      flap = 0.5;
    }
  } else if (i1.x > 5.5) {
    // A leaf torn loose when a gust front reaches its branch: it rides the wind down and is gone. A seed (i2.w under
    // 1, light) is lifted instead and carried off high. Not every front takes every one: a harder wind takes more.
    let fr = frontAt(pos);
    let s = fr.x - 1.1 * hash11(i1.y * 5.3);
    let take = step(hash11(fr.y * 1.9 + i1.y * 23.0), clamp(g.wind.z * 0.75, 0.0, 1.0));
    let go = step(s, 3.2) * step(0.05, s) * take;
    let k = clamp(i2.w, 0.0, 1.0);
    let drop = (-0.5 * s * s - 0.3 * s) * k + (0.45 * s - 0.06 * s * s) * (1.0 - k);
    // (Carried along one streamline, at one height the whole flight (half its drop at the flight's middle, s 1.6), and
    // lifted or dropped after. Carried from half its drop so far, its start slid each frame onto a new streamline, and
    // where the air parts round a post the next one ran down the post's other side: a seed jumped 0.45 m a frame.)
    let ride = 0.5 * (-1.76 * k + 0.5664 * (1.0 - k));
    let run = carrySince(pos + vec3f(0.0, ride, 0.0), clamp(s, 0.0, 3.2) * 2.4, t - max(s, 0.0), true);
    let hy = pos.y + ride;
    // (Its flutter, 25 cm either way off its streamline, dies within 87 cm of a tall thing's footprint, where it
    // would take it in: put out again by keepOut, round a corner of the cabinets or the terminal, a torn leaf popped
    // 8 art px in a frame, 4 a second. Over 30 cm a seed at 6 m/s lost its flutter in three frames and popped too.)
    let room = smoothstep(AIR_GAP, AIR_GAP + 0.8, tallFoot(run.xz).x);
    pos = vec3f(run.x, pos.y + drop, run.z) + vec3f(sin(s * 5.0 + i1.y * 20.0) * 0.25 * room, 0.2 * sin(s * 7.0 + i1.y * 9.0), cos(s * 4.0 + i1.y * 13.0) * 0.25 * room);
    let ko = keepOutAt(pos, hy);
    pos = ko.xyz;
    show = ko.w;
    flap = 0.3 + 0.7 * abs(sin(s * 9.0 + i1.y * 31.0));
    size *= go * (1.0 - s / 3.2);
  } else if (i1.x > 4.5) {
    // A butterfly: loops about its place, wings beating; round what stands, never into it.
    let a = t * 0.5 + i1.y * 40.0;
    pos += vec3f(sin(a * 1.3) * 1.3 + sin(a * 3.1) * 0.3, sin(a * 2.3) * 0.35 + 0.1 * sin(t * 6.0 + i1.y * 9.0), cos(a * 0.9) * 1.1 + cos(a * 2.7) * 0.3) * i2.w;
    let ko = keepOut(pos);
    pos = ko.xyz;
    show = ko.w;
    // (The fox's butterfly flies on the CPU, strength 0: its phase is then its heading, and its beat its own.)
    let led = i2.w == 0.0;
    flap = 0.25 + 0.75 * abs(sin(t * 11.0 + select(i1.y * 31.0, 9.6, led)));
    size *= max(lit, i1.w);
    // (Which way it flies, level: the loop's own heading, so it faces where it goes; cardV lays it along this.)
    let fly = vec2f(1.69 * cos(a * 1.3) + 0.93 * cos(a * 3.1), -0.99 * sin(a * 0.9) - 0.81 * sin(a * 2.7)) * sign(i2.w);
    seg = vec3f(select(normalize(fly + vec2f(0.0001, 0.0)), vec2f(cos(i1.y), sin(i1.y)), led), 0.0);
  }
  size *= show;
  // (Nothing that flies or falls crosses the quiet side.)
  if (flat < 0.5 && quietAt(pos) > 0.5) { size = 0.0; }
  c.pos = pos;
  c.size = size;
  c.prog = prog;
  c.lit = lit;
  c.flap = flap;
  c.flat = flat;
  c.axis = axis;
  c.thin = thin;
  c.seg = seg;
  return c;
}
@vertex fn cardV(v: CIn) -> COut {
  var o: COut;
  let c = carried(v.i0, v.i1, v.i2);
  let pos = c.pos;
  let size = c.size;
  // A card faces the eye. In the mirror image the eye is the one under the water looking up: the card faces that
  // one, and so comes out upside down, as a mirrored flame should.
  var upv = g.camUp.xyz;
  var fw = g.camFwd.xyz;
  if (g.fire.w > 0.5) { upv = vec3f(-upv.x, upv.y, -upv.z); fw = vec3f(fw.x, -fw.y, fw.z); }
  var w = pos + g.camRight.xyz * v.corner.x * size * c.flap + upv * (v.corner.y + select(0.0, 0.86, v.i1.x < 0.5)) * size;
  // Where the fragment is in the world: the card's own plane, but a wind line's point on its run through the air
  // (its depth along it; cardF leaves out what is inside a solid).
  var wp = w;
  if (c.thin < 0.99) {
    // (Laid along the flow across the picture, its curl on the upper side.)
    let across = select(vec2f(c.axis.y, -c.axis.x), vec2f(-c.axis.y, c.axis.x), c.axis.x >= 0.0);
    let q = c.axis * v.corner.x + across * v.corner.y * c.thin;
    w = pos + (g.camRight.xyz * q.x + upv * q.y) * size;
    wp = pos + c.seg * v.corner.x * size;
  }
  if (v.i1.x > 4.5 && v.i1.x < 5.5) {
    // A butterfly flies head first: its body lies level along its heading (uv.y, the head at +1), its wings out to
    // either side (uv.x), and each beat folds them up over its back.
    let head = vec3f(c.seg.x, 0.0, c.seg.y);
    let side = vec3f(-c.seg.y, 0.0, c.seg.x);
    let lift = sqrt(max(1.0 - c.flap * c.flap, 0.0));
    w = pos + (side * v.corner.x * c.flap + vec3f(0.0, 1.0, 0.0) * abs(v.corner.x) * lift + head * v.corner.y) * size;
    wp = w;
  }
  if (c.flat > 0.5) {
    // (Lying on the ground, turned its own way.)
    let ca = cos(c.prog); let sa = sin(c.prog);
    w = pos + (vec3f(ca, 0.0, sa) * v.corner.x + vec3f(-sa, 0.0, ca) * v.corner.y * 0.62) * size;
    wp = w;
  }
  o.clip = clipOf(w - fw * select(0.0, 0.25, v.i1.x < 0.5));
  o.wp = wp;
  o.dep = select(o.clip.z / o.clip.w, clipOf(wp).z, c.thin < 0.99);
  o.uv = v.corner;
  // (A splash carries how far through it is, and whether it is on water: slot 20.)
  o.k = vec4f(v.i1.x, c.prog, c.lit, select(select(v.i1.w, f32(u32(v.i1.z) == 20u), v.i1.x > 7.5), v.i1.w + 10.0 * v.i2.w, v.i1.x < 0.5));
  // (A wind line carries its own shape's number and its size, to draw its stroke an art pixel wide.)
  if (c.thin < 0.99) { o.k = vec4f(v.i1.x, c.prog, hash11(v.i1.y * 3.1), size); }
  o.col = v.i2;
  if (v.i1.x > 12.5) {
    // A worm (birds.ts wormCards): a stroke from its tail (the card's place, at its burrow) along its run (the
    // colour) to its head. The card is laid along the run as the picture shows it, as long as it and as wide as the worm
    // (i1.w, at least an art pixel and a half) with a pixel's margin, and drawn a little toward the eye (it lies on the
    // ground). k: the kind, its own phase, the card's half length and half width; col: its length across the picture,
    // its width, how loose it lies (1 crawling on the ground, 0 taut in a beak).
    let run = v.i2.xyz;
    let a = vec2f(dot(run, g.camRight.xyz), dot(run, upv));
    let len = max(length(a), 1e-5);
    let ax = a / len;
    let px = g.camRight.w;
    let wid = max(v.i1.w, 1.5 * px);
    let hw = 0.5 * wid + px;
    let hl = 0.5 * len + hw;
    let q = (ax * v.corner.x * hl + vec2f(-ax.y, ax.x) * v.corner.y * hw) * step(1e-6, size);
    let mid = pos + run * 0.5;
    w = mid + g.camRight.xyz * q.x + upv * q.y;
    o.clip = clipOf(w - fw * 0.06);
    o.wp = w;
    o.dep = o.clip.z / o.clip.w;
    o.k = vec4f(v.i1.x, v.i1.y, hl, hw);
    o.col = vec4f(len, wid, v.i2.w, 0.0);
  }
  return o;
}

// A wind line's middle at s (0 its tail, 1 its head), in the card's units (x along the wind, -1..1; y up the
// picture): a long shallow sag, then, on most, a curl that tightens as it turns back over itself. shape, 0..1,
// makes each its own.
fn windLine(s: f32, shape: f32) -> vec2f {
  let bend = 0.06 + 0.1 * shape;
  if (s < 0.7) { let v = s / 0.7; return vec2f(-1.0 + 1.6 * v, -bend * sin(3.14159 * v)); }
  let v = (s - 0.7) / 0.3;
  let r = (0.13 + 0.07 * shape) * (1.0 - 0.5 * v);
  let a = -1.5708 + v * (3.6 + 1.6 * shape);
  return vec2f(0.6, 0.13 + 0.07 * shape) + r * vec2f(cos(a), sin(a));
}
// A claw: a tapered arc, round at its root and sharp at its tip. The distance to it.
fn claw(p: vec2f, c: vec2f, r: f32, a0: f32, sweep: f32, w0: f32) -> f32 {
  let q = p - c;
  let sg = sign(sweep);
  let span = abs(sweep);
  var a = (atan2(q.y, q.x) - a0) * sg;
  let slack = (6.2831853 - span) * 0.5;
  a = a - 6.2831853 * floor((a + slack) / 6.2831853);
  let tc = clamp(a / span, 0.0, 1.0);
  let ang = a0 + sweep * tc;
  let on = c + r * vec2f(cos(ang), sin(ang));
  return length(p - on) - w0 * pow(1.0 - tc, 0.75);
}
// One flame, drawn the way a woodblock print draws fire: hooked tongues round a body. uv in -1..1, root at the bottom.
fn flame(uv: vec2f, phase: f32, big: f32) -> f32 {
  let t = g.sunDir.w;
  // The whole flame leans and licks: more the higher up it is.
  let hgt = uv.y * 0.5 + 0.5;
  let p = vec2f(uv.x + (sin(t * 9.0 + uv.y * 4.0 + phase * 20.0) * 0.1 + sin(t * 5.3 + phase * 9.0) * 0.08) * hgt, uv.y * (1.0 + 0.1 * sin(t * 11.0 + phase * 13.0)) + 0.06 * sin(t * 7.0 + phase * 5.0) * hgt);
  let f1 = sin(t * 6.1 + phase * 6.0) * 2.2;
  let f2 = sin(t * 8.3 + phase * 11.0) * 2.2;
  let f3 = sin(t * 4.9 + phase * 3.0) * 2.2;
  // The body: a fat drop.
  var d = length((p - vec2f(0.0, -0.42)) * vec2f(1.0, 0.9)) - 0.5;
  // The great tongue: up the middle, hooking to the right like a breaking crest.
  d = min(d, claw(p, vec2f(0.5 + 0.04 * f1, -0.3), 0.62, 3.14159, -1.9 - 0.12 * f1, 0.34));
  // Left tongues hook left, the right one hooks right, each on its own beat.
  d = min(d, claw(p, vec2f(-0.78, -0.42 + 0.03 * f2), 0.5, 0.0, 1.75 + 0.14 * f2, 0.27));
  d = min(d, claw(p, vec2f(-0.3, -0.1), 0.42 + 0.03 * f3, 0.2, 1.6 + 0.16 * f3, 0.2));
  d = min(d, claw(p, vec2f(0.86, -0.55), 0.52, 3.14159, -1.35 - 0.16 * f2, 0.24));
  if (big > 0.5) {
    d = min(d, claw(p, vec2f(0.12, 0.3 + 0.03 * f3), 0.3, 3.3, -2.3 - 0.2 * f3, 0.15));
    d = min(d, claw(p, vec2f(-0.62, 0.02), 0.26, 6.0, 2.2 + 0.2 * f1, 0.12));
  }
  return d;
}

// A card drawn at its own depth: a wind line's each point at its place along its run through the air, and nothing of
// it where that point is inside a solid (so it goes behind what it passes behind, and never shows through).
@fragment fn cardF(i: COut) -> CFOut {
  if (i.k.x > 9.5 && i.k.x < 10.5 && insideAir(i.wp, 0.0)) { discard; }
  let s = cardShade(i);
  return CFOut(s.col, s.mark, i.dep);
}
fn cardShade(i: COut) -> FOut {
  var o: FOut;
  let kind = i.k.x;
  let t = g.sunDir.w;
  if (kind < 0.5) {
    // k.w: 1 a small flame, 2 a big one; plus ten times its place in a layered fire (0 the dark one behind, 1 the
    // body, 2 the bright heart in front).
    let tier = floor(i.k.w / 10.0 + 0.5);
    let big = i.k.w - tier * 10.0 - 1.0;
    let d = flame(i.uv, i.k.y, big);
    if (d > 0.0) { discard; }
    let ink = vec3f(0.114, 0.102, 0.086);
    let verm = vec3f(0.84, 0.25, 0.11);
    let ember = vec3f(0.93, 0.48, 0.17);
    let yel = vec3f(0.965, 0.77, 0.35);
    // Bands cut inward from the edge, the inner ones pulled down toward the root, as nested tongues.
    let pull = (i.uv.y + 1.0) * 0.5;
    let deep = vec3f(0.52, 0.12, 0.1);
    let cream = vec3f(0.99, 0.93, 0.72);
    var c0 = verm; var c1 = ember; var c2 = yel;
    if (tier < 0.5) { c0 = deep; c1 = verm; c2 = verm; }
    if (tier > 1.5) { c0 = ember; c1 = yel; c2 = cream; }
    var c = c0;
    // A plain flame: hotter toward its foot, in flat steps, no round core.
    let lick = 0.05 * sin(t * 10.0 + i.uv.x * 9.0 + i.k.y * 30.0);
    let in1 = step(d + 0.1 + 0.12 * pull + lick, 0.0);
    let in2 = step(d + 0.2 + 0.5 * pull + lick, 0.0) * step(i.uv.y, 0.15);
    c = mix(c, c1, in1);
    c = mix(c, c2, in2);
    // (The bright heart of a layered flame is above white: its foot most.)
    let heat = select(0.0, 0.12 * in1 + 0.33 * in2, tier > 1.5);
    // Only the body is drawn with a line round it: the flames behind and in front are loose colour.
    let w = select(0.0, 0.035, tier > 0.5 && tier < 1.5);
    c = mix(c, ink, step(-w, d) * step(0.001, w));
    o.col = vec4f(c, hot(heat));
    o.mark = vec4f(0.5, 0.5, 1.0, 0.0);
    return o;
  }
  let r = length(i.uv);
  // The light a mark drawn on the air is seen by: pale in the day, faint at night, warm near the fire.
  let seen = clamp(dot(g.skyCol.rgb, vec3f(1.03)) * 1.5 + 0.2, 0.25, 1.0);
  if (kind > 12.5) {
    // A worm: pink-brown, its saddle (the clitellum) a little paler two thirds of the way to its head, a few art
    // pixels long and one or two wide. Loose on the ground it crawls: a wave of narrowing and swelling runs back along
    // it (peristalsis) and its body sways a little; taut in a beak it is drawn straight and thin. Both ends taper.
    let len = i.col.x;
    let wid = i.col.y;
    let loose = i.col.z;
    let px = g.camRight.w;
    let s = (i.uv.x * i.k.z + 0.5 * len) / len;
    if (s < 0.0 || s > 1.0) { discard; }
    let y = i.uv.y * i.k.w;
    let ph = i.k.y * 6.2831853;
    let mid = loose * 0.35 * wid * sin(s * 9.0 - t * 2.3 + ph) * smoothstep(0.0, 0.3, s);
    let pulse = 1.0 + 0.3 * loose * sin(s * 18.0 + t * 5.0 + ph);
    let taper = mix(0.45, 1.0, smoothstep(0.0, 0.15, s) * smoothstep(1.0, 0.8, s));
    let half = max(0.5 * wid * taper * pulse * mix(0.8, 1.0, loose), 0.5 * px);
    let off = abs(y - mid);
    if (off > half) { discard; }
    let saddle = smoothstep(0.6, 0.63, s) * smoothstep(0.73, 0.7, s);
    var c = mix(vec3f(0.62, 0.36, 0.33), vec3f(0.78, 0.5, 0.45), saddle);
    // (Rounder in the middle: the lit side a touch paler, the far edge a touch darker.)
    c *= 0.86 + 0.14 * (1.0 - off / half);
    o.col = vec4f(c * seen, 1.0);
    o.mark = vec4f(0.5, 0.5, 0.0, 0.0);
    return o;
  }
  if (kind > 11.5) {
    // A night visitor's eye: a round point of the light it throws back, flat, no line round it, never above white.
    if (r > 1.0) { discard; }
    o.col = vec4f(i.col.rgb, 1.0);
    o.mark = vec4f(0.5, 0.5, 0.0, 0.0);
    return o;
  }
  if (kind > 10.5) {
    // A grain of dust.
    if (r > 0.75) { discard; }
    o.col = vec4f(i.col.rgb * seen, 1.0);
    o.mark = vec4f(0.5, 0.5, 0.0, 0.0);
    return o;
  }
  if (kind > 9.5) {
    // A wind line, an art pixel wide, thicker in its middle: drawn on from the tail to the head, then rubbed out
    // from the tail, as a hand would draw it. (A third of them are a plain sweep with no curl.)
    let shape = i.k.z;
    let px = g.camRight.w / max(i.k.w, 0.0001);
    let p = vec2f(i.uv.x, i.uv.y * 0.4);
    let end = select(1.0, 0.7, shape < 0.33);
    let head = clamp(i.k.y * 1.6, 0.0, 1.0) * end;
    let tail = clamp(i.k.y * 1.6 - 0.65, 0.0, 1.0) * end;
    if (head - tail < 0.02) { discard; }
    var d = 1000.0;
    var a = windLine(tail, shape);
    for (var j = 1; j <= 18; j++) {
      let f = f32(j) / 18.0;
      let b = windLine(mix(tail, head, f), shape);
      let ab = b - a;
      let h = clamp(dot(p - a, ab) / max(dot(ab, ab), 1e-6), 0.0, 1.0);
      let w = px * (0.35 + 0.55 * sin(3.14159 * (f32(j) - 0.5) / 18.0));
      d = min(d, length(p - a - ab * h) - w);
      a = b;
    }
    if (d > 0.0) { discard; }
    o.col = vec4f(i.col.rgb * seen, 1.0);
    // (Marked as neither soft nor solid, so compose draws no ink round it: a stroke an art pixel wide would be all
    // outline.)
    o.mark = vec4f(0.5, 0.5, 0.0, 0.0);
    return o;
  }
  if (kind > 8.5) {
    if (r > 1.0) { discard; }
    o.col = vec4f(i.col.rgb, 1.0);
    o.mark = vec4f(0.5, 0.5, 1.0, 0.0);
    return o;
  }
  if (kind > 7.5) {
    let a = i.k.y;
    if (i.k.w > 0.5) {
      // On water: a ring that widens.
      if (abs(length(i.uv * vec2f(1.0, 2.0)) - a * 0.9) > 0.15) { discard; }
    } else {
      // On something hard: a crown. One drop straight up, two thrown out to the sides, and down again.
      let h = 4.0 * a * (1.0 - a);
      let side = length(vec2f(abs(i.uv.x), i.uv.y) - vec2f(a * 0.8, h * 0.7 - 0.6));
      let mid = length(i.uv - vec2f(0.0, h - 0.6));
      if (min(side, mid) > 0.22) { discard; }
    }
    o.col = vec4f(i.col.rgb, 1.0);
    o.mark = vec4f(0.5, 0.5, 1.0, 0.0);
    return o;
  }
  if (kind > 6.5) {
    o.col = vec4f(i.col.rgb, 1.0);
    o.mark = vec4f(0.5, 0.5, 1.0, 0.0);
    return o;
  }
  if (kind > 5.5) {
    if (abs(i.uv.x) * 1.7 + abs(i.uv.y) > 0.9) { discard; }
    o.col = vec4f(i.col.rgb, 1.0);
    o.mark = vec4f(0.5, 0.5, 1.0, 0.0);
    return o;
  }
  if (kind > 4.5) {
    // A butterfly: two wings and a dark body between them.
    let q = vec2f(abs(i.uv.x) - 0.5, i.uv.y - 0.25 * abs(i.uv.x));
    if (length(q) > 0.5) { discard; }
    o.col = vec4f(mix(i.col.rgb, vec3f(0.12, 0.11, 0.16), step(abs(i.uv.x), 0.16)), 1.0);
    o.mark = vec4f(0.5, 0.5, 1.0, 0.0);
    return o;
  }
  if (kind > 3.5 && kind < 4.5 && i.col.a > 0.5) {
    // The splice's fizz (story.ts, sky.ts Weather.fizz): a blue-white point, white through its middle and the middle
    // well above white, for the few hundredths of a second each lives; its strength, 0.5..1, says how hot.
    if (r > 0.62) { discard; }
    let pale = step(r, 0.24);
    o.col = vec4f(mix(i.col.rgb, vec3f(0.95, 0.98, 1.0), pale), hot(pale * (i.col.a - 0.1)));
    o.mark = vec4f(0.5, 0.5, 1.0, 0.0);
    return o;
  }
  if (kind < 1.5 || kind > 2.5) {
    if (r > 0.62) { discard; }
    let core = step(r, 0.34);
    if (kind > 3.5 && i.col.b > i.col.r + 0.15) {
      // A cold spark (blue: the firebox's igniter, and its gas's first lick of flame): its colour, a small middle
      // white and a little above it.
      let pale = step(r, 0.2);
      o.col = vec4f(mix(i.col.rgb, vec3f(0.92, 0.96, 1.0), pale), hot(0.3 * pale));
      o.mark = vec4f(0.5, 0.5, 1.0, 0.0);
      return o;
    }
    if (kind > 2.5) {
      // An ember: pale and above white as it leaves the fire, then orange, then a red that is going out.
      let u = i.k.y;
      var c = vec3f(0.9843, 0.898, 0.6039);
      var heat = 0.55;
      if (u > 0.22) { c = vec3f(0.9647, 0.6471, 0.2275); heat = 0.25; }
      if (u > 0.5) { c = vec3f(0.9333, 0.4784, 0.1686); heat = 0.06; }
      if (u > 0.72) { c = vec3f(0.702, 0.1961, 0.1137); heat = 0.0; }
      o.col = vec4f(c, hot(heat));
      o.mark = vec4f(0.5, 0.5, 1.0, 0.0);
      return o;
    }
    // (A spark's middle is above white; a firefly's is not: it is cold light.)
    o.col = vec4f(mix(i.col.rgb, vec3f(1.0, 0.93, 0.7), core), hot(0.3 * core * step(i.col.b + 0.25, i.col.r)));
    o.mark = vec4f(0.5, 0.5, 1.0, 0.0);
    return o;
  }
  // Steam: a small pale puff.
  if (r > 0.6) { discard; }
  o.col = vec4f(i.col.rgb, 1.0);
  o.mark = vec4f(0.5, 0.5, 1.0, 0.0);
  return o;
}
`;

const FULL = /* wgsl */ `
struct FV { @builtin(position) pos: vec4f, @location(0) uv: vec2f };
@vertex fn fullV(@builtin(vertex_index) i: u32) -> FV {
  var o: FV;
  let p = vec2f(f32((i << 1u) & 2u), f32(i & 2u));
  o.pos = vec4f(p * 2.0 - 1.0, 0.0, 1.0);
  o.uv = vec2f(p.x, 1.0 - p.y);
  return o;
}
`;

/**
 * The palette every pixel of the picture is drawn from: ramps that shift hue as they darken (greens to teal, rust to
 * plum, iron to indigo), the beige of old computer plastic, and the fire.
 */
export const PALETTE = [
	'#14121a', '#1f1d2b', '#2a2a3a',
	'#16302b', '#1f4634', '#2d5e3a', '#3f7a3f', '#5c9440', '#82ad45', '#a9c452', '#d3dc7a',
	'#23474a', '#356860', '#4f8a6c', '#7bb08a', '#a9d0a4',
	'#2f1e22', '#4a2a26', '#6b3a2a', '#8f4f2b', '#b56b32', '#d48a45',
	'#232838', '#343c4f', '#4a566b', '#66758a', '#8a99a8', '#b3bfc4',
	'#4c4a4a', '#6e6a62', '#8f8a7c', '#b1ab97', '#d0c9b0',
	'#7d6e58', '#a8977a', '#c9b994', '#e2d6b3', '#f3ecd2',
	'#7a1f1a', '#b3321d', '#d6401c', '#ee7a2b', '#f6a53a', '#f6c55a', '#fbe59a', '#fff6d8',
	'#1b3a34', '#2f7d5c', '#6fe0a0',
	'#2b4a6b', '#4f7fa3', '#8fc0d0',
	'#c85a8a', '#e8d94a', '#e9e4f0',
	'#5a5a28', '#7a7a2c', '#a39234', '#c9ab45',
	'#3a2a40', '#5a3a4a',
];
/**
 * The colours a bird's pixels may take (of `PALETTE`): the darks, rust to its brightest orange and the fire's reds (a
 * robin's breast and back), the warm greys, the sand and the iron greys (a tit's). Not the greens, yellows, olives,
 * pinks or plums: a bird's browns lit dimly lie between those and its own, and quantised to the whole palette a bird in
 * flight, its light changing a little each frame, came out yellow-green one frame and pink the next.
 * (scripts/hero-bird-check.ts --render holds every bird pixel to these.)
 */
export const BIRD_PALETTE = [
	'#14121a', '#1f1d2b', '#2a2a3a',
	'#2f1e22', '#4a2a26', '#6b3a2a', '#8f4f2b', '#b56b32', '#d48a45',
	'#232838', '#343c4f', '#4a566b', '#66758a', '#8a99a8', '#b3bfc4',
	'#4c4a4a', '#6e6a62', '#8f8a7c', '#b1ab97', '#d0c9b0',
	'#7d6e58', '#a8977a', '#c9b994', '#e2d6b3', '#f3ecd2',
	'#7a1f1a', '#b3321d', '#d6401c', '#ee7a2b', '#f6a53a',
];
const wgslOf = (h: string) => {
	const n = parseInt(h.slice(1), 16);
	return `vec3f(${((n >> 16) / 255).toFixed(4)}, ${(((n >> 8) & 255) / 255).toFixed(4)}, ${((n & 255) / 255).toFixed(4)})`;
};
const palWgsl = PALETTE.map((h) => {
	const n = parseInt(h.slice(1), 16);
	return `vec3f(${((n >> 16) / 255).toFixed(4)}, ${(((n >> 8) & 255) / 255).toFixed(4)}, ${((n & 255) / 255).toFixed(4)})`;
}).join(', ');

/**
 * Turns the drawn scene into pixel art, one art pixel at a time: an outline where a thing ends against something
 * behind it or meets another part, a highlight on lit creases, haze with distance, then the nearest palette colour
 * after a 4x4 ordered dither.
 */
export const COMPOSE = /* wgsl */ `
${COMMON}
${FULL}
@group(1) @binding(0) var colT: texture_2d<f32>;
@group(1) @binding(1) var markT: texture_2d<f32>;
@group(1) @binding(2) var depthT: texture_depth_2d;
// The scene as standing water mirrors it (alpha 0 where it mirrors the open sky).
@group(1) @binding(3) var mirT: texture_2d<f32>;
// The thing under the pointer drawn alone (the selection pass): 1 where any of it is, in front of things or not.
@group(1) @binding(4) var selT: texture_2d<f32>;

const NPAL = ${PALETTE.length};
const PAL = array<vec3f, NPAL>(${palWgsl});
const NBPAL = ${BIRD_PALETTE.length};
const BPAL = array<vec3f, NBPAL>(${BIRD_PALETTE.map(wgslOf).join(', ')});
const BAYER = array<f32, 16>(0.0, 8.0, 2.0, 10.0, 12.0, 4.0, 14.0, 6.0, 3.0, 11.0, 1.0, 9.0, 15.0, 7.0, 13.0, 5.0);

fn dAt(p: vec2i) -> f32 { return textureLoad(depthT, p, 0); }
fn nearestPal(c: vec3f) -> vec3f {
  var pal = PAL;
  var best = pal[0];
  var bd = 1e9;
  for (var k = 0; k < NPAL; k++) {
    let e = (pal[k] - c) * vec3f(0.55, 0.77, 0.4);
    // Lightness counts for more than hue: a ramp should step in value first.
    let l = dot(pal[k] - c, vec3f(0.299, 0.587, 0.114));
    let dd = dot(e, e) + l * l * 1.4;
    if (dd < bd) { bd = dd; best = pal[k]; }
  }
  return best;
}
// The same, from the birds' colours alone (BIRD_PALETTE).
fn nearestBird(c: vec3f) -> vec3f {
  var pal = BPAL;
  var best = pal[0];
  var bd = 1e9;
  for (var k = 0; k < NBPAL; k++) {
    let e = (pal[k] - c) * vec3f(0.55, 0.77, 0.4);
    // Lightness counts for more than hue: a ramp should step in value first.
    let l = dot(pal[k] - c, vec3f(0.299, 0.587, 0.114));
    let dd = dot(e, e) + l * l * 1.4;
    if (dd < bd) { bd = dd; best = pal[k]; }
  }
  return best;
}

// Where in the world an art pixel's surface is: the camera is orthographic, so it is the pixel's place on the picture
// plane pushed back by its depth.
fn worldAt(px: vec2i, size: vec2i, zc: f32) -> vec3f {
  let s = (vec2f(px) + 0.5 - vec2f(size) * 0.5) * g.camRight.w;
  return g.camPos.xyz + g.camRight.xyz * s.x - g.camUp.xyz * s.y + g.camFwd.xyz * zc;
}
// What disturbs standing water at a place: rings where raindrops fall (as many as the rain gives) and where something
// has stepped in. xy: which way and how far it pushes the mirror image, in art pixels; z: the bright crest of a ring.
fn ripple(p: vec2f) -> vec4f {
  let t = g.sunDir.w;
  let hit = landing(vec3f(p.x, g.gndCol.w, p.y), 0);
  var push = hit.push;
  var crest = hit.ring;
  var speck = hit.speck - hit.dark;
  let mpp = g.camRight.w;
  let eyeH = -normalize(g.camFwd.xz);
  for (var k = 0; k < 6; k++) {
    let r = g.rings[k];
    let age = t - r.z;
    if (r.w <= 0.0 || age < 0.0 || age > 2.2) { continue; }
    let dv = p - r.xy;
    let dd = length(dv);
    let fade = r.w * (1.0 - age / 2.2);
    // A foot coming down in water throws it up on both sides: a few pixels out and up, then farther and gone.
    if (age < 0.2 && r.w > 0.3) {
      let sx = abs(round(dot(dv, g.camRight.xz) / mpp));
      let sy = round(dot(dv, eyeH) * g.camFwd.y / mpp);
      if (age < 0.09) { if ((sx == 2.0 && sy == 0.0) || (sx == 3.0 && sy == 1.0)) { speck = max(speck, r.w); } }
      else if ((sx == 4.0 && sy == 1.0) || (sx == 5.0 && sy == 0.0) || (sx == 3.0 && sy == 2.0)) { speck = max(speck, r.w * 0.8); }
    }
    // Two rings, one after the other.
    for (var j = 0; j < 2; j++) {
      let rad = (age - f32(j) * 0.35) * 0.42;
      if (rad <= 0.0) { continue; }
      let band = (1.0 - smoothstep(0.0, 0.04, abs(dd - rad))) * fade;
      push += dv / max(dd, 0.01) * band * 3.0;
      crest = max(crest, step(abs(dd - rad), 0.014) * fade);
    }
  }
  // The picture plane's axes on the ground: right is (camRight.x, camRight.z); up the picture is away from the eye.
  let sx = dot(push, g.camRight.xz);
  let sy = -dot(push, normalize(g.camUp.xz));
  return vec4f(clamp(vec2f(sx, sy), vec2f(-3.0), vec2f(3.0)), crest, speck);
}
// A mark's outline id (1..127 a full line, 128..254 a thin one, 0 none) and its thing's WHO (mesh.ts; 0 nothing).
fn idOf(m: vec4f) -> f32 { return m.w - 256.0 * floor(m.w / 256.0); }
fn whoOf(m: vec4f) -> f32 { return floor(m.w / 256.0); }
const INK_SEL = vec3f(0.984, 0.949, 0.812);

const PAL_BOLT_CORE = vec3f(0.9137, 0.8941, 0.9412);  // #e9e4f0
const PAL_BOLT_HALO = vec3f(0.5608, 0.7529, 0.8157);  // #8fc0d0
const PAL_BOLT_DEEP = vec3f(0.3098, 0.4980, 0.6392);  // #4f7fa3
// The bolt at an art pixel p (g.hoverR: its brightness, shape and place across; g.sunCol.w: how near, its size): it
// comes down from above the top of the picture into the far wood in jagged steps, a few branches leaving it and
// stepping down and out. x: how far p is from the nearest of it, art pixels; y: how thick the part there is (1 the
// channel, less for a branch, less down it); z: 0 past the channel's foot, where it goes into the wood.
fn boltAt(p: vec2f, size: vec2f) -> vec3f {
  let seed = g.hoverR.y * 113.0;
  let nf = g.sunCol.w;
  let len = size.y * mix(0.17, 0.3, nf);
  let x0 = g.hoverR.z * size.x;
  if (p.y > len + 4.0 || abs(p.x - x0) > len * 0.9) { return vec3f(99.0, 1.0, 0.0); }
  let seg = len / 12.0;
  let lean = (hash11(seed + 0.5) - 0.5) * 0.5;
  var a = vec2f(x0, -3.0);
  var best = 99.0;
  var thick = 1.0;
  var bk = array<i32, 3>(2 + i32(hash11(seed + 1.1) * 3.0), 5 + i32(hash11(seed + 2.2) * 3.0), 8 + i32(hash11(seed + 3.3) * 2.0));
  for (var i = 0; i < 12; i++) {
    let fi = f32(i);
    let b = a + vec2f((hash11(seed + fi * 7.13) - 0.5 + lean) * seg * 1.5, seg * (0.75 + 0.5 * hash11(seed + fi * 3.71)));
    let d = segDist(p, a, b);
    let th = mix(1.0, 0.7, fi / 12.0);
    if (d / th < best / thick) { best = d; thick = th; }
    // A branch from this node: down and out to one side, in shorter steps, thinner and dimmer as it goes.
    for (var k = 0; k < 3; k++) {
      if (bk[k] != i) { continue; }
      let side = select(-1.0, 1.0, hash11(seed + f32(k) * 5.9 + fi) > 0.5);
      var q = b;
      for (var j = 0; j < 5; j++) {
        let fj = f32(j);
        let back = select(1.0, -0.7, hash11(seed + fi * 3.3 + fj * 8.9) < 0.3);
        let r = q + vec2f(side * back * seg * (0.25 + 0.55 * hash11(seed + fi * 1.9 + fj * 4.3)), seg * (0.3 + 0.45 * hash11(seed + fi * 2.7 + fj * 6.1)));
        let dq = segDist(p, q, r);
        let tq = 0.62 - 0.08 * fj;
        if (dq / tq < best / thick) { best = dq; thick = tq; }
        q = r;
      }
    }
    a = b;
  }
  // (Into the wood: the last steps sink into the dark between the trunks.)
  return vec3f(best, thick, smoothstep(a.y + 2.0, a.y - seg * 1.5, p.y));
}
fn segDist(p: vec2f, a: vec2f, b: vec2f) -> f32 {
  let ab = b - a;
  let t = clamp(dot(p - a, ab) / dot(ab, ab), 0.0, 1.0);
  return length(p - a - ab * t);
}
@fragment fn composeF(i: FV) -> @location(0) vec4f {
  let size = vec2i(textureDimensions(colT));
  let p0 = clamp(vec2i(i.pos.xy), vec2i(0), size - 1);
  let t = g.sunDir.w;
  // Heat above the firebox: the picture there wobbles sideways by a pixel, in bands that climb.
  let fc = g.viewProj * vec4f(g.fire.xyz, 1.0);
  let fpx = (fc.xy * vec2f(0.5, -0.5) + 0.5) * vec2f(size);
  let rel = (vec2f(p0) - fpx) * g.camRight.w;
  let heat = litOf(0u) * smoothstep(0.75, 0.2, abs(rel.x)) * smoothstep(0.3, -0.3, rel.y) * smoothstep(-2.6, -1.2, rel.y);
  let wob = i32(round(sin(rel.y * 9.0 + t * 7.0) * sin(rel.y * 3.3 - t * 4.0) * 1.6 * clamp(heat, 0.0, 1.0)));
  let px = clamp(p0 + vec2i(wob, 0), vec2i(0), size - 1);
  let c = textureLoad(colT, px, 0);
  let m = textureLoad(markT, px, 0);
  let d = dAt(px);
  let range = g.camFwd.w * 2.0;
  let n = m.xy * 2.0 - 1.0;
  let soft = m.z > 0.5;
  let id = idOf(m);
  var line = 0.0;
  var hi = 0.0;
  let sunV = vec2f(dot(g.sunDir.xyz, g.camRight.xyz), dot(g.sunDir.xyz, g.camUp.xyz));
  let offs = array<vec2i, 4>(vec2i(1, 0), vec2i(-1, 0), vec2i(0, 1), vec2i(0, -1));
  for (var k = 0; k < 4; k++) {
    let q = clamp(px + offs[k], vec2i(0), size - 1);
    let mq = textureLoad(markT, q, 0);
    let far = (dAt(q) - d) * range;
    let idq = idOf(mq);
    if (soft) {
      if (far > 0.5) { line = max(line, 0.55); }
    } else if (id > 0.5) {
      let w = select(1.0, 0.6, id > 127.5);
      if (far > 0.14) { line = max(line, w); }
      // Where two parts meet, the line goes on the one in front, as the depth step's does, so it stays on one side
      // as a limb swings across the body (by which id is the larger it went on either side, and jumped, or doubled,
      // as the gap crossed 0.14). Only where they are level (they cross, or lie flat on one another) does the id say.
      else if (far > -0.14 && abs(idq - id) > 0.5 && mq.z < 0.5 && (far > 0.01 || (far > -0.01 && id > idq))) { line = max(line, w * 0.8); }
      else if (abs(idq - id) < 0.5) {
        let nq = mq.xy * 2.0 - 1.0;
        let dn = nq - n;
        if (dot(dn, dn) > 0.1 && dot(n - nq, sunV) > 0.0) { hi = 1.0; }
      }
    }
  }
  // (Engine.inkOff, for hero-shot --burst --ink: the picture without its lines, to tell the lines' own flicker.)
  if (g.hover.z > 0.5) { line = 0.0; hi = 0.0; }
  var rgb = c.rgb;
  rgb = mix(rgb, rgb * 1.18 + vec3f(0.035, 0.03, 0.01), hi * (1.0 - line));
  rgb = mix(rgb, rgb * vec3f(0.36, 0.34, 0.46), line);
  let zc = (d - 0.5) * range;
  let wp = worldAt(px, size, zc);
  let lightK = dot(g.skyCol.rgb, vec3f(1.03));
  var splash = 0.0;
  var crest = 0.0;
  // Standing water is a mirror: the mirror image was drawn with this same camera, so what the water at this pixel
  // throws back is the mirror image's pixel here, pushed a whole art pixel or two by the rings and the wind's chop.
  if (m.z > 0.2 && m.z < 0.5 && g.wx2.w > 0.001) {
    let k = clamp((m.z - 0.22) / 0.26, 0.0, 1.0);
    let rp = ripple(wp.xz);
    let chop = round(sin((wp.x + wp.z) * 11.0 + t * 1.3) * (0.3 + 1.3 * gustAt(wp) * g.wind.z));
    let q = clamp(px + vec2i(i32(round(rp.x) + chop), i32(round(rp.y))), vec2i(0), size - 1);
    let mr = textureLoad(mirT, q, 0);
    var refl = mix(skyInWater(wp.xz), mr.rgb, mr.a);
    // Water takes some of the light: its picture is darker and deeper in colour than the thing.
    let lum = dot(refl, vec3f(0.3, 0.59, 0.11));
    // (Not a fire or a lamp: what gives light of its own is as bright in the water as it is, or a low fire's image is mud.)
    let hot = smoothstep(0.25, 0.6, refl.r - refl.b) * mr.a;
    refl = max(vec3f(lum) + (refl - vec3f(lum)) * 1.25, vec3f(0.0)) * mix(0.86, 1.08, hot);
    // (A near stroke on the far side of the water is thrown back by all of it at once, broken by the rings.)
    refl += g.sunCol.rgb * pow(max(dot(reflect(g.camFwd.xyz, vec3f(0.0, 1.0, 0.0)), g.sunDir.xyz), 0.0), 5.0) * g.hdr.w * (0.8 - 0.6 * clamp(abs(rp.x) + abs(rp.y), 0.0, 1.0));
    rgb = mix(rgb, refl + g.skyCol.rgb * 0.1, k);
    rgb *= 1.0 - 0.45 * max(-rp.w, 0.0);
    splash = max(rp.w, 0.0);
    crest = rp.z * (0.4 + 0.6 * k);
  } else if (m.z > 0.04 && m.z <= 0.2 && g.wx2.w > 0.001) {
    // Wet stone: the same image, faint and smeared down the picture, only where it is bright.
    let wet = clamp((m.z - 0.06) / 0.12, 0.0, 1.0);
    // What gives light (the fire, a lamp) lies on the wet stone too, wider and softer: a warm halo round its image
    // in the pool.
    var blur = vec3f(0.0);
    var warm = vec3f(0.0);
    for (var k = 0; k < 7; k++) {
      let q = clamp(px + vec2i(((k * 5) % 7) - 3, k * 3 - 9), vec2i(0), size - 1);
      let mr = textureLoad(mirT, q, 0);
      blur += mr.rgb * mr.a;
      warm += mr.rgb * mr.a * smoothstep(0.25, 0.6, mr.r - mr.b);
    }
    blur = max(blur / 7.0 - vec3f(0.16), vec3f(0.0)) * 0.4 + warm / 7.0 * 0.3;
    rgb += blur * wet * g.wx2.w * (0.55 + 0.45 * step(0.45, vnoise(wp.xz * vec2f(31.0, 9.0))));
  }
  // The wood's floor is in deep shade: only the clearing is open to the sky.
  let glade = smoothstep(15.5, 6.0, length((wp.xz - vec2f(-1.6, 0.6)) * vec2f(0.82, 1.0)));
  let bright = max(max(rgb.r, rgb.g), rgb.b);
  rgb *= mix(0.58, 1.0, max(glade, smoothstep(0.7, 0.95, bright)));
  // Distance: what is far up the picture sinks into the dark between the trunks.
  let haze = clamp((zc - 3.0) / 15.0, 0.0, 0.55);
  rgb = mix(rgb, mix(vec3f(0.13, 0.3, 0.25) * lightK, g.skyCol.rgb * 0.8, 0.25), haze * (1.0 - 0.6 * max(bright - 0.75, 0.0) * 4.0));
  // The cloud lit from inside by a stroke (skyCol.w): its light lies on the far wood up the picture, unevenly, as
  // through gaps in the cloud, and most near the bolt when one is drawn. A far stroke is this alone: sheet lightning.
  let uv = (vec2f(px) + 0.5) / vec2f(size);
  if (g.skyCol.w > 0.002) {
    let farK = smoothstep(1.0, 11.0, zc);
    let gap = smoothstep(0.25, 0.85, vnoise(uv * vec2f(5.0, 3.0) + vec2f(g.hoverR.y * 37.0, g.wx2.y)));
    let side = select(1.0, 0.4 + 0.6 * exp(-pow((uv.x - g.hoverR.z) * 3.0, 2.0)), g.hoverR.x > 0.0);
    rgb += vec3f(0.3, 0.37, 0.52) * g.skyCol.w * farK * (0.3 + 0.7 * gap) * side;
  }
  // How the weather and the hour feel, drawn rather than measured. The fire is the one warm, safe place: round it the
  // colour is full and warm, and that warmth falls away with distance from it, to a cold that drains the colour
  // out and turns it blue in a storm and in the dark. A storm is heavy too: what is far goes flat and grey. Clearing
  // is relief: the colour comes back warmer and a little richer than before. Fog is a hush: softer, paler, quieter.
  let fd = wp - g.fire.xyz;
  let warm = min(clamp(litOf(0u), 0.0, 1.2) * 1.4 * smoothstep(6.0, 1.0, length(vec2f(fd.x, fd.z)) + 0.35 * abs(fd.y)), 1.0);
  let lum = dot(rgb, vec3f(0.3, 0.59, 0.11));
  let cold = clamp(g.mood.x * 0.8 + g.mood.w * 0.4, 0.0, 1.0) * (1.0 - warm) * (1.0 - g.mood.y);
  rgb = mix(rgb, mix(vec3f(lum), rgb, 0.5) * vec3f(0.88, 0.97, 1.12), cold * 0.75);
  rgb = mix(rgb, vec3f(lum * 0.75 + 0.02) * vec3f(0.86, 0.95, 1.08), g.mood.x * clamp((zc - 1.0) / 14.0, 0.0, 0.45) * (1.0 - warm));
  rgb *= mix(vec3f(1.0), vec3f(1.2, 1.03, 0.78), warm * (0.15 + 0.6 * max(g.mood.w, g.mood.x)));
  rgb = mix(rgb, max(vec3f(lum) + (rgb - vec3f(lum)) * 1.3, vec3f(0.0)) * vec3f(1.1, 1.06, 0.96), g.mood.y * 0.6 * (1.0 - g.mood.w));
  rgb = mix(rgb, mix(vec3f(lum), rgb, 0.6) * 0.92 + vec3f(0.035, 0.04, 0.045), g.mood.z * 0.4);
  // Shafts: light let through the canopy's gaps, seen in the air between the eye and what is drawn.
  var shaft = 0.0;
  for (var k = 1; k <= 6; k++) {
    let q = wp - g.camFwd.xyz * (f32(k) * 1.5 - 0.6);
    shaft += gobo(q) * smoothstep(0.2, 2.5, q.y) * smoothstep(9.5, 4.0, q.y);
  }
  rgb += g.sunCol.rgb * vec3f(0.05, 0.047, 0.034) * shaft * g.shade.y * step(d, 0.9999);
  // The lamps' and the fire's light in the air at this place: what makes mist glow and rain shine near them.
  var glow = vec3f(0.0);
  if (g.wx.w > 0.01 || g.wx.x > 0.004) {
    for (var k = 0u; k < 12u; k++) {
      let L = g.lights[k];
      let dl = L.pos.xyz - (wp - g.camFwd.xyz * 0.6);
      let at = clamp(1.0 - dot(dl, dl) / (L.pos.w * L.pos.w * 1.1), 0.0, 1.0);
      glow += L.col.rgb * at * at * at;
    }
  }
  // Fog and lifting mist: pale, thicker with distance and low down, lit where a lamp or the fire is in it.
  let fogK = g.wx.w * clamp(0.1 + (zc + 3.0) / 26.0, 0.0, 0.6) * mix(1.0, smoothstep(4.5, 0.0, wp.y), 0.5);
  rgb = mix(rgb, vec3f(0.56, 0.66, 0.68) * (0.2 + lightK * 0.8) + g.sunCol.rgb * 0.06 + glow * 0.2, fogK);
  rgb += glow * 0.09 * g.wx.w;
  // Rain in the air (COMMON, "The rain's drops"): a streak is hidden by what stands before its drop, ends where the
  // drop meets the ground or a top (the burst there is the surface's own: landing), and is not drawn under the
  // catwalk or a crown, nor across glowing glass. It is seen by the light there is at its place: pale under a bright
  // sky, gold by the fire and the lamp, next to nothing in the dark, and all of it at once in a flash.
  if (g.wx.x > 0.004 && !(m.z > 0.012 && m.z < 0.03)) {
    let mpp = g.camRight.w;
    let cosP = length(g.camFwd.xz);
    let eyeH = -g.camFwd.xz / cosP;
    let tanP = -g.camFwd.y / cosP;
    let u = dot(wp.xz, g.camRight.xz);
    let e0 = dot(wp.xz, eyeH);
    let blow = rainBlow(u);
    var a = 0.0;
    var at = wp;
    for (var k = 0; k < SHEETS; k++) {
      let fk = f32(k);
      let base = -8.2 + fk * SHEET_GAP;
      if (base + 0.5 * SHEET_GAP <= e0) { continue; }
      let d = dropsOf(k, u, blow);
      let yyRef = wp.y - ${f(FLOOR)} + (base - e0) * tanP;
      let q = u + yyRef * d.lean + fk * 3.17;
      let col = floor(q / d.cw);
      let dl = (hash11(col * 2.3 + fk * 5.7) - 0.5) * SHEET_GAP;
      let de = base + dl - e0;
      if (de <= 0.0 || q - col * d.cw >= mpp) { continue; }
      let yy = yyRef + dl * tanP;
      let pxz = wp.xz + eyeH * de;
      if (roofAt(pxz) > yy + ${f(FLOOR)}) { continue; }
      let fa = fallAt(k, col, yy, d);
      if (fa.ph >= d.len || !dropFalls(k, col, fa.n, d)) { continue; }
      let here = 0.55 + 0.45 * d.size;
      if (here > a) { a = here; at = vec3f(pxz.x, yy + ${f(FLOOR)}, pxz.y); }
    }
    if (a > 0.0) {
      var lamp = vec3f(0.0);
      for (var k = 0u; k < 12u; k++) {
        let L = g.lights[k];
        let dl = L.pos.xyz - at;
        let near = clamp(1.0 - dot(dl, dl) / (L.pos.w * L.pos.w * 1.1), 0.0, 1.0);
        lamp += L.col.rgb * near * near * near;
      }
      rgb += (vec3f(0.085, 0.105, 0.125) * (0.05 + 1.3 * lightK) + g.sunCol.rgb * 0.12 + rgb * 0.15 + lamp * vec3f(0.34, 0.3, 0.22)) * a;
    }
  }
  // A drop's crown and its rebound on mirroring water: bright by the sky, gold by the fire.
  rgb += (g.skyCol.rgb * 1.3 + g.sunCol.rgb * 0.2 + glow * 0.4 + vec3f(0.015)) * splash;
  rgb += (g.skyCol.rgb * 0.75 + g.sunCol.rgb * 0.15 + glow * 0.22 + vec3f(0.03)) * crest;
  // The thing under the pointer (g.hover.x, its WHO): a pale line on the ring of pixels just outside the whole of it
  // (selT), solid where the part inside the ring is seen and dotted where it is behind something; what of it is
  // hidden shows through faintly. Nothing else is touched: the line is the thing's own silhouette, never a box's.
  let H = g.hover.x;
  if (H > 0.5) {
    // (The plant of scripts/hero-select-check.ts: the selection read two art pixels over, so the line sits off the thing.)
    let sp = clamp(px + select(vec2i(0), vec2i(2, 1), g.hover.y > 0.5), vec2i(0), size - 1);
    if (textureLoad(selT, sp, 0).r < 0.5) {
      var touch = 0.0;
      for (var k = 0; k < 4; k++) {
        let q = clamp(sp + offs[k], vec2i(0), size - 1);
        if (textureLoad(selT, q, 0).r > 0.5) { touch = max(touch, select(0.5, 1.0, abs(whoOf(textureLoad(markT, q, 0)) - H) < 0.5)); }
      }
      // (The dots on the world's grid, as the dither is: they go with the thing when the camera steps.)
      let dot2 = ((px.x + i32(g.camUp.w) + px.y + i32(g.camPos.w)) & 1) == 0;
      if (touch > 0.75 || (touch > 0.0 && dot2)) { return vec4f(nearestPal(INK_SEL), 0.0); }
    } else if (abs(whoOf(m) - H) > 0.5) {
      rgb = mix(rgb, INK_SEL, 0.22);
    }
  }
  // The quiet side: what is left of the light there is pressed down, and its colour thinned. Nothing in it is bright,
  // and a flash lifts it only a little.
  let qz = smoothstep(g.quiet.z, g.quiet.w, dot((vec2f(px) + 0.5) / vec2f(size), g.quiet.xy));
  if (qz > 0.0) {
    let l = dot(rgb, vec3f(0.3, 0.59, 0.11));
    rgb = mix(rgb, mix(vec3f(l), rgb, 0.75) * 0.85 / (1.0 + 3.2 * max(l - 0.15, 0.0)), qz);
  }
  // Ordered dither, then the palette.
  // The dither's grid is the world's, not the glass's: when the camera steps an art pixel, the pattern goes with the things.
  let b = (BAYER[((px.y + i32(g.camPos.w)) & 3) * 4 + ((px.x + i32(g.camUp.w)) & 3)] + 0.5) / 16.0 - 0.5;
  if (abs(m.z - ${f(BIRD_MARK)}) < 0.002) { rgb = nearestBird(rgb + b * 0.085); } else { rgb = nearestPal(rgb + b * 0.085); }
  // The bolt, beyond the clearing (boltAt): in stepped bands of the palette's cold colours, a white core, a pale blue
  // halo and a dithered deep blue round it, seen only where the picture shows what is far (the far wood between the
  // trunks: anything near stands before it) and faint in the quiet side. Between its return strokes the channel
  // still glows, dim and blue. Its core goes above the fire's peak on a screen with the range (over).
  var over = 0.0;
  var boltLift = 0.0;
  if (g.hoverR.x > 0.003) {
    let bd = boltAt(vec2f(px) + 0.5, vec2f(size));
    let seen = smoothstep(4.0, 8.0, zc) * (1.0 - 0.8 * qz) * bd.z;
    let bk = g.hoverR.x * seen;
    let strong = bk > 0.3;
    let dots = ((px.x + i32(g.camUp.w) + px.y + i32(g.camPos.w)) & 1) == 0;
    if (bd.x < 0.62 * bd.y + 0.1 && bk > 0.04) {
      rgb = select(PAL_BOLT_HALO, PAL_BOLT_CORE, strong);
      boltLift = select(0.4 * bk, 1.0, strong);
      over = select(0.0, bk, strong);
    } else if (bd.x < 1.7 * bd.y && bk > 0.08) {
      rgb = select(PAL_BOLT_DEEP, PAL_BOLT_HALO, strong);
      boltLift = 0.45 * bk;
    } else if (bd.x < 3.4 * bd.y && bk > 0.3 && dots) {
      rgb = PAL_BOLT_DEEP;
    }
  }
  // Alpha: how far above white this pixel goes on a screen that can show it (presentF). What the scene said (the
  // fire's core, sparks, a lamp's glass, the screen's letters), less what mist is before it; and in a near flash the
  // brightest of what the stroke lights, a little: at most 0.15 (light times 1.45 at the peak of 4), and only on
  // the palest few pixels, so a stroke's step in the picture's light is all but the same as on a screen without the
  // range (measured on the 469 m stroke: the brightest tenth-of-the-picture box goes 0.135 -> 0.207 plain). The
  // flashes' count is sky.ts flashOf's and does not change: two peaks a stroke, strokes 8 s or more apart.
  var lift = (1.0 - c.a) / 0.8 * (1.0 - fogK);
  lift = max(lift, g.hdr.w * 0.15 * smoothstep(0.72, 0.95, dot(rgb, vec3f(0.3, 0.59, 0.11))) * (1.0 - qz));
  lift = max(lift, boltLift);
  // (The scene's lift takes alpha 0..HDR.scene, the bolt's own above the fire the rest: presentF aboveWhite.)
  return vec4f(rgb, min(lift, 1.0) * ${f(HDR.scene)} + over * ${f(1 - HDR.scene)});
}
`;

/** Each art pixel becomes a square of whole device pixels: `g.shade.x` of them a side. Nothing is filtered. */
export const PRESENT = /* wgsl */ `
${COMMON}
${FULL}
@group(1) @binding(0) var srcT: texture_2d<f32>;
@group(1) @binding(1) var srcS: sampler;

// A 'display-p3' canvas (engine.ts create: a P3 screen that kept the range): the picture's sRGB numbers become P3's.
override P3: bool = false;
// composeF's alpha to light, times paper white: the one curve (HDR). 0 is white; the scene's lifts reach the fire's
// peak at HDR.scene, and lightning's core goes on above it to HDR.bolt.
fn aboveWhite(a: f32) -> f32 {
  if (a <= ${f(HDR.scene)}) { return 1.0 + ${f(HDR.fire - 1)} * a / ${f(HDR.scene)}; }
  return ${f(HDR.fire)} + ${f(HDR.bolt - HDR.fire)} * (a - ${f(HDR.scene)}) / ${f(1 - HDR.scene)};
}
// sRGB's curve both ways, kept odd and unclamped above 1 (extended sRGB, which display-p3 shares).
fn unSrgb(c: vec3f) -> vec3f {
  let a = abs(c);
  return sign(c) * select(a / 12.92, pow((a + 0.055) / 1.055, vec3f(2.4)), a > vec3f(0.04045));
}
fn reSrgb(c: vec3f) -> vec3f {
  let a = abs(c);
  return sign(c) * select(a * 12.92, 1.055 * pow(a, vec3f(1.0 / 2.4)) - 0.055, a > vec3f(0.0031308));
}
@fragment fn presentF(i: FV) -> @location(0) vec4f {
  let size = vec2i(textureDimensions(srcT));
  // The camera's move is whole art pixels in the scene and the rest here, in device pixels: the picture glides.
  let p = clamp(vec2i(floor((i.pos.xy + g.shade.zw) / g.shade.x)), vec2i(0), size - 1);
  let c = textureLoad(srcT, p, 0);
  // c.a: how far above white (composeF). The picture is sRGB-encoded, and so is the canvas, with or without the range
  // above white: light times k is the number times k to the power 1 / 2.2. With no lift this is the picture as it was.
  if (g.hdr.y > 1.5) { return vec4f(c.rgb * pow(aboveWhite(c.a) / ${f(HDR.bolt)}, 1.0 / 2.2), 1.0); }
  if (g.hdr.y > 0.5) { return vec4f(mix(c.rgb * 0.4, vec3f(1.0, c.a, 1.0), step(0.004, c.a) * (0.4 + 0.6 * c.a)), 1.0); }
  let lit = c.rgb * pow(select(1.0, aboveWhite(c.a), g.hdr.x > 0.5), 1.0 / 2.2);
  if (P3) {
    let l = unSrgb(lit);
    return vec4f(reSrgb(vec3f(dot(l, vec3f(0.822462, 0.177538, 0.0)), dot(l, vec3f(0.033194, 0.966806, 0.0)), dot(l, vec3f(0.017083, 0.072397, 0.910520)))), 1.0);
  }
  return vec4f(lit, 1.0);
}
`;

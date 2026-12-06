/**
 * Water in the scene pass (client/lib/film/scene.wgsl.ts assembles it). Uniform slots: see common.wgsl.ts.
 *
 * Two surfaces share one optics model (`Surf`: a mean normal and the variance of the slopes too fine for the pixel):
 * - the level water of the coast, the rivers, the glacier valley and the night sea among the islands (`shadeWater`):
 *   a plane whose swell and ripples live in its normal, flowing where banks stand close;
 * - the storm ocean (`marchOcean`, `shadeOcean`): a heightfield of the wave bands in client/lib/film/waves.ts,
 *   unrolled here into WGSL (`seaM` for the march, `seaS` for shading).
 *
 * Detail is filtered by the pixel's footprint on the water: a band or ripple shorter than a few footprints fades out
 * of the normal and its slope variance goes into `s2`, which widens every highlight and lifts the mirrored ray. So
 * the far sea is smooth and bright along the glitter path instead of shimmering, and a light's reflection is a
 * streak (a Beckmann lobe over the slopes), never a second light under the first.
 *
 * Slot 72.x is the sea's clock (the World's `waveTime`, else the frame's time).
 */
import { BANDS, DRAG, LONG } from './waves';

/** A float literal WGSL accepts. */
const f = (x: number): string => {
	const s = x.toPrecision(7);
	return /[.e]/.test(s) ? s : `${s}.0`;
};
/** How much taller than a sine's slope the bands' sharpened profile is at its steepest. */
const STEEP = 1.3;
const HEAD = Math.atan2(BANDS[0]!.dz, BANDS[0]!.dx);
/**
 * The crest fold at which a wave breaks. A band's fold is its own steepness (a k, with the group it is in and the
 * squeeze of the longer waves under it) times the fourth power of how near its crest the point is, and the sea's
 * fold is the most folded band: so foam starts as a line along one crest, a fifth of that wave's length wide, and
 * only where a group and a hill have made the wave about twice as steep as the table has it (0.126 at the storm's
 * amplitude of 8 m). Spray is torn off the swell's own crests where they are a third steeper than the table's.
 */
const FOLD = 0.235;
const SPRAY = 0.165;

/**
 * One band of the sea, as WGSL in a block: its height, its part of the crest fold, and its drag on the shorter bands
 * after it. `amp` is the WGSL expression of the sea's amplitude for this band, `w` of its filter weight (or null).
 */
function band(i: number, amp: string, w: string | null): string {
	const b = BANDS[i]!;
	const wt = w ? `let w = ${w.replace('L', f(b.lambda))}; ` : '';
	const a = w ? `${f(b.amp)} * ${amp} * w` : `${f(b.amp)} * ${amp}`;
	return `  { ${wt}let th = dot(p, vec2f(${f(b.dx * b.k)}, ${f(b.dz * b.k)})) - ${f(b.omega)} * t + ${f(b.phase)}; let c = cos(th); let uu = 0.5 + 0.5 * c; let u2 = uu * uu; let a = ${a};
    h += a * (2.0 * u2 - 0.75); fold = max(fold, a * ${f(b.k)} * comp * u2 * u2); comp += ${f(DRAG * b.k)} * a * c; p += vec2f(${f(b.dx * DRAG)}, ${f(b.dz * DRAG)}) * (a * sin(th)); }`;
}
const bands = (n0: number, n1: number, amp: string, w: string | null) =>
	Array.from({ length: n1 - n0 }, (_, j) => band(n0 + j, amp, w)).join('\n');
/** The slope variance a band loses to its filter weight. */
const lost = (n0: number, n1: number, amp: string) =>
	Array.from({ length: n1 - n0 }, (_, j) => {
		const b = BANDS[n0 + j]!;
		return `  { let w = sat(${f(b.lambda)} * inv - 0.5); let s = ${f(STEEP * b.amp * b.k)} * ${amp}; v += (1.0 - w * w) * 0.5 * s * s; }`;
	}).join('\n');
/** The group envelope of each wind-sea band in turn (`seaS`): the noise channel whose grain is a few of its lengths. */
const GROUPS = ['g1.r', 'g1.a', 'g2.r', 'g1.b', 'g2.a', 'g2.b'];
/** The tallest the long bands can stand over the mean, as a fraction of the sea's amplitude. */
const TOP = BANDS.slice(0, LONG).reduce((s, b) => s + 1.25 * b.amp, 0);

/** Scene pass: rivers, lakes, the sea and the storm ocean. */
export const WATER_SCENE = /* wgsl */ `
// ---- water: what both surfaces share
struct Surf { n: vec3f, s2: f32 }
fn seaTime() -> f32 { return u.v[72].x; }
/** The angle one render pixel subtends. */
fn pixAngle() -> f32 { return 2.0 * u.v[1].w / u.v[4].y; }
/**
 * How brightly water at p (mean normal n, slope variance s2) mirrors a point light of unit intensity at lp toward
 * the eye, Fresnel left out: the share of facets tilted to do it (Beckmann), over the usual 4 n.v d^2. Long along
 * the line of sight and narrow across it because the half vector turns slowly along and fast across.
 */
fn waterLobe(p: vec3f, rd: vec3f, n: vec3f, lp: vec3f, s2: f32) -> f32 {
  let v = lp - p;
  let d2 = max(dot(v, v), 1.0);
  let l = v * inverseSqrt(d2);
  let h = normalize(l - rd);
  if (h.y < 0.2 || l.y < 0.0) { return 0.0; }
  let m = n.xz / n.y - h.xz / h.y;
  let P = exp(-dot(m, m) / s2) / (PI * s2);
  let h2 = h.y * h.y;
  return P / (h2 * h2 * 4.0 * max(dot(n, -rd), 0.05) * d2);
}
/**
 * Every light of the Batch mirrored in the water as a streak: its lights (points, and lines at three places along
 * them), its glows (a point's halo holds about 5 r^2 of its colour; a line's about 2.5 w a metre, of which half
 * is taken: a bolt's streak should not wash the sea out), and the lightning's flash.
 */
fn waterLights(p: vec3f, rd: vec3f, n: vec3f, s2: f32) -> vec3f {
  var c = vec3f(0.0);
  let nl = i32(u.v[16].y);
  for (var i = 0; i < nl; i++) {
    let a = u.v[32 + i * 3]; let b = u.v[34 + i * 3];
    // A light with a wide soft radius is a fill, not a lamp: it has no image to mirror.
    let col = vec4f(u.v[33 + i * 3].rgb * (36.0 / (36.0 + a.w * a.w)), u.v[33 + i * 3].w);
    if (col.w > 0.5) {
      let ba = b.xyz - a.xyz;
      let third = dot(ba, ba) / 9.0;
      for (var j = 0; j < 3; j++) {
        let q = a.xyz + ba * ((f32(j) + 0.5) / 3.0);
        let dq = q - p;
        c += col.rgb * (1.0 / 3.0) * waterLobe(p, rd, n, q, s2 + 0.25 * (third + a.w * a.w) / max(dot(dq, dq), 1.0));
      }
    } else {
      let dq = a.xyz - p;
      c += col.rgb * waterLobe(p, rd, n, a.xyz, s2 + 0.25 * a.w * a.w / max(dot(dq, dq), 1.0));
    }
  }
  let cnt = i32(u.v[16].x);
  for (var i = 0; i < cnt; i++) {
    let a = objs[i * 4];
    let k = i32(a.w + 0.5);
    if (k == 0) {
      let b = objs[i * 4 + 1];
      let dq = a.xyz - p;
      c += objs[i * 4 + 2].rgb * (5.0 * b.w * b.w) * waterLobe(p, rd, n, a.xyz, s2 + b.w * b.w / max(dot(dq, dq), 1.0));
    } else if (k == 1) {
      let b = objs[i * 4 + 1]; let d = objs[i * 4 + 3];
      if (max(d.x, d.y) <= 0.0) { continue; }
      let ba = b.xyz - a.xyz;
      let len2 = dot(ba, ba);
      let per = objs[i * 4 + 2].rgb * (1.2 * b.w * sqrt(len2) * 0.5);
      for (var j = 0; j < 2; j++) {
        let s = (f32(j) + 0.5) * 0.5;
        let q = a.xyz + ba * s;
        let dq = q - p;
        c += per * mix(d.x, d.y, s) * waterLobe(p, rd, n, q, s2 + (0.0625 * len2 + b.w * b.w) / max(dot(dq, dq), 1.0));
      }
    }
  }
  let fl = u.v[12];
  if (fl.w > 0.0) { c += vec3f(0.75, 0.8, 1.0) * (fl.w * 1e5) * waterLobe(p, rd, n, fl.xyz, s2 + 0.02); }
  return c;
}
/** Fresnel for rough water: unresolved facets tilted toward the eye keep the grazing reflectance below 1. */
fn waterFresnel(n: vec3f, rd: vec3f, s2: f32) -> f32 {
  let cosv = max(max(dot(n, -rd), 0.0), 0.45 * sqrt(s2) + 0.015);
  return 0.02 + 0.98 * pow(1.0 - cosv, 5.0);
}
/** The mirrored ray off rough water: never down, and lifted by the facets the pixel averages over. */
fn waterReflect(n: vec3f, rd: vec3f, s2: f32) -> vec3f {
  var r = reflect(rd, n);
  r.y = abs(r.y);
  return normalize(r + vec3f(0.0, 0.6 * sqrt(s2), 0.0));
}

// ---- level water: the coast's sea, rivers, the glacier valley's river, the night sea among the islands
/**
 * Where banks stand near p: .xy the way the water runs between them (unit, downstream is +z in every region that
 * has a river), .z how much of a river this is (0 open water, 1 a narrow channel).
 */
fn riverFlow(p: vec3f, lvl: f32) -> vec3f {
  var T = vec3f(0.0);
  var land = 0.0;
  for (var i = 0; i < 16; i++) {
    let a = f32(i) * 0.7853982;
    let d = vec2f(cos(a), sin(a));
    let e = select(95.0, 230.0, i >= 8);
    let open = 1.0 - sat((terr(p.xz + d * e).x - lvl + 0.5) / 3.0);
    land += 1.0 - open;
    T += open * vec3f(d.x * d.x, d.y * d.y, d.x * d.y);
  }
  let riv = smoothstep(1.5, 5.0, land);
  // The open directions' principal axis.
  let ang = 0.5 * atan2(2.0 * T.z, T.x - T.y);
  var ax = vec2f(cos(ang), sin(ang));
  if (ax.y < 0.0) { ax = -ax; }
  return vec3f(ax, riv);
}
/** Ripple slopes from the noise at one scale, carried along vel in two phases so the pattern never stretches. */
fn ripple(xz: vec2f, vel: vec2f, period: f32, tf: f32, tt: f32) -> vec2f {
  let cyc = period * 0.6 / max(length(vel), 0.05);
  let ph = tt / cyc;
  let f0 = fract(ph); let f1 = fract(ph + 0.5);
  let a = n2t((xz - vel * (f0 - 0.5) * cyc) / period, tf, period).ba - 0.5;
  let b = n2t((xz - vel * (f1 - 0.5) * cyc) / period + 0.37, tf, period).ab - 0.5;
  return mix(a, b, abs(2.0 * f0 - 1.0)) * 1.6;
}
fn levelSurf(p: vec3f, rd: vec3f, t: f32, fl: vec3f, rough: f32) -> Surf {
  let tt = seaTime();
  let graze = clamp(-rd.y, 0.02, 1.0);
  let fpe = max(t * pixAngle() * inverseSqrt(graze), 0.005);
  let inv = 1.0 / (fpe * 5.0);
  var sl = vec2f(0.0);
  var s2 = 0.0006;
  let sea = 1.0 - fl.z;
  let tf = t * inverseSqrt(graze);
  // A gentle swell coming in from the open sea (toward -z): long low crests, each a few hundred metres of ridge
  // that rises and dies (a field of noise drawn out along the crests; even trains of sines read as stripes).
  let sw = rough * sea;
  if (sw > 0.0) {
    let d = vec2f(0.19, -0.98); let c = vec2f(-d.y, d.x);
    let q = vec2f(dot(p.xz, d) + tt * 6.0, dot(p.xz, c) * 0.22);
    {
      let w = sat(70.0 * inv - 0.5);
      if (w > 0.0) { let g = chopSlope(q, 900.0, tf, max(2.0, fpe)); sl += (d * g.x + c * g.y * 0.22) * (14.0 * sw * w); }
      s2 += (1.0 - w * w) * 0.0005 * sw * sw;
    }
    {
      let w = sat(16.0 * inv - 0.5);
      if (w > 0.0) { let g = chopSlope(q * 1.13 + vec2f(tt * 2.0, 31.0), 210.0, tf, max(0.5, fpe)); sl += (d * g.x + c * g.y * 0.22) * (4.0 * sw * w); }
      s2 += (1.0 - w * w) * 0.0009 * sw * sw;
    }
  }
  // Ripples: on open water they drift with the breeze, in a river they run with the current, faster where it narrows.
  let vel = mix(vec2f(-0.35, -0.5), fl.xy * (1.2 + 1.6 * fl.z), fl.z);
  let amp = rough * mix(1.0, 1.5, fl.z);
  {
    let w = sat(5.0 * inv - 0.5);
    if (w > 0.0) { sl += ripple(p.xz, vel, 46.0, tf, tt) * (0.5 * amp * w); }
    s2 += (1.0 - w * w) * 0.0042 * amp * amp;
  }
  {
    let w = sat(1.3 * inv - 0.5);
    if (w > 0.0) { sl += ripple(p.xz, vel * 0.8, 11.0, tf, tt) * (0.62 * amp * w); }
    s2 += (1.0 - w * w) * 0.0064 * amp * amp;
  }
  {
    let w = sat(0.33 * inv - 0.5);
    if (w > 0.0) { sl += ripple(p.xz, vel * 0.6, 2.9, tf, tt) * (0.55 * amp * w); }
    s2 += (1.0 - w * w) * 0.005 * amp * amp;
  }
  return Surf(normalize(vec3f(-sl.x, 1.0, -sl.y)), s2);
}
fn shadeWater(p: vec3f, rd: vec3f, t: f32) -> vec3f {
  let reg = region();
  let tk = terrKind();
  let lvl = u.v[10].x;
  let tt = seaTime();
  let s = sunDir();
  let night = reg == 5;
  // The bed under the water, and whether this is a river.
  var depth = 40.0;
  var bedA = vec4f(lvl - 40.0, 0.0, 0.0, 0.0);
  var fl = vec3f(0.0, 1.0, 0.0);
  if (tk > 0) {
    bedA = terr(p.xz);
    depth = max(lvl - bedA.x, 0.0);
    if ((tk == 5 || tk == 2) && depth < 9.0) { fl = riverFlow(p, lvl); }
  }
  // The night sea among the islands lies nearly still; a breeze stirs the day's; World.waves roughens either.
  // Wind comes over water in patches, so the sea's sheen is uneven: glassy lanes between ruffled ones.
  let gust = n2(p.xz / 2300.0 + vec2f(tt * 0.002, 0.0)).r * 0.7 + n2(p.xz / 610.0 - vec2f(0.0, tt * 0.004)).a * 0.3;
  let rough = (select(0.75, 0.16, night) + 0.25 * u.v[10].y) * (0.45 + 1.1 * gust);
  let sf = levelSurf(p, rd, t, fl, rough * smoothstep(0.0, 0.5, depth));
  let n = sf.n; let s2 = sf.s2;
  let F = waterFresnel(n, rd, s2) * smoothstep(0.0, 0.25, depth);
  let r = waterReflect(n, rd, s2);
  // What the water mirrors: the land, else the sky; then every light as a streak, and the sun's glitter path.
  var refl = vec3f(0.0);
  var tr = INF;
  if (tk > 0) { tr = marchTerrain(p + r * 2.0, r, 25000.0, 44); }
  if (tr < INF) {
    let q = p + r * (tr + 2.0);
    refl = fogApply(shadeTerrain(q, r, tr, true), p, r, tr);
  } else {
    refl = skyColor(r, false);
  }
  // The solid forms standing over the water (objects.wgsl.ts: the devices, the lighthouse), over the land and sky.
  let so = solidsRefl(p + r * 2.0, r, min(tr, 1e5));
  refl = refl * (1.0 - so.a) + so.rgb;
  var spec = waterLights(p, rd, n, s2);
  let sc = sunColorAt(p);
  if (luma(sc) > 1e-5 && s.y > -0.02) {
    let g = waterLobe(p, rd, n, p + s * 1e5, s2) * 1e10;
    if (g > 0.002) {
      var sh = 1.0;
      if (tk > 0) { sh = softShadow(p + vec3f(0.0, 1.0, 0.0), normalize(vec3f(s.x, max(s.y, 0.01), s.z))); }
      // The moon's path is the same lobe, a little stronger against its dim disc.
      spec += sc * g * sh * select(0.55, 1.4, u.v[6].w > 0.5);
    }
  }
  refl += spec;
  // The body: the bed through the water (red goes first), then the water's own scattered light, by what it carries.
  let up = vec3f(0.0, 1.0, 0.0);
  let E = sc * max(s.y, 0.0) + skyAmb() * 1.4 + auroraAmb();
  let path = depth / max(-refract(rd, up, 0.75).y, 0.35) + depth;
  var sig = vec3f(0.32, 0.09, 0.06);
  var scat = vec3f(0.004, 0.02, 0.026);
  if (tk == 2) {
    // Glacial melt: rock flour makes it milky and turquoise, and hides the bed within a metre or two.
    sig = vec3f(0.9, 0.5, 0.45); scat = vec3f(0.06, 0.15, 0.15);
  } else if (fl.z > 0.0) {
    // A river carries silt: greener and a little brighter than the sea.
    sig = mix(sig, vec3f(0.42, 0.2, 0.24), fl.z); scat = mix(scat, vec3f(0.016, 0.034, 0.024), fl.z);
  }
  var bed = vec3f(0.0);
  if (tk > 0) {
    let ba = terrAlbedo(vec3f(p.x, bedA.x, p.z), up, bedA);
    // Wet ground is darker, and the light on it dances a little in the shallows.
    let ca = 0.85 + 0.3 * n2t(p.xz / 7.0 + n.xz * 0.6, t, 7.0).r * exp(-depth * 0.4);
    bed = ba * 0.6 * E * ca;
  }
  let absorb = exp(-path * sig);
  var body = bed * absorb + scat * E * (1.0 - absorb);
  if (night) { body = vec3f(0.0006, 0.0012, 0.0028) + auroraAmb() * vec3f(0.01, 0.03, 0.04); }
  var col = mix(body, refl, F);
  // Foam. At the shore: a film where the sea thins out on the sand, lapping in and out, and lines of small
  // breakers riding in over the shallows. In a river: white water over the riffles where it runs shallow and fast.
  if (tk > 0 && depth < 4.0 && !night) {
    let lace = n2t(p.xz / 5.0 + vec2f(tt * 0.03, 0.0), t, 5.0).g * 0.65 + n2t(p.xz / 1.3 - vec2f(0.0, tt * 0.05), t, 1.3).g * 0.35;
    let slow = n2(p.xz / 160.0 + vec2f(tt * 0.004, 0.0));
    let lap = 0.22 + 0.16 * sin(tt * 0.7 + slow.r * 9.0);
    var foam = smoothstep(lap + 0.25, lap * 0.2, depth) * (0.35 + 0.65 * smoothstep(0.3, 0.6, lace));
    let far = 1.0 - smoothstep(1500.0, 5000.0, t);
    if (fl.z < 0.99) {
      // Depth is a stand-in for the distance to the beach: a breaker is a line of constant depth moving in.
      let ph = depth * 2.6 + tt * 0.55 + slow.a * 5.0;
      let line = pow(0.5 + 0.5 * sin(ph), 8.0) * smoothstep(3.2, 1.2, depth) * smoothstep(0.15, 0.6, depth);
      foam = max(foam, line * smoothstep(0.42, 0.62, lace + 0.25 * line) * (1.0 - fl.z) * rough * 1.6 * far);
    }
    if (fl.z > 0.0) {
      let rif = smoothstep(1.1, 0.25, depth + (slow.b - 0.5) * 1.2) * smoothstep(0.02, 0.2, depth);
      foam = max(foam, rif * smoothstep(0.45, 0.7, ripple(p.xz, fl.xy * 3.0, 9.0, t, tt).x * 0.5 + lace) * fl.z * 0.8 * far);
    }
    col = mix(col, E * 0.6, sat(foam) * 0.9);
  }
  return col;
}

// ---- the storm ocean
/**
 * How much of the sea is left at xz inside the calm (the dome's water): .x for the swell, .y for the wind sea,
 * which dies sooner. The calm fades into the sea over a wide, ragged band, with no edge to read as a rim; while
 * its radius is small it only gentles the water (the same floor as \`calmFloor\` in waves.ts, which the ship rides).
 */
fn seaAmp(xz: vec2f) -> vec2f {
  let c = u.v[22];
  if (c.z <= 0.0) { return vec2f(1.0); }
  let d = length(xz - c.xy);
  if (d > c.z * 3.2) { return vec2f(1.0); }
  let wob = (n2(xz / 140.0).r - 0.5) * c.z * 0.9 + (n2(xz / 37.0).a - 0.5) * c.z * 0.3;
  let k = smoothstep(c.z * 0.7, c.z * 2.6, d + wob);
  let lo = mix(1.0, 0.04, sat(c.z / 40.0));
  return vec2f(mix(lo, 1.0, k), mix(lo, 1.0, k * k));
}
/** The swell (the long bands) at xz for a sea of amplitude a: .x its height, .y how folded its crests are. */
fn seaM(xz: vec2f, t: f32, a: f32) -> vec2f {
  var p = xz; var h = 0.0; var fold = 0.0; var comp = 1.0;
${bands(0, LONG, 'a', null)}
  return vec2f(h, fold);
}
/**
 * The whole sea at xz: the swell (amplitude al) and the wind sea (as), each band faded as its length nears the
 * pixel's footprint (inv is 1 over five footprints). .x height, .y crest fold.
 */
fn seaS(xz: vec2f, t: f32, inv: f32, al: f32, as_: f32) -> vec2f {
  var p = xz; var h = 0.0; var fold = 0.0; var comp = 1.0;
${bands(0, LONG, 'al', 'sat(L * inv - 0.5)')}
  // The wind sea comes in groups: each band swells and dies over a few of its own lengths, or its even train of
  // crests would read as a grating.
  let g1 = clamp(1.0 + 3.2 * (n2(xz / 420.0 + vec2f(t * 0.004, 0.0)) - 0.5), vec4f(0.1), vec4f(2.0));
  let g2 = clamp(1.0 + 3.2 * (n2(xz / 130.0 + vec2f(0.37, t * 0.01)) - 0.5), vec4f(0.1), vec4f(2.0));
${BANDS.slice(LONG).map((_, j) => band(LONG + j, `as_ * ${GROUPS[j % GROUPS.length]}`, 'sat(L * inv - 0.5)')).join('\n')}
  return vec2f(h, fold);
}
/** The slope variance of the bands \`seaS\` faded out. */
fn seaLost(inv: f32, al: f32, as_: f32) -> f32 {
  var v = 0.0;
${lost(0, LONG, 'al')}
${lost(LONG, BANDS.length, 'as_')}
  return v;
}
// Spray along the last \`marchOcean\` ray: its optical depth, torn off the breaking crests the ray passed over.
var<private> seaSpray: f32 = 0.0;
fn marchOcean(ro: vec3f, rd: vec3f) -> f32 {
  seaSpray = 0.0;
  let A = u.v[10].y;
  let top = A * ${f(TOP)} + 0.3;
  var t = 0.0;
  if (ro.y > top) { if (rd.y >= 0.0) { return INF; } t = (ro.y - top) / -rd.y; }
  let hs = hq();
  let tt = seaTime();
  // The hills stand as far as the step budget reaches; beyond, the sea eases down to its mean plane (its waves go
  // on in the shading), so a ray that runs out of steps lands on the same plane with no seam.
  let f0 = select(450.0, 2600.0, hs); let f1 = select(1500.0, 7000.0, hs);
  let px = pixAngle();
  let lat = length(rd.xz);
  var lt = t; var ld = 0.0;
  let n = select(72, 320, hs);
  for (var i = 0; i < n; i++) {
    let p = ro + rd * t;
    if (p.y > top && rd.y >= 0.0) { return INF; }
    let g = 1.0 - smoothstep(f0, f1, t);
    let am = seaAmp(p.xz).x * g;
    let e = seaM(p.xz, tt, A * am);
    let d = p.y - e.x;
    if (d < 0.35 * px * t + 0.004) {
      if (i == 0) { return t; }
      return mix(lt, t, sat(ld / max(ld - d, 1e-4)));
    }
    // No slope of the swell is steeper than about 0.9, so this far along the ray is clear.
    let step = max(d / (max(-rd.y, 0.0) + 0.9 * am * lat + 1e-3) * select(0.85, 0.5, hs), (0.03 + 0.002 * t) * select(1.0, 0.4, hs));
    // Spray hangs a couple of metres over a crest that is breaking.
    seaSpray += sat((e.y - ${f(SPRAY)}) * 40.0) * exp(-d * 0.8) * min(step, 6.0) * 0.05;
    lt = t; ld = d;
    t += step;
    if (t > f1) { break; }
  }
  if (rd.y < 0.0) { return max(t, -ro.y / rd.y); }
  return INF;
}
/** The slope of the noise as a field of chop: q in metres, one tile P metres across, differenced over e. */
fn chopSlope(q: vec2f, P: f32, tf: f32, e: f32) -> vec2f {
  let h0 = n2t(q / P, tf, P).a;
  return vec2f(n2t((q + vec2f(e, 0.0)) / P, tf, P).a - h0, n2t((q + vec2f(0.0, e)) / P, tf, P).a - h0) / e;
}
/** Rain on the water: rings spreading from where drops land, as slopes. */
fn rainRings(xz: vec2f, tt: f32) -> vec2f {
  var sl = vec2f(0.0);
  for (var l = 0; l < 2; l++) {
    let q = xz / 1.1 + f32(l) * vec2f(17.3, 9.1);
    let id = floor(q);
    let h = hash22(id + f32(l) * 7.0);
    let ph = tt * 1.1 + h.x * 7.0;
    let age = fract(ph);
    let c = (hash22(id + floor(ph) * 3.1) - 0.5) * 0.3;
    let d = fract(q) - 0.5 - c;
    let r = length(d);
    let x = (r - age * 0.32) * 34.0;
    sl += d / max(r, 1e-3) * sin(x) * exp(-x * x * 0.06) * (1.0 - age) * (1.0 - age);
  }
  return sl;
}
fn shadeOcean(p: vec3f, rd: vec3f, t: f32) -> vec3f {
  let tt = seaTime();
  let A = u.v[10].y;
  let graze = clamp(-rd.y, 0.02, 1.0);
  let fpe = max(t * pixAngle() * inverseSqrt(graze), 0.01);
  let inv = 1.0 / (fpe * 5.0);
  let am = seaAmp(p.xz);
  let al = A * am.x; let as_ = A * am.y;
  let e = max(0.06, fpe);
  let s0 = seaS(p.xz, tt, inv, al, as_);
  let sx = seaS(p.xz + vec2f(e, 0.0), tt, inv, al, as_);
  let sz = seaS(p.xz + vec2f(0.0, e), tt, inv, al, as_);
  var sl = vec2f(sx.x - s0.x, sz.x - s0.x) / e;
  var s2 = seaLost(inv, al, as_) + 0.003;
  // Chop shorter than the bands: ripples with their crests across the wind, running before it.
  let wd = vec2f(${f(Math.cos(HEAD))}, ${f(Math.sin(HEAD))});
  let wp = vec2f(-wd.y, wd.x);
  let q = vec2f(dot(p.xz, wd), dot(p.xz, wp) * 0.4);
  let tf = t * inverseSqrt(graze);
  let chop = 0.2 + 0.8 * am.y;
  {
    let w = sat(3.0 * inv - 0.5);
    if (w > 0.0) { let d = chopSlope(q - vec2f(tt * 2.6, 0.0), 64.0, tf, max(0.2, fpe)); sl += (wd * d.x + wp * d.y * 0.4) * (1.5 * chop * w); }
    s2 += (1.0 - w * w) * 0.022 * chop * chop;
  }
  {
    let w = sat(0.45 * inv - 0.5);
    if (w > 0.0) { let d = chopSlope(q * 1.07 - vec2f(tt * 1.1, 3.0), 9.5, tf, max(0.03, fpe)); sl += (wd * d.x + wp * d.y * 0.4) * (0.24 * chop * w); }
    s2 += (1.0 - w * w) * 0.012 * chop * chop;
  }
  // Rain pocks the surface outside the calm.
  let rn = u.v[11].z * am.y;
  if (rn > 0.0) {
    let w = sat(0.25 * inv - 0.5);
    if (w > 0.0) { sl += rainRings(p.xz, tt) * (0.35 * rn * w); }
    s2 += (1.0 - w * w) * 0.005 * rn;
  }
  let n = normalize(vec3f(-sl.x, 1.0, -sl.y));
  let F = waterFresnel(n, rd, s2);
  let r = waterReflect(n, rd, s2);
  // How high on its wave this point rides, -1 in the deepest trough to 1 on the tallest crest.
  let hN = s0.x / max(A * 1.25, 0.1);
  // Troughs see less of the sky than crests do.
  let open = mix(0.3, 1.0, smoothstep(-0.75, 0.45, hN));
  // Waves hide one another at this grazing a view, so less than the whole sky is mirrored.
  let refl = envColor(r) * open * 0.7 + waterLights(p, rd, n, s2);
  let up = vec3f(0.0, 1.0, 0.0);
  let L = lights(p, up);
  // The lights' glow on the aerated water of each face that looks at them: what shows the hills in a flash.
  let Ln = lights(p, normalize(n + up * 0.4));
  let amb = skyAmb() * 0.5 + vec3f(0.002, 0.003, 0.005);
  // The water's own colour: slate, and green light through the thin tops of the waves, most where a wave is
  // seen edge on.
  let thin = pow(sat(hN * 0.8 + 0.2), 1.6) * (0.55 + 0.45 * pow(1.0 - max(dot(n, -rd), 0.0), 2.0));
  let body = vec3f(0.02, 0.085, 0.115) * luma(amb) * open + vec3f(0.003, 0.008, 0.01) * Ln
    + vec3f(0.055, 0.17, 0.16) * thin * (luma(amb) * 4.5 + luma(L) * 0.6) * am.y;
  var col = mix(body, refl, F);
  // Foam: whitecaps where the crests fold, the lace they leave behind as they pass, and long streaks down the wind.
  let near = 1.0 - smoothstep(1200.0, 3500.0, t);
  let thr = ${f(FOLD)};
  // How much foam lies here: all of it on the breaking crest, less where the crest was a moment ago. The cover
  // is then worn away by a net of bubbles, so thick foam is whole with dark holes, thin foam a lace, and no patch
  // has an outline of its own.
  var cov = 0.85 * smoothstep(thr * 0.9, thr * 1.3, s0.y);
  // (The trail costs two more of the whole sea: beyond 500 m only the offline render pays for it.)
  let trail = select(1.0 - smoothstep(350.0, 500.0, t), 1.0, hq());
  if (near > 0.0 && as_ > 0.1 && trail > 0.0) {
    let f1 = seaS(p.xz, tt - 1.5, inv, al, as_).y;
    let f2 = seaS(p.xz, tt - 3.6, inv, al, as_).y;
    cov = max(cov, trail * max(0.5 * smoothstep(thr * 0.85, thr * 1.25, f1), 0.32 * smoothstep(thr * 0.8, thr * 1.2, f2)));
  }
  // (The noise tile holds eight cells a side: a 26 m tile is a net of rafts of bubbles 3 m across, and so on down.)
  // The tile's cell noise is 1 near a cell's middle and about 0.3 on its walls; the walls are the net.
  let l1 = sat((0.75 - n2t(p.xz / 26.0 + wd * tt * 0.004, tf, 26.0).g) * 2.2);
  let l2 = sat((0.75 - n2t(p.xz / 8.0 - wp * tt * 0.006, tf, 8.0).g) * 2.2);
  let l3 = sat((0.75 - n2t(p.xz / 2.6 + wp * tt * 0.01, tf, 2.6).g) * 2.2);
  let lace = l1 * 0.4 + l2 * 0.35 + l3 * 0.25;
  var foam = smoothstep(0.0, 0.4, cov * 1.2 + lace - 1.0);
  let froth = 0.6 + 0.4 * smoothstep(0.2, 0.8, l2 * 0.5 + l3 * 0.5) * sat(cov * 1.6);
  let rows = n2t(q / vec2f(110.0, 5.0) + vec2f(tt * 0.02, 0.0), t, 12.0);
  foam = max(foam, smoothstep(0.6, 0.8, rows.a) * 0.2 * smoothstep(0.5, 0.75, n2t(p.xz / 190.0, t, 190.0).r) * am.y * smoothstep(-0.6, 0.6, hN));
  foam *= near;
  let white = (amb * 2.4 + mix(L, Ln, 0.5) * 0.8) * 0.75;
  col = mix(col, white * froth, sat(foam) * 0.92);
  // Spray off the breaking crests, between the eye and the water.
  col = mix(col, white * 0.8, (1.0 - exp(-seaSpray)) * am.y);
  // Spindrift: the air just over a storm sea is full of blown water, so each ridge stands a shade darker than the
  // one behind it. This, more than anything, is what sets the hills apart and the horizon far away.
  let mist = (amb * 1.5 + L * 0.25) * vec3f(0.8, 0.9, 1.0);
  col = mix(col, mist, (1.0 - exp(-t * 0.0007)) * (0.3 + 0.7 * am.y));
  return col;
}

`;

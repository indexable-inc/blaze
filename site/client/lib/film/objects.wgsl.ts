/**
 * The luminous objects in the scene pass (client/lib/film/scene.wgsl.ts assembles it): the Batch's lights and glows
 * (the two lights, lanterns, threads, beams, the devices' beacons and the mist at their feet), and the solid forms as
 * signed distance fields with their materials: the five monolith devices, the lighthouse, the ship, the spire, the
 * dome's glass. The Batch (client/lib/film/world.ts) is their upload format. Uniform slots: see common.wgsl.ts.
 *
 * How the forms stay cheap: a form is marched only inside a tight bound (a box in its own space for a device, a
 * sphere otherwise), its signed distance holds the massing alone (a few boxes and cylinders), and everything finer
 * (panel lines, status lights, traces, masonry, fan blades) is drawn in its material, averaged over the pixel's
 * footprint so it neither shimmers nor tiles at any distance. Detail that only a near eye or the offline renderer
 * can see (rigging, stanchions, self-shadow steps) sits behind `lodFine` and `hq()`.
 */

/** Scene pass: the Batch's point and line lights on surfaces, and its glows along a ray. */
export const OBJECT_LIGHTS = /* wgsl */ `
// ---- lights
fn lights(p: vec3f, n: vec3f) -> vec3f {
  var c = vec3f(0.0);
  let nl = i32(u.v[16].y);
  for (var i = 0; i < nl; i++) {
    let l = lightAt(i, p);
    let d2 = dot(l.xyz, l.xyz);
    let ln = l.xyz * inverseSqrt(max(d2, 1e-4));
    c += u.v[33 + i * 3].rgb * (max(dot(n, ln), 0.0) * 0.85 + 0.15) / (d2 + l.w * l.w);
  }
  let f = u.v[12];
  if (f.w > 0.0) {
    let l = f.xyz - p; let d2 = dot(l, l);
    c += vec3f(0.75, 0.8, 1.0) * f.w * (max(dot(n, l * inverseSqrt(d2)), 0.0) * 0.8 + 0.2) / (d2 + 1e4) * 4e5;
  }
  return c;
}

// ---- glows
// The angle one render pixel subtends.
fn objPix() -> f32 { return 2.0 * u.v[1].w / u.v[4].y; }
// Henyey-Greenstein, scaled so an even scatterer is 1.
fn objHg(mu: f32, g: f32) -> f32 { let g2 = g * g; return (1.0 - g2) / pow(max(1.0 + g2 - 2.0 * g * mu, 1e-4), 1.5); }
// The distance to the nearest segment core the last \`glows\` call passed through: the scene writes it as depth, so a
// bolt or thread of light stays in front of the cloud and rain behind it.
var<private> glowNear: f32 = 1e9;
// What of the last \`glows\` call lies nearer than any cloud can be (short of where the ray enters the cloud layer, and
// within 2 km, nearer than any tower): the scene adds it after the clouds, so a light in front of a cloud is never
// dimmed by it, and its halo is never cut by a cloud far behind it.
var<private> glowFront: vec3f = vec3f(0.0);
fn cloudEntry(ro: vec3f, rd: vec3f) -> f32 {
  if (u.v[10].w < 0.5) { return 0.0; }
  let cb = u.v[8].x; let ct = u.v[8].y;
  var e = 2000.0;
  if (ro.y > ct) { if (rd.y < 0.0) { e = (ro.y - ct) / -rd.y; } }
  else if (ro.y < cb) { if (rd.y > 0.0) { e = (cb - ro.y) / rd.y; } }
  else { e = 0.0; }
  return min(e, 2000.0);
}
// A device's beacons, in its own space: .xyz where, .w whether it strobes (the highest) or breathes.
fn beaconCount(kind: i32) -> i32 { if (kind == 0) { return 7; } if (kind == 2) { return 4; } return 5; }
fn beaconAt(kind: i32, j: i32) -> vec4f {
  let sx = select(-1.0, 1.0, (j & 1) == 1);
  if (kind == 0) { if (j == 0) { return vec4f(0.0, 4.585, 0.0, 1.0); } return vec4f(sx * 0.425, 5.2 - f32((j + 1) / 2) * 1.3, 0.425, 0.0); }
  if (kind == 1) { if (j == 0) { return vec4f(0.0, 2.2, 0.0, 1.0); } if (j < 3) { return vec4f(sx * 1.52, 2.19, 0.045, 0.0); } return vec4f(sx * 1.27, 0.1, 0.42, 0.0); }
  if (kind == 2) { if (j == 0) { return vec4f(-1.43, 1.41, 0.0, 1.0); } if (j < 3) { return vec4f(1.42, 1.33, sx * 0.37, 0.0); } return vec4f(0.0, 1.345, 0.39, 0.0); }
  if (kind == 3) { if (j == 0) { return vec4f(0.0, 2.07, -0.7, 1.0); } if (j < 3) { return vec4f(sx * 1.27, 2.05, -0.7, 0.0); } return vec4f(sx * 1.27, 0.2, 0.67, 0.0); }
  if (j == 0) { return vec4f(0.0, 2.21, -0.225, 1.0); } if (j < 3) { return vec4f(sx * 1.02, 2.19, -0.22, 0.0); } return vec4f(sx * 1.04, 1.2, -0.04, 0.0);
}
// points: whether the point glows (lanterns) are drawn; a rough sea draws their reflections as streaks instead.
fn glows(ro: vec3f, rd: vec3f, tmax: f32, points: bool) -> vec3f {
  var c = vec3f(0.0);
  glowNear = 1e9;
  glowFront = vec3f(0.0);
  let fe = cloudEntry(ro, rd);
  let n = i32(u.v[16].x);
  let tt = tnow();
  let pa = objPix();
  for (var i = 0; i < n; i++) {
    let a = objs[i * 4];
    let k = i32(a.w + 0.5);
    if (k == 0 && points) {
      let b = objs[i * 4 + 1];
      let oc = a.xyz - ro; let tc = dot(oc, rd);
      if (tc < -b.w * 6.0) { continue; }
      let h2 = max(dot(oc, oc) - tc * tc, 0.0);
      if (b.x < 0.5) {
        let r2 = b.w * b.w;
        let vis = smoothstep(-b.w, b.w, tmax - tc);
        let g = r2 / (h2 + r2);
        let gc = objs[i * 4 + 2].rgb * (g * g * 1.6 + 0.05 * g) * vis;
        if (tc < fe) { glowFront += gc; } else { c += gc; }
        if (g > 0.85 && vis > 0.5) { glowNear = min(glowNear, max(tc, 0.0)); }
      } else {
        // A living light (the elder light, the spark): a cusp of a core that brightens all the way in, so it never
        // reads as a flat disc; a body; a halo and a far veil falling off as glare does, each a deeper colour than
        // the last; and a slow uneven corona, which is what makes it breathe. .y how restless, .z its seed.
        let cc = objs[i * 4 + 2];
        // Smaller than a pixel it is drawn a pixel wide and dimmer, so a far light is a steady point, not a flicker.
        let r = max(b.w, 0.7 * max(tc, 0.0) * pa);
        let x2 = h2 / (r * r);
        if (x2 > 6e4) { continue; }
        let x = sqrt(x2);
        let fl = 1.0 + b.y * (0.3 * (n2(vec2f(tt * 0.8 + b.z, b.z * 3.1)).r - 0.5) + 0.07 * sin(tt * 23.0 + b.z * 7.0));
        let v = ro + rd * tc - a.xyz;
        let ang = atan2(dot(v, u.v[3].xyz), dot(v, u.v[2].xyz));
        let ray = n2(vec2f(ang * 0.4775 + b.z, tt * 0.06 * (1.0 + 4.0 * b.y) + b.z * 1.7)).g;
        let corona = 1.0 + (ray - 0.5) * (0.5 + 0.9 * b.y) * smoothstep(0.6, 5.0, x);
        let core = 2.6 / pow(1.0 + x * 2.2, 3.0);
        let body = 0.5 / ((1.0 + x2) * (1.0 + x2));
        let h4 = 1.0 + x2 / 16.0; let h16 = 1.0 + x2 / 256.0;
        let halo = 0.055 / (h4 * h4) + 0.0035 / (h16 * h16);
        let lum = max(luma(cc.rgb), 1e-5);
        let hot = mix(cc.rgb, vec3f(1.0, 0.95, 0.88) * lum * 1.25, cc.w);
        let deep = cc.rgb * cc.rgb / lum;
        let vis = smoothstep(-r, r, tmax - tc);
        let gc = (hot * core + cc.rgb * body + mix(cc.rgb, deep, 0.55) * halo * corona) * fl * (b.w / r) * vis;
        if (tc < fe) { glowFront += gc; } else { c += gc; }
        if (x < 0.6 && vis > 0.5) { glowNear = min(glowNear, max(tc, 0.0)); }
      }
    } else if (k == 1) {
      let b = objs[i * 4 + 1]; let d = objs[i * 4 + 3];
      let ba = b.xyz - a.xyz; let oa = ro - a.xyz;
      let baba = dot(ba, ba); let bard = dot(ba, rd); let baoa = dot(ba, oa); let rdoa = dot(rd, oa);
      let den = baba - bard * bard;
      var s = 0.0;
      if (den > 1e-6) { s = (baoa - rdoa * bard) / den; }
      s = clamp(s, 0.0, 1.0);
      let t = max(s * bard - rdoa, 0.0);
      let q = ro + rd * t - a.xyz - ba * s;
      let w2 = b.w * b.w;
      let g = w2 / (dot(q, q) + w2);
      var j = 1.0;
      if ((s <= 0.0 && d.z > 0.5) || (s >= 1.0 && d.w > 0.5)) { j = 0.5; }
      let vis = smoothstep(-b.w, b.w, tmax - t);
      var prof = g * g * 1.6 + 0.05 * g;
      if (objs[i * 4 + 2].w > 0.5) {
        // A thread: a hair of a core inside a faint sheath, the trail a light leaves when it moves.
        let g2 = w2 * 0.04 / (dot(q, q) + w2 * 0.04);
        prof = g2 * g2 * 2.2 + g * g * 0.22 + 0.02 * g;
      }
      let gc = objs[i * 4 + 2].rgb * mix(d.x, d.y, s) * prof * vis * j;
      if (t < fe) { glowFront += gc; } else { c += gc; }
      if (g > 0.2 && vis > 0.5 && mix(d.x, d.y, s) > 0.0) { glowNear = min(glowNear, t); }
    } else if (k == 8) {
      // A beam: light in a cone of haze from a to b, .w wide at a and c.w wide at b. What reaches the eye from a
      // stretch of it is the light there (thinning as the cone widens) times the haze the ray crosses inside it
      // (more the nearer the ray runs to the beam's own line) times how haze throws light on toward the eye.
      let b = objs[i * 4 + 1]; let cc = objs[i * 4 + 2]; let d = objs[i * 4 + 3];
      let ba = b.xyz - a.xyz; let len = max(length(ba), 1e-3); let ax = ba / len;
      let oa = ro - a.xyz;
      let bard = dot(ax, rd); let baoa = dot(ax, oa); let rdoa = dot(rd, oa);
      let den = 1.0 - bard * bard;
      var s = 0.0;
      if (den > 1e-5) { s = (baoa - rdoa * bard) / den; }
      s = clamp(s, 0.0, len);
      let t = max(s * bard - rdoa, 0.0);
      let q = ro + rd * t - a.xyz - ax * s;
      let w = mix(b.w, cc.w, s / len);
      var xa = length(q) / w;
      if (xa > 9.0 && d.y > 0.5) { continue; }
      let thick = min(inverseSqrt(max(den, 1e-4)), 9.0);
      let pc = a.xyz + ax * s;
      var prof = 0.0;
      var tdep = 1.0;
      if (d.y > 0.5) {
        // A column: a white-hot line in a body of rising filaments that shimmers like air over a fire.
        let sgn = select(-1.0, 1.0, dot(q, cross(ax, rd)) > 0.0);
        let along = s / w;
        xa = xa * sgn + 0.22 * (n2(vec2f(along * 0.07 - tt * 0.8, d.z)).r - 0.5) * smoothstep(0.0, 6.0, along);
        let f1 = n2(vec2f(xa * 0.09 + d.z, along * 0.022 - tt * 0.3)).g;
        let f2 = n2(vec2f(xa * 0.31 + 0.4, along * 0.085 - tt * 0.75)).b;
        prof = exp(-xa * xa) * (0.35 + 1.9 * f1 * f2 + 0.5 * f1) + 1.8 * exp(-xa * xa * 30.0) + 0.05 / (1.0 + xa * xa * 0.3);
      } else {
        // Haze is uneven and stays where it is: the beam sweeps through it.
        let hz = 0.62 + 0.5 * n2(pc.xz / 210.0 + vec2f(pc.y / 120.0, tt * 0.004)).r + 0.3 * (n2(pc.xz / 47.0 + vec2f(tt * 0.01, pc.y / 31.0)).g - 0.5);
        // The light summed along the stretch of the ray that lies in the cone (it thins as the cone's area grows),
        // which holds seen from the side, down its length and from inside it alike. That stretch is where the ray
        // is within 2.3 widths of the axis, between the lens and the end.
        let g = (cc.w - b.w) / len;
        let op = oa - ax * baoa; let dp = rd - ax * bard;
        let A = b.w + g * baoa; let Bc = g * bard;
        let qa = den - 5.29 * Bc * Bc; let qb = dot(op, dp) - 5.29 * A * Bc; let qc = dot(op, op) - 5.29 * A * A;
        var ta = 0.0; var tb = tmax;
        if (abs(bard) > 1e-5) {
          let s0 = -baoa / bard; let s1 = (len - baoa) / bard;
          ta = max(ta, min(s0, s1)); tb = min(tb, max(s0, s1));
        } else if (baoa < 0.0 || baoa > len) { continue; }
        if (qa > 1e-6) {
          let disc = qb * qb - qa * qc;
          if (disc <= 0.0) { continue; }
          let sq = sqrt(disc);
          ta = max(ta, (-qb - sq) / qa); tb = min(tb, (-qb + sq) / qa);
        }
        if (tb <= ta) { continue; }
        var sum = 0.0; var tw = 0.0;
        let dt = (tb - ta) / 8.0;
        let jit = hash12(rd.xz * 4096.0 + rd.y * 977.0);
        for (var j = 0; j < 8; j++) {
          let pj = oa + rd * (ta + (f32(j) + jit) * dt);
          let sj = dot(pj, ax);
          let wj = b.w + g * clamp(sj, 0.0, len);
          let cj = exp(-(dot(pj, pj) - sj * sj) / (wj * wj)) * (b.w * b.w / (wj * wj)) * mix(1.0, d.x, sj / len) * smoothstep(len, len * 0.55, sj) * min(dt, 6.0 * wj);
          sum += cj; tw += cj * sat((fe - ta - (f32(j) + jit) * dt) / (2.0 * dt) + 0.5);
        }
        // The share of it that lies in front of the clouds.
        if (sum > 1e-6) { tdep = tw / sum; }
        sum *= 0.56 / b.w;
        // Haze lit this brightly also hides what is behind it: a long look down the beam saturates, it does not blow out.
        prof = (1.0 - exp(-sum * hz * (0.6 + 0.4 * objHg(dot(ax, -rd), 0.35)) * 2.2)) * 0.45;
      }
      var gain = 1.0;
      if (d.y > 0.5) { gain = (b.w / w) * thick * mix(1.0, d.x, s / len) * smoothstep(-w, w, tmax - t); }
      let fade = gain; let vis = 1.0;
      let gc = cc.rgb * prof * gain;
      if (d.y > 0.5) { if (t < fe) { glowFront += gc; } else { c += gc; } } else { glowFront += gc * tdep; c += gc * (1.0 - tdep); }
      if (abs(xa) < 0.7 && vis > 0.5 && fade > 0.05) { glowNear = min(glowNear, t); }
    } else if (k == 5) {
      // A device's beacons (small lights along its height, which give it its size) and the mist lying at its foot,
      // lit by the sky and by the device.
      let b = objs[i * 4 + 1]; let cc = objs[i * 4 + 2];
      let S = b.y; let dk = i32(b.z + 0.5);
      let ctr = a.xyz + vec3f(0.0, 1.3 * S, 0.0);
      let oc = ctr - ro; let tcc = dot(oc, rd);
      let Rb = 3.9 * S;
      if (tcc < -Rb || dot(oc, oc) - tcc * tcc > Rb * Rb) { continue; }
      let hue = cc.rgb / max(cc.r, 1e-5);
      let nb = beaconCount(dk);
      for (var j = 0; j < nb; j++) {
        let bl = beaconAt(dk, j);
        let bxz = rot2(-b.x) * bl.xz;
        let ob = a.xyz + vec3f(bxz.x, bl.y, bxz.y) * S - ro;
        let tb = dot(ob, rd);
        if (tb < 0.0) { continue; }
        let r = max(0.008 * S, 0.75 * tb * pa);
        let g = r * r / (max(dot(ob, ob) - tb * tb, 0.0) + r * r);
        var lit = 0.6 + 0.4 * sin(tt * 1.3 + f32(j) * 1.9 + f32(i) * 0.7);
        if (bl.w > 0.5) {
          let ph = fract(tt * 0.4 + f32(i) * 0.37);
          lit = 0.2 + 2.6 * (exp(-pow((ph - 0.1) / 0.035, 2.0)) + exp(-pow((ph - 0.25) / 0.035, 2.0)));
        }
        let vis = smoothstep(-0.03 * S, 0.01 * S, tmax - tb);
        let gc = hue * (g * g * 1.6 + 0.03 * g) * lit * (0.35 + 0.65 * b.w) * 0.2 * vis;
        if (tb < fe) { glowFront += gc; } else { c += gc; }
      }
      let lh2 = dot(rd.xz, rd.xz);
      if (lh2 > 1e-4) {
        let o2 = a.xz - ro.xz;
        let th = dot(o2, rd.xz) / lh2;
        if (th > 0.0) {
          let Rm = 2.1 * S; let hm = 0.2 * S;
          let lh = sqrt(lh2);
          let dh2 = max(dot(o2, o2) - th * th * lh2, 0.0);
          let pm = ro + rd * th;
          let ym = pm.y - a.y;
          let wsp = 0.25 + 0.9 * n2(pm.xz / (7.0 * S) + vec2f(tt * 0.003, 0.0)).r + 0.7 * (n2(vec2f(pm.x + pm.z, pm.y * 2.5) / (2.6 * S) - vec2f(tt * 0.005, 0.0)).g - 0.5);
          let dens = exp(-dh2 / (Rm * Rm)) * exp(-max(ym, 0.0) / hm) * max(wsp, 0.0);
          let vis = sat(0.5 + (tmax - th) * lh / (Rm * 1.3));
          let mc = auroraAmb() * 1.3 + skyAmb() * 0.35 + cc.rgb * b.w * 0.6;
          let gc = mc * (1.0 - exp(-dens * Rm * 1.77 / lh * 0.0032)) * vis;
          if (th < fe) { glowFront += gc; } else { c += gc; }
        }
      }
    }
  }
  return c;
}

`;

/** Scene pass: the solid forms (signed distances), their tracing, normals and materials, and the dome's glass. */
export const OBJECT_SOLIDS = /* wgsl */ `
// ---- solid forms (signed distances)
fn rot2(a: f32) -> mat2x2f { let c = cos(a); let s = sin(a); return mat2x2f(c, s, -s, c); }
fn sdBox(p: vec3f, b: vec3f, r: f32) -> f32 { let q = abs(p) - b + r; return length(max(q, vec3f(0.0))) + min(max(q.x, max(q.y, q.z)), 0.0) - r; }
fn sdBox2(p: vec2f, b: vec2f) -> f32 { let q = abs(p) - b; return length(max(q, vec2f(0.0))) + min(max(q.x, q.y), 0.0); }
fn sdCylY(p: vec3f, r: f32, h: f32) -> f32 { let d = abs(vec2f(length(p.xz), p.y)) - vec2f(r, h); return min(max(d.x, d.y), 0.0) + length(max(d, vec2f(0.0))); }
fn sdCylZ(p: vec3f, r: f32, h: f32) -> f32 { let d = abs(vec2f(length(p.xy), p.z)) - vec2f(r, h); return min(max(d.x, d.y), 0.0) + length(max(d, vec2f(0.0))); }
fn sdCap(p: vec3f, a: vec3f, b: vec3f, r: f32) -> f32 { let pa = p - a; let ba = b - a; return length(pa - ba * clamp(dot(pa, ba) / dot(ba, ba), 0.0, 1.0)) - r; }
fn rayBox(ro: vec3f, rd: vec3f, b: vec3f) -> vec2f {
  let inv = 1.0 / select(rd, vec3f(1e-6), abs(rd) < vec3f(1e-6));
  let t0 = (-b - ro) * inv; let t1 = (b - ro) * inv;
  let tn = min(t0, t1); let tf = max(t0, t1);
  let n = max(max(tn.x, tn.y), tn.z); let f = min(min(tf.x, tf.y), tf.z);
  if (n > f || f < 0.0) { return vec2f(1.0, -1.0); }
  return vec2f(n, f);
}
// Whether the form being marched is near enough (or the frame offline) for its finest parts: rigging, stanchions.
var<private> lodFine: bool = false;
// The distance along the eye's path to the point being shaded: \`objNormal\` sets it, the materials read it for the
// pixel's footprint.
var<private> shadeT: f32 = 0.0;

// ---- patterns, averaged over a pixel
// How much of [x - w/2, x + w/2] a train of pulses covers: one each whole x, on for its first \`duty\`.
fn pulseI(x: f32, duty: f32) -> f32 { return floor(x) * duty + min(fract(x), duty); }
fn pulse(x: f32, duty: f32, w: f32) -> f32 { let h = max(w, 1e-4) * 0.5; return (pulseI(x + h, duty) - pulseI(x - h, duty)) / (2.0 * h); }
// Lines hw to each side of every whole x.
fn aaLine(x: f32, hw: f32, w: f32) -> f32 { return pulse(x + hw, 2.0 * hw, w); }
// Whether x lies in [a, b], with an edge w wide.
fn aaIn(x: f32, a: f32, b: f32, w: f32) -> f32 { let k = max(w, 1e-5); return sat((x - a) / k + 0.5) * sat((b - x) / k + 0.5); }

fn spireSDF(q: vec3f, H: f32, R: f32, form: f32) -> f32 {
  let y = q.y;
  let tip = sat((H - y) / (0.16 * H));
  let r = R * (1.0 - 0.45 * sat(y / H)) * sqrt(tip);
  let xz = rot2(y * 0.002) * q.xz;
  let k = vec3f(-0.8660254, 0.5, 0.57735);
  var p2 = abs(xz);
  p2 -= 2.0 * min(dot(k.xy, p2), 0.0) * k.xy;
  let dh = length(p2 - vec2f(clamp(p2.x, -k.z * r, k.z * r), r)) * sign(p2.y - r);
  return max(dh * 0.7, max(-y, y - H * form));
}

// ---- the devices: monoliths, a unit of their own space \`size\` metres, standing on y = 0 and facing +z
fn devLocal(i: i32, p: vec3f) -> vec3f {
  let a = objs[i * 4]; let b = objs[i * 4 + 1];
  let q = (p - a.xyz) / b.y;
  let xz = rot2(b.x) * q.xz;
  return vec3f(xz.x, q.y, xz.y);
}
// A slab leaning back about the x axis through \`piv\`: .x across it, .y up its face, .z out of its face.
fn leanTo(q: vec3f, piv: vec3f, sn: f32, cs: f32) -> vec3f { let d = q - piv; return vec3f(d.x, d.y * sn - d.z * cs, d.y * cs + d.z * sn); }
const BOARD_PIV = vec3f(0.0, 0.14, 0.62);
const CHIP_PIV = vec3f(0.0, 0.2, 0.12);
fn boardLocal(q: vec3f) -> vec3f { let l = leanTo(q, BOARD_PIV, 0.819, 0.574); return vec3f(l.x, l.y - 1.15, l.z); }
fn chipLocal(q: vec3f) -> vec3f { let l = leanTo(q, CHIP_PIV, 0.985, 0.17); return vec3f(l.x, l.y - 1.0, l.z); }
// The box each device fits in: its centre and half size.
fn devBoxC(kind: i32) -> vec3f {
  if (kind == 0) { return vec3f(0.0, 2.3, 0.0); }
  if (kind == 1) { return vec3f(0.0, 1.1, 0.0); }
  if (kind == 2) { return vec3f(0.0, 0.71, 0.0); }
  if (kind == 3) { return vec3f(0.0, 1.09, -0.045); }
  return vec3f(0.0, 1.11, 0.0);
}
fn devBoxH(kind: i32) -> vec3f {
  if (kind == 0) { return vec3f(0.6, 2.31, 0.6); }
  if (kind == 1) { return vec3f(1.54, 1.11, 0.44); }
  if (kind == 2) { return vec3f(1.47, 0.72, 0.44); }
  if (kind == 3) { return vec3f(1.33, 1.1, 0.84); }
  return vec3f(1.18, 1.12, 0.44);
}
// The server: a tower of rack levels on a stepped plinth, a spine channel up its front and back, a crown and mast.
fn serverSDF(q: vec3f) -> f32 {
  var d = sdBox(q - vec3f(0.0, 0.03, 0.0), vec3f(0.57, 0.03, 0.57), 0.008);
  d = min(d, sdBox(q - vec3f(0.0, 0.08, 0.0), vec3f(0.47, 0.03, 0.47), 0.006));
  var b = sdBox(q - vec3f(0.0, 2.0, 0.0), vec3f(0.4, 1.9, 0.4), 0.012);
  let yy = q.y - 0.1; let lv = yy - 0.2 * round(yy / 0.2);
  b = max(b, -max(abs(lv) - 0.008, 0.384 - max(abs(q.x), abs(q.z))));
  b = max(b, -sdBox2(vec2f(q.x, abs(q.z) - 0.4), vec2f(0.045, 0.03)));
  d = min(d, b);
  d = min(d, sdBox(q - vec3f(0.0, 3.95, 0.0), vec3f(0.3, 0.05, 0.3), 0.008));
  d = min(d, sdBox(q - vec3f(0.0, 4.035, 0.0), vec3f(0.12, 0.04, 0.12), 0.006));
  d = min(d, sdCylY(q - vec3f(0.0, 4.31, 0.0), 0.011, 0.25));
  return d;
}
// The desktop: a vast thin slab of screen standing in a slot along a stepped plinth.
fn deskSDF(q: vec3f) -> f32 {
  var d = sdBox(q - vec3f(0.0, 0.04, 0.0), vec3f(1.25, 0.04, 0.4), 0.01);
  d = min(d, sdBox(q - vec3f(0.0, 0.115, 0.0), vec3f(1.05, 0.035, 0.28), 0.008));
  d = min(d, sdBox(q - vec3f(0.0, 0.19, 0.0), vec3f(0.9, 0.04, 0.09), 0.01));
  var s = sdBox(q - vec3f(0.0, 1.2, 0.0), vec3f(1.5, 0.98, 0.035), 0.012);
  s = max(s, -sdBox(q - vec3f(0.0, 1.2, 0.038), vec3f(1.46, 0.94, 0.008), 0.0));
  return min(d, s);
}
// The GPU: a long finned block on two skids, a shroud over its face with three fan wells, a bracket at one end and
// its edge connector hanging beneath.
fn gpuSDF(q: vec3f) -> f32 {
  var d = sdBox(vec3f(abs(q.x) - 0.95, q.y - 0.07, q.z), vec3f(0.14, 0.07, 0.4), 0.012);
  d = min(d, sdBox(q - vec3f(0.0, 0.72, -0.01), vec3f(1.36, 0.56, 0.3), 0.01));
  var sh = sdBox(q - vec3f(0.0, 0.72, 0.335), vec3f(1.4, 0.6, 0.045), 0.02);
  let fx = vec3f(q.x - 0.9 * clamp(round(q.x / 0.9), -1.0, 1.0), q.y - 0.72, q.z - 0.38);
  sh = max(sh, -sdCylZ(fx, 0.4, 0.09));
  sh = min(sh, sdCylZ(fx + vec3f(0.0, 0.0, 0.055), 0.09, 0.035) - 0.004);
  d = min(d, sh);
  d = min(d, sdBox(q - vec3f(0.0, 0.72, -0.325), vec3f(1.38, 0.58, 0.02), 0.008));
  d = min(d, sdBox(q - vec3f(-1.42, 0.7, 0.0), vec3f(0.014, 0.68, 0.4), 0.004));
  d = min(d, sdBox(q - vec3f(0.25, 0.11, 0.0), vec3f(0.5, 0.06, 0.012), 0.004));
  return d;
}
// The firmware board: a plateau leaning back on a buttress, its parts standing off it like a city's blocks.
fn boardSDF(q: vec3f) -> f32 {
  var d = sdBox(q - vec3f(0.0, 0.06, -0.05), vec3f(1.3, 0.06, 0.8), 0.01);
  let m = boardLocal(q);
  d = min(d, max(max(m.z + 0.03, -q.y), max(abs(q.x) - 1.05, -q.z - 0.72)));
  d = min(d, sdBox(m + vec3f(0.0, 0.0, 0.015), vec3f(1.25, 1.15, 0.015), 0.004));
  if (m.z > 0.24) { return min(d, m.z - 0.16); }
  d = min(d, sdBox(m - vec3f(0.22, 0.12, 0.035), vec3f(0.3, 0.3, 0.035), 0.006));
  d = min(d, sdBox(vec3f(m.x + 0.62, abs(m.y - 0.38) - 0.17, m.z - 0.02), vec3f(0.17, 0.1, 0.02), 0.004));
  d = min(d, sdBox(m - vec3f(0.82, 0.72, 0.03), vec3f(0.13, 0.06, 0.03), 0.02));
  d = min(d, sdBox(m - vec3f(-0.72, -0.82, 0.05), vec3f(0.32, 0.09, 0.05), 0.006));
  let cx = m.x - 0.62 - 0.19 * clamp(round((m.x - 0.62) / 0.19), 0.0, 2.0);
  d = min(d, sdCylZ(vec3f(cx, m.y + 0.5, m.z - 0.07), 0.066, 0.066) - 0.004);
  d = min(d, sdBox(vec3f(abs(m.x - 0.2) - 0.13, m.y + 0.5, m.z - 0.035), vec3f(0.09, 0.09, 0.035), 0.012));
  let px = m.x - 0.07 * clamp(round(m.x / 0.07), -14.0, 14.0);
  d = min(d, sdBox(vec3f(px, abs(m.y - 0.98) - 0.035, m.z - 0.075), vec3f(0.01, 0.01, 0.075), 0.002));
  d = min(d, sdBox(m - vec3f(0.0, 0.98, 0.018), vec3f(1.03, 0.075, 0.018), 0.004));
  return d;
}
// The neural chip: a square package standing like a stele in a socket's jaw, a stiffener ring, the die proud of it.
fn chipSDF(q: vec3f) -> f32 {
  var d = sdBox(q - vec3f(0.0, 0.05, 0.0), vec3f(1.16, 0.05, 0.38), 0.01);
  d = min(d, sdBox(q - vec3f(0.0, 0.17, 0.08), vec3f(1.07, 0.08, 0.17), 0.012));
  let m = chipLocal(q);
  d = min(d, sdBox(m + vec3f(0.0, 0.0, 0.03), vec3f(1.0, 1.0, 0.03), 0.008));
  d = min(d, max(sdBox(m - vec3f(0.0, 0.0, 0.012), vec3f(0.93, 0.93, 0.012), 0.004), -sdBox2(m.xy, vec2f(0.76))));
  d = min(d, sdBox(m - vec3f(0.0, 0.0, 0.022), vec3f(0.62, 0.62, 0.022), 0.003));
  return d;
}
fn devSDF(q: vec3f, kind: i32) -> f32 {
  if (kind == 0) { return serverSDF(q); }
  if (kind == 1) { return deskSDF(q); }
  if (kind == 2) { return gpuSDF(q); }
  if (kind == 3) { return boardSDF(q); }
  return chipSDF(q);
}

// ---- the ship: a small gaff-rigged smack, a unit a metre at size 1; +x the bow, y = 0 the waterline
fn hullHalf(x: f32) -> f32 {
  let f = sat((x + 7.2) / 14.6);
  let aft = mix(0.7, 1.0, smoothstep(0.0, 0.36, f));
  let fore = pow(sat(1.0 - (f - 0.36) / 0.64), 0.6);
  return 2.3 * select(aft, fore, f > 0.36) + 0.03;
}
fn deckY(x: f32) -> f32 { return 1.2 + 0.011 * x * x + 0.05 * x; }
// .x the distance, .y the part: 1 hull, 2 wheelhouse, 3 spars, 4 sail, 5 rigging.
fn shipParts(q: vec3f) -> vec2f {
  let w = hullHalf(q.x); let dk = deckY(q.x);
  let keel = -1.25 + 0.012 * max(q.x, 0.0) * max(q.x, 0.0);
  let sec = pow(sat((q.y - keel) / (dk - keel)), 0.5);
  var hull = max(abs(q.z) - w * (0.14 + 0.86 * sec), max(q.y - dk, keel - q.y));
  hull = max(hull, abs(q.x - 0.1) - 7.3);
  hull = max(hull, -max(max(abs(q.z) - (w - 0.14), dk - 0.5 - q.y), abs(q.x - 0.2) - 6.95));
  var r = vec2f(hull * 0.6, 1.0);
  let dc = deckY(-3.9) - 0.5;
  var cab = sdBox(q - vec3f(-3.9, dc + 0.95, 0.0), vec3f(1.25, 0.95, 1.0), 0.1);
  cab = min(cab, sdBox(q - vec3f(-3.8, dc + 1.95, 0.0), vec3f(1.5, 0.05, 1.22), 0.04));
  if (cab < r.x) { r = vec2f(cab, 2.0); }
  var spar = sdCylY(q - vec3f(1.6, 6.9, 0.0), 0.13 - 0.004 * q.y, 5.5) * 0.95;
  spar = min(spar, sdCap(q, vec3f(1.6, 3.4, 0.0), vec3f(-2.5, 3.2, 0.0), 0.085));
  spar = min(spar, sdCap(q, vec3f(1.6, 8.7, 0.0), vec3f(-1.6, 10.7, 0.0), 0.065));
  spar = min(spar, sdCap(q, vec3f(6.6, deckY(6.6), 0.0), vec3f(9.0, 3.0, 0.0), 0.075));
  if (spar < r.x) { r = vec2f(spar, 3.0); }
  // The mainsail, reefed: a quad between mast, boom and gaff, bellied to leeward.
  let p2 = q.xy;
  var sq = max(p2.x - 1.48, -(p2.y - 3.55 - (1.48 - p2.x) * -0.05));
  sq = max(sq, dot(p2 - vec2f(1.48, 8.6), normalize(vec2f(-2.0, 3.1))));
  sq = max(sq, dot(p2 - vec2f(-2.35, 3.4), normalize(vec2f(-7.1, 0.85))));
  let belly = 0.3 * sat(1.0 + sq * 0.6) * sat((1.48 - p2.x) * 0.5);
  let sail = max(sq, abs(q.z - belly) - 0.035) * 0.8;
  if (sail < r.x) { r = vec2f(sail, 4.0); }
  if (lodFine) {
    var rig = sdCap(q, vec3f(1.6, 12.3, 0.0), vec3f(9.0, 3.0, 0.0), 0.03);
    rig = min(rig, sdCap(vec3f(q.x, q.y, abs(q.z)), vec3f(1.6, 11.2, 0.0), vec3f(0.9, deckY(0.9), 2.25), 0.03));
    rig = min(rig, sdCap(vec3f(q.x, q.y, abs(q.z)), vec3f(1.6, 11.2, 0.0), vec3f(2.4, deckY(2.4), 2.2), 0.03));
    rig = min(rig, sdCap(q, vec3f(1.6, 12.3, 0.0), vec3f(-2.5, 3.2, 0.0), 0.025));
    rig = min(rig, sdCap(q, vec3f(-1.6, 10.7, 0.0), vec3f(-6.9, deckY(-6.9), 0.0), 0.025));
    if (rig < r.x) { r = vec2f(rig, 5.0); }
  }
  return r;
}
fn shipLocal(i: i32, p: vec3f) -> vec3f {
  let a = objs[i * 4]; let b = objs[i * 4 + 1];
  var q = (p - a.xyz) / b.w;
  let xz = rot2(b.x) * q.xz; q = vec3f(xz.x, q.y, xz.y);
  let xy = rot2(b.y) * q.xy; q = vec3f(xy.x, xy.y, q.z);
  let zy = rot2(b.z) * q.zy; q = vec3f(q.x, zy.y, zy.x);
  return q;
}

// ---- the lighthouse: a round stone tower H tall and R across at its foot, flaring to its plinth, a coved gallery
// with its rail, the lantern room and its cupola; on a rough rock of radius rock when it stands in the sea.
fn towerR(y: f32, R: f32) -> f32 { let k = 1.0 - sat(y / 0.78); return R * (0.6 + 0.4 * k * k * (0.5 + 0.5 * k)); }
fn towerSDF(q: vec3f, H: f32, R: f32, rock: f32) -> f32 {
  let y = q.y / H;
  let rr = length(q.xz);
  var d = max(rr - towerR(y, R), abs(q.y - H * 0.39) - H * 0.39);
  d = min(d, max(rr - R * 1.2, abs(q.y - H * 0.01) - H * 0.024));
  d = min(d, max(rr - R * 1.1, abs(q.y - H * 0.04) - H * 0.008));
  // String courses: three bands of dressed stone standing proud of the shaft, which give it its storeys.
  let sy = H * 0.18 * clamp(round(y / 0.18), 1.0, 3.0);
  d = min(d, max(rr - towerR(y, R) - R * 0.035, abs(q.y - sy) - H * 0.006));
  let cv = sat((y - 0.75) / 0.05);
  d = min(d, max(rr - R * (0.6 + 0.36 * cv * cv), abs(q.y - H * 0.775) - H * 0.025));
  d = min(d, max(rr - R * 1.0, abs(q.y - H * 0.806) - H * 0.006));
  d = min(d, length(vec2f(rr - R * 0.95, q.y - H * 0.846)) - H * 0.0028);
  if (lodFine) {
    let sec = 6.2832 / 20.0;
    let an = atan2(q.z, q.x); let a2 = an - sec * round(an / sec);
    d = min(d, max(length(vec2f(cos(a2) * rr - R * 0.95, sin(a2) * rr)) - H * 0.002, abs(q.y - H * 0.829) - H * 0.017));
    d = min(d, length(vec2f(rr - R * 0.95, q.y - H * 0.828)) - H * 0.0016);
  }
  d = min(d, max(rr - R * 0.52, abs(q.y - H * 0.83) - H * 0.02));
  d = min(d, max(rr - R * 0.45, abs(q.y - H * 0.895) - H * 0.047));
  d = min(d, max(rr - R * 0.55, abs(q.y - H * 0.945) - H * 0.005));
  let ro = R * 0.52; let rh = H * 0.045;
  d = min(d, max((length(vec2f(rr / ro, (q.y - H * 0.95) / rh)) - 1.0) * min(ro, rh), H * 0.95 - q.y));
  d = min(d, length(vec3f(q.x, q.y - H * 1.0, q.z)) - H * 0.009);
  d = min(d, max(rr - H * 0.0016, abs(q.y - H * 1.025) - H * 0.022));
  if (rock > 0.0) {
    let rn = n2(q.xz / rock * 0.35).r + 0.5 * n2(q.xz / rock * 1.1 + q.y / rock * 0.6).g;
    d = min(d, length(q * vec3f(1.0, 2.2, 1.0) + vec3f(0.0, rock * 0.9, 0.0)) / 2.2 - rock + 0.22 * rock * rn);
  }
  return d;
}
fn objSDF(i: i32, p: vec3f) -> f32 {
  let a = objs[i * 4]; let k = i32(a.w + 0.5);
  if (k == 2) { let b = objs[i * 4 + 1]; return spireSDF(p - a.xyz, b.x, b.y, b.z); }
  if (k == 4) { return shipParts(shipLocal(i, p)).x * objs[i * 4 + 1].w * 0.85; }
  if (k == 6) { let b = objs[i * 4 + 1]; return towerSDF(p - a.xyz, b.x, b.y, b.z) * 0.85; }
  return devSDF(devLocal(i, p), i32(objs[i * 4 + 1].z + 0.5)) * objs[i * 4 + 1].y;
}
fn objBound(i: i32) -> vec4f {
  let a = objs[i * 4]; let b = objs[i * 4 + 1]; let k = i32(a.w + 0.5);
  if (k == 2) { return vec4f(a.xyz + vec3f(0.0, b.x * b.z * 0.5, 0.0), b.x * b.z * 0.5 + b.y * 1.5); }
  if (k == 4) { return vec4f(a.xyz + vec3f(0.0, 5.3 * b.w, 0.0), 11.5 * b.w); }
  return vec4f(a.xyz + vec3f(0.0, b.x * 0.5, 0.0), b.x * 0.56 + b.y * 1.2 + b.z * 1.2);
}
fn traceSolids(ro: vec3f, rd: vec3f, tmax: f32) -> vec2f {
  var best = vec2f(tmax, -1.0);
  let n = i32(u.v[16].x);
  let steps = select(96, 200, hq());
  for (var i = 0; i < n; i++) {
    let a = objs[i * 4];
    let k = i32(a.w + 0.5);
    if (k != 2 && k != 4 && k != 5 && k != 6) { continue; }
    if (k == 5) {
      // A device is marched in its own space, inside its own box.
      let b = objs[i * 4 + 1];
      let kind = i32(b.z + 0.5);
      let lro = devLocal(i, ro);
      let dxz = rot2(b.x) * rd.xz;
      let lrd = vec3f(dxz.x, rd.y, dxz.y);
      let hit = rayBox(lro - devBoxC(kind), lrd, devBoxH(kind));
      if (hit.y < 0.0 || hit.x * b.y > best.x) { continue; }
      var t = max(hit.x, 0.0);
      let te = min(hit.y, best.x / b.y);
      for (var s = 0; s < steps; s++) {
        let d = devSDF(lro + lrd * t, kind);
        if (d < 0.0004 * t + 0.00002) { if (t * b.y < best.x) { best = vec2f(t * b.y, f32(i)); } break; }
        t += d;
        if (t > te) { break; }
      }
      continue;
    }
    let bs = objBound(i);
    let hit = raySph(ro - bs.xyz, rd, bs.w);
    if (hit.y < 0.0 || hit.x > best.x) { continue; }
    var t = max(hit.x, 0.0);
    let te = min(hit.y, best.x);
    lodFine = hq() || t < select(260.0, 420.0, k == 4);
    for (var s = 0; s < steps; s++) {
      let d = objSDF(i, ro + rd * t);
      if (d < 0.0006 * t + 0.002) { if (t < best.x) { best = vec2f(t, f32(i)); } break; }
      t += d;
      if (t > te) { break; }
    }
  }
  return best;
}
fn objNormal(i: i32, p: vec3f, t: f32) -> vec3f {
  shadeT = t;
  let kk = i32(objs[i * 4].w + 0.5);
  lodFine = hq() || t < select(260.0, 420.0, kk == 4);
  let e = select(0.0005, 0.00025, hq()) * t + 0.003;
  let k = vec2f(1.0, -1.0);
  return normalize(k.xyy * objSDF(i, p + k.xyy * e) + k.yyx * objSDF(i, p + k.yyx * e) + k.yxy * objSDF(i, p + k.yxy * e) + k.xxx * objSDF(i, p + k.xxx * e));
}

// ---- materials
// A surface: its colour, roughness, how metallic, what it emits, its normal and how much of the sky it still sees.
struct ObjMat { base: vec3f, rough: f32, metal: f32, em: vec3f, n: vec3f, occ: f32 }
fn ggxD(nh: f32, a: f32) -> f32 { let a2 = a * a; let d = nh * nh * (a2 - 1.0) + 1.0; return a2 / (PI * d * d); }
// The sun or moon (cut by \`shadow\`), the sky and aurora, the Batch's lights and the lightning on a surface, and the
// sky mirrored in it.
fn shadeObjMat(m: ObjMat, p: vec3f, rd: vec3f, shadow: f32) -> vec3f {
  let n = m.n; let s = sunDir();
  let cosv = max(dot(n, -rd), 1e-3);
  let f0 = mix(vec3f(0.04), m.base, m.metal);
  let F = f0 + (1.0 - f0) * pow(1.0 - cosv, 5.0);
  let dif = m.base * (1.0 - m.metal);
  let a = max(m.rough * m.rough, 0.015);
  let al = max(a, 0.07);
  let sun = sunColorAt(p) * shadow;
  let ndl = max(dot(n, s), 0.0);
  let amb = (skyAmb() * (0.5 + 0.5 * n.y) + auroraAmb() * 2.0) * m.occ;
  var c = dif * (sun * ndl + amb);
  c += sun * F * min(ggxD(max(dot(n, normalize(s - rd)), 0.0), a), 50.0) * ndl * 0.25;
  let nl = i32(u.v[16].y);
  for (var i = 0; i < nl; i++) {
    let l = lightAt(i, p); let d2 = dot(l.xyz, l.xyz);
    let ln = l.xyz * inverseSqrt(max(d2, 1e-4));
    let nd = max(dot(n, ln), 0.0);
    c += u.v[33 + i * 3].rgb / (d2 + l.w * l.w) * (dif * (nd * 0.85 + 0.15) + F * min(ggxD(max(dot(n, normalize(ln - rd)), 0.0), al), 20.0) * nd * 0.25);
  }
  let f = u.v[12];
  if (f.w > 0.0) {
    let l = f.xyz - p; let d2 = dot(l, l); let ln = l * inverseSqrt(d2);
    let nd = max(dot(n, ln), 0.0);
    c += vec3f(0.75, 0.8, 1.0) * f.w * 4e5 / (d2 + 1e4) * (dif * (nd * 0.8 + 0.2) + F * min(ggxD(max(dot(n, normalize(ln - rd)), 0.0), al), 20.0) * nd * 0.25);
  }
  let r = normalize(mix(reflect(rd, n), n, m.rough * m.rough));
  // What lies below the horizon mirrors the sky, dimmer: water, or ground.
  let env = envColor(normalize(vec3f(r.x, abs(r.y) + 0.02, r.z))) * mix(1.0, 0.3, smoothstep(0.05, -0.2, r.y));
  c += F * env * (1.0 - 0.7 * m.rough) * m.occ;
  return c + m.em;
}
// How lit a part at height y (0 its foot, 1 its top) is while light climbs the device: .x the light, .y the bright
// front of it on its way up.
fn wakeAt(y: f32, wake: f32) -> vec2f {
  let f = wake * 1.14 - 0.05;
  return vec2f(smoothstep(f, f - 0.05, y), exp(-pow((y - f) / 0.022, 2.0)) * smoothstep(0.0, 0.06, wake) * smoothstep(1.0, 0.9, wake));
}
// A device still forming: its light sweeps up through it in bands and drops out here and there, never settling.
fn forming(y: f32, next: bool) -> f32 {
  if (!next) { return 1.0; }
  let t = tnow();
  let band = pow(0.5 + 0.5 * sin(y * 7.0 - t * 1.7), 3.0);
  return (0.16 + 0.84 * band) * mix(0.5, 1.0, step(0.22, hash12(vec2f(floor(y * 23.0), floor(t * 5.0)))));
}
const STONE = vec3f(0.04, 0.04, 0.043);
const GOLD = vec3f(0.9, 0.62, 0.25);
// Plating on a broad face: plates in two sizes between dark seams, each its own shade, a small lit port on a few.
// .x the seams, .y the plate's shade (0..1), .z a port's light.
fn plating(uv: vec2f, big: vec2f, fw: f32, seed: f32) -> vec3f {
  let c = uv / big; let id = floor(c);
  let ns = 1.0 + floor(hash12(id + seed) * 3.0);
  let sz = big / vec2f(ns, 4.0 - ns);
  let c2 = uv / sz; let id2 = floor(c2);
  let seam = max(max(aaLine(c.x, 0.0022 / big.x, fw / big.x), aaLine(c.y, 0.0022 / big.y, fw / big.y)), 0.6 * max(aaLine(c2.x, 0.0013 / sz.x, fw / sz.x), aaLine(c2.y, 0.0013 / sz.y, fw / sz.y)));
  let f2 = (c2 - id2) * sz;
  let port = aaIn(f2.x, 0.012, 0.024, fw) * aaIn(f2.y, 0.012, 0.018, fw) * step(0.8, hash12(id2 + seed + 9.0));
  return vec3f(seam, hash12(id2 + seed + 3.0), port);
}
// The lights along a plinth's step, one every few metres: they stay lit while the device sleeps, and are what
// gives it its size.
fn deckLights(x: f32, y: f32, y0: f32, fw: f32) -> f32 { return pulse(x / 0.05, 0.16, fw / 0.05) * aaIn(y, y0, y0 + 0.007, fw); }
// A plinth: honed dark stone in slabs, a row of small lights along the wall at y0.
fn plinthMat(q: vec3f, ln: vec3f, fw: f32, y0: f32, glow: vec3f) -> ObjMat {
  var m = ObjMat(STONE, 0.75, 0.0, vec3f(0.0), ln, 1.0);
  let along = select(q.x, q.z, abs(ln.x) > 0.6);
  let wall = step(abs(ln.y), 0.5);
  m.base *= (1.0 - 0.5 * aaLine(along / 0.2, 0.012, fw / 0.2) * wall) * (0.8 + 0.4 * hash12(vec2f(floor(along / 0.2), floor(q.y / 0.04) + ln.x * 3.0)));
  m.em = glow * deckLights(along, q.y, y0, fw) * wall;
  return m;
}
fn serverMat(q: vec3f, ln: vec3f, fw: f32, wake: f32, next: bool, acc: vec3f) -> ObjMat {
  let t = tnow();
  var m = ObjMat(vec3f(0.028, 0.03, 0.035), 0.36, 0.9, vec3f(0.0), ln, 1.0);
  let idle = 0.35 + 0.65 * wake;
  if (q.y < 0.113) { return plinthMat(q, ln, fw, select(0.03, 0.082, q.y > 0.06), acc * 6.0 * idle); }
  if (q.y > 3.9) {
    // The crown and mast: bare metal, a ring of small lights about the crown.
    m.base = vec3f(0.2, 0.21, 0.23); m.rough = 0.3; m.metal = 1.0;
    m.em = acc * deckLights(select(q.x, q.z, abs(ln.x) > 0.6), q.y, 3.945, fw) * step(abs(ln.y), 0.5) * step(q.y, 4.0) * 6.0 * idle;
    return m;
  }
  let yN = (q.y - 0.1) / 3.8;
  let lev = (q.y - 0.1) / 0.2; let li = floor(lev); let lf = lev - li;
  let wk = wakeAt((li + 0.5) / 19.0, wake);
  let live = wk.x * forming(yN, next);
  let ax = abs(q.x); let az = abs(q.z);
  let pv = hash12(vec2f(li, step(0.6, abs(ln.x)) * 3.0 + step(0.0, ln.x + ln.z)));
  m.rough = 0.26 + 0.16 * pv; m.base *= 0.75 + 0.5 * pv;
  if (abs(ln.z) > 0.6) {
    if (ax < 0.047) {
      // The spine: a dark channel a light climbs, packets of it running up between two rails.
      m.base = vec3f(0.01); m.rough = 0.22; m.metal = 0.6;
      let pk = pulse(q.y / 0.17 - t * 0.9, 0.1, fw / 0.17);
      m.em = acc * (live * (aaIn(ax, 0.027, 0.032, fw) * 2.6 + aaIn(ax, -0.1, 0.007, fw) * pk * 9.0) + wk.y * 24.0);
    } else if (ax > 0.06 && ax < 0.376 && lf > 0.05 && lf < 0.955) {
      if (lf < 0.8) {
        // Sleds: twenty across each bay, eight up each level, a status light on most of them.
        let cx = (ax - 0.06) / 0.0158; let cy = (lf - 0.05) / 0.09375;
        let fx = fw / 0.0158; let fy = fw / 0.01875;
        let id = floor(vec2f(cx, cy)) + vec2f(li * 37.0 + step(0.0, q.x) * 400.0, step(0.0, q.z) * 900.0);
        let face = pulse(cx - 0.05, 0.9, fx) * pulse(cy - 0.07, 0.86, fy);
        let h1 = hash12(id); let h2 = hash12(id + 17.31);
        m.base *= mix(0.25, 0.7 + 0.6 * h2, face);
        m.rough = mix(0.5, m.rough, face);
        m.rough = mix(m.rough, 0.16, pulse(cx - 0.45, 0.4, fx) * pulse(cy - 0.62, 0.2, fy));
        let led = pulse(cx - 0.14, 0.2, fx) * pulse(cy - 0.28, 0.24, fy);
        let blink = step(0.3, hash12(id + floor(t * (0.6 + 3.0 * h2) + h1 * 9.0)));
        let lit = mix(step(h1, 0.5) * blink, 0.22, sat(fx * 1.6 - 0.6));
        let bay = hash12(vec2f(li, step(0.0, q.x) * 5.0 + step(0.0, q.z) * 11.0));
        let load = (0.5 + 0.5 * sin(li * 0.8 - t * 1.2 + step(0.0, q.x) * 1.7)) * (0.15 + 1.5 * bay * bay);
        let lc = mix(acc, acc.r * vec3f(1.0, 0.86, 0.66), step(0.84, h2));
        m.em = lc * led * lit * live * (0.35 + 0.65 * load) * 11.0 + acc * wk.y * 1.2;
      } else if (lf > 0.83) {
        // The level's exhaust: louvres, warm inside.
        let lou = pulse((lf - 0.83) / 0.025, 0.5, fw / 0.005);
        m.base *= mix(0.25, 1.0, lou); m.rough = 0.55;
        m.em = acc * (1.0 - lou) * live * 0.35;
      }
    }
  } else if (abs(ln.x) > 0.6) {
    if (ax < 0.06) { m.base = vec3f(0.012); m.em = acc * live * 0.5; return m; }
    // The flanks: a louvred intake per level between polished piers, a bar of light by its edge, a port here and there.
    if (az < 0.3 && lf > 0.1 && lf < 0.88) {
      m.base *= mix(0.3, 1.0, pulse(q.y / 0.0125, 0.55, fw / 0.0125)) * (1.0 - 0.6 * aaLine(q.z / 0.15, 0.03, fw / 0.15));
      m.rough = 0.62;
    }
    let pl = plating(vec2f(q.z, q.y - 0.1), vec2f(0.4, 0.2), fw, 5.0);
    m.em = acc * (aaIn(az, 0.33, 0.342, fw) * aaIn(lf, 0.25, 0.75, fw / 0.2) * live * 3.0 + pl.z * idle * 5.0);
  }
  return m;
}
// What the desktop shows: the coast at golden hour, the sun low over the sea, the headland and its lighthouse.
// uv.x runs left to right, uv.y from the foot of the picture to its top; w is a pixel of it.
fn picture(uv: vec2f, w: f32) -> vec3f {
  let t = tnow();
  let hz = 0.36;
  let sp = vec2f(0.33, hz + 0.05);
  let ds = length(vec2f((uv.x - sp.x) * 1.55, uv.y - sp.y));
  let g = sat((uv.y - hz) / (1.0 - hz));
  var sky = mix(vec3f(1.0, 0.5, 0.2), vec3f(0.6, 0.42, 0.4), sat(g * 3.2));
  sky = mix(sky, vec3f(0.09, 0.16, 0.34), smoothstep(0.12, 1.0, g));
  sky += vec3f(1.0, 0.6, 0.3) * exp(-ds * 5.0) * 0.9;
  let cn = n2(vec2f(uv.x * 0.9 + t * 0.004, uv.y * 3.4)).r * 0.65 + n2(vec2f(uv.x * 2.6 - t * 0.006, uv.y * 9.0)).g * 0.35;
  let cl = smoothstep(0.5, 0.7, cn) * smoothstep(0.03, 0.22, g) * smoothstep(1.0, 0.55, g);
  sky = mix(sky, mix(vec3f(1.0, 0.45, 0.2), vec3f(0.2, 0.16, 0.25), sat(g * 2.4 + (cn - 0.62) * 3.0)), cl * 0.85);
  sky += vec3f(1.0, 0.85, 0.6) * sat((0.02 - ds) / w + 0.5) * 5.0;
  let dp = sat((hz - uv.y) / hz);
  var sea = mix(vec3f(0.78, 0.43, 0.22), vec3f(0.03, 0.07, 0.12), pow(dp, 0.42));
  let wv = n2(vec2f(uv.x * 9.0 / (0.12 + dp), 0.5 / (0.035 + dp) + t * 0.05)).b;
  sea += vec3f(1.0, 0.7, 0.4) * exp(-pow((uv.x - sp.x) / (0.012 + 0.1 * dp), 2.0)) * smoothstep(0.42, 0.78, wv) * 2.4 * (1.0 - dp * 0.6);
  var c = mix(sky, sea, sat((hz - uv.y) / w + 0.5));
  let hx = uv.x - 0.72;
  let hill = hz + 0.085 * exp(-hx * hx / 0.011) + 0.03 * exp(-pow((uv.x - 0.93) / 0.09, 2.0)) + 0.008 * (n2(vec2f(uv.x * 2.0, 0.3)).r - 0.5) * sat(1.0 - abs(hx) * 3.0);
  var land = sat((hill - uv.y) / w + 0.5) * sat((uv.y - hz + 0.004) / w + 0.5);
  let top = hz + 0.085;
  land = max(land, aaIn(uv.x, 0.7165, 0.7235, w) * aaIn(uv.y, hz, top + 0.062, w));
  c = mix(c, vec3f(0.03, 0.028, 0.04), land);
  let lamp = length(vec2f((uv.x - 0.72) * 1.55, uv.y - top - 0.062));
  c += vec3f(1.0, 0.78, 0.48) * (exp(-lamp * 160.0) * 4.0 + exp(-lamp * 22.0) * 0.4) * (0.75 + 0.25 * sin(t * 1.3));
  return c;
}
fn deskMat(q: vec3f, ln: vec3f, fw: f32, wake: f32, next: bool, acc: vec3f) -> ObjMat {
  let idle = 0.35 + 0.65 * wake;
  if (q.y < 0.228) {
    // The plinth: stepped stone, lights along its steps, a line of light along the slot the slab stands in.
    var pm = plinthMat(q, ln, fw, select(0.045, select(0.118, 0.19, q.y > 0.155), q.y > 0.085), acc * 6.0 * idle);
    pm.em += acc * aaIn(q.y, 0.205, 0.214, fw) * step(abs(q.x), 0.88) * step(0.6, abs(ln.z)) * wakeAt(0.0, wake).x * 2.5;
    return pm;
  }
  // The slab: a dark anodised frame about a sheet of glass.
  var m = ObjMat(vec3f(0.03, 0.032, 0.037), 0.3, 0.9, vec3f(0.0), ln, 1.0);
  if (ln.z > 0.6 && abs(q.x) < 1.46 && q.y > 0.26 && q.y < 2.14) {
    let uv = vec2f(q.x / 2.92 + 0.5, (q.y - 0.26) / 1.88);
    let wk = wakeAt(uv.y, wake);
    m.base = vec3f(0.004); m.rough = 0.04; m.metal = 0.0;
    m.em = (picture(uv, fw / 1.88) * wk.x * forming(uv.y, next) + vec3f(1.0, 0.9, 0.75) * wk.y * 3.0) * acc.r * 1.15;
    return m;
  }
  if (ln.z < -0.6) {
    // Its back: plated, two service spines with their lights.
    let pl = plating(vec2f(q.x, q.y), vec2f(0.375, 0.245), fw, 2.0);
    m.base *= (0.7 + 0.6 * pl.y) * (1.0 - 0.65 * pl.x); m.rough = 0.22 + 0.22 * pl.y;
    let wk = wakeAt((q.y - 0.24) / 1.94, wake);
    m.em = acc * (aaIn(abs(abs(q.x) - 0.75), -1.0, 0.006, fw) * pulse(q.y / 0.06, 0.3, fw / 0.06) * wk.x * 4.0 + pl.z * idle * 5.0);
  }
  return m;
}
fn gpuMat(q: vec3f, ln: vec3f, fw: f32, wake: f32, next: bool, acc: vec3f) -> ObjMat {
  let t = tnow();
  var m = ObjMat(vec3f(0.03, 0.031, 0.035), 0.32, 0.9, vec3f(0.0), ln, 1.0);
  let idle = 0.35 + 0.65 * wake;
  // The light runs along it from the bracket.
  let xN = (q.x + 1.4) / 2.8;
  let wk = wakeAt(xN, wake);
  let live = wk.x * forming(xN, next);
  if (q.y < 0.145 && abs(q.x) > 0.78) { return plinthMat(q, ln, fw, 0.1, acc * 6.0 * idle); }
  if (q.y < 0.172 && abs(q.z) < 0.02) {
    // The edge connector: gold fingers on dark board.
    let fing = pulse(q.x / 0.022, 0.62, fw / 0.022) * aaIn(q.y, 0.055, 0.15, fw);
    m.base = mix(vec3f(0.008, 0.03, 0.024), GOLD, fing); m.metal = fing; m.rough = mix(0.4, 0.25, fing);
    return m;
  }
  if (q.x < -1.4) {
    // The bracket: steel, a field of slots, dark ports.
    m.base = vec3f(0.3, 0.31, 0.33); m.rough = 0.3; m.metal = 1.0;
    if (abs(ln.x) > 0.6) {
      let slot = pulse(q.y / 0.03, 0.5, fw / 0.03) * pulse(q.z / 0.012 + 0.5 * floor(q.y / 0.03), 0.7, fw / 0.012) * aaIn(q.y, 0.78, 1.3, fw) * aaIn(abs(q.z), -1.0, 0.33, fw);
      let port = aaIn(q.y, 0.24, 0.62, fw) * pulse(q.z / 0.2 + 0.15, 0.7, fw / 0.2) * aaIn(abs(q.z), -1.0, 0.33, fw);
      m.base *= 1.0 - 0.9 * max(slot, port);
    }
    return m;
  }
  let fi = clamp(round(q.x / 0.9), -1.0, 1.0);
  let fc = vec2f(q.x - 0.9 * fi, q.y - 0.72);
  let r = length(fc);
  if (q.z > 0.27 && r < 0.402) {
    if (ln.z < 0.5) {
      // The well's wall: ribbed, lit from the rim.
      m.base = vec3f(0.02) * mix(0.5, 1.0, pulse(q.z / 0.012, 0.5, fw / 0.012)); m.rough = 0.4;
      m.em = acc * live * 0.5 * smoothstep(0.28, 0.38, q.z);
      return m;
    }
    let spin = t * select(0.4, 0.12, next) * wake * select(1.0, -1.0, fi == 0.0);
    let th = atan2(fc.y, fc.x) + spin;
    if (r < 0.124) {
      // The spinner: turned metal, the one pale stroke on it that shows it turning, a ring of light at its root.
      m.base = vec3f(0.12, 0.125, 0.14) * (0.8 + 0.4 * pulse(r / 0.008, 0.5, fw / 0.008)); m.rough = 0.22; m.metal = 1.0;
      let stroke = aaIn(fract(th / 6.2832 + r * 5.0), 0.0, 0.07, fw / (6.2832 * max(r, 0.01))) * step(r, 0.1);
      m.base = mix(m.base, vec3f(0.55), stroke);
      m.em = acc * aaIn(r, 0.112, 0.119, fw) * live * 3.0;
      return m;
    }
    // A turbine's blades, thin, swept and pitched, a ring binding them at mid span, turning slowly over the fins
    // and the warmth between them.
    let bc = (th + r * 3.6) * 34.0 / 6.2832;
    let bf = fract(bc);
    let blade = pulse(bc, 0.66, fw * 34.0 / (6.2832 * r));
    let band = max(aaIn(r, 0.262, 0.272, fw), aaIn(r, 0.388, 0.402, fw));
    let fin = pulse(q.x / 0.02, 0.5, fw / 0.02);
    m.base = mix(mix(vec3f(0.003), vec3f(0.07, 0.07, 0.08), fin), vec3f(0.06, 0.062, 0.07), max(blade, band));
    m.metal = 0.9; m.rough = mix(0.5, 0.24, max(blade, band));
    let tang = vec2f(-fc.y, fc.x) / r;
    m.n = normalize(ln + vec3f(tang * (bf / 0.66 - 0.5) * 1.3 * blade * (1.0 - band), 0.0));
    m.em = acc * (1.0 - max(blade, band)) * (0.3 + 0.7 * (1.0 - fin)) * live * 0.9 * smoothstep(0.42, 0.1, r);
    m.occ = mix(0.4, 1.0, smoothstep(0.4, 0.24, r));
    return m;
  }
  if (ln.z > 0.6 && q.z > 0.34) {
    // The shroud: plated, a fine ring of light about each well, its upper edge lit along its length.
    let pl = plating(vec2f(q.x + 1.4, q.y), vec2f(0.35, 0.2), fw, 11.0);
    let clear = smoothstep(0.43, 0.45, r);
    m.base *= (0.7 + 0.6 * pl.y) * (1.0 - 0.65 * pl.x * clear); m.rough = 0.22 + 0.2 * pl.y;
    let edge = aaIn(q.y, 1.286, 1.297, fw) * step(abs(q.x), 1.37);
    m.em = acc * (live * (aaIn(r, 0.414, 0.422, fw) * 2.6 + edge * 4.5) + wk.y * edge * 20.0 + pl.z * clear * idle * 5.0);
    return m;
  }
  if (ln.y > 0.6 && q.y > 1.2 && q.z < 0.29) {
    // The top of the fin stack: a thousand plates on edge, heat pipes crossing them, warmth between.
    let fin = pulse(q.x / 0.02, 0.45, fw / 0.02);
    let pipe = aaLine((q.z + 0.01) / 0.14, 0.14, fw / 0.14);
    m.base = mix(mix(vec3f(0.006), vec3f(0.3, 0.31, 0.33), fin), vec3f(0.75, 0.42, 0.25), pipe); m.rough = 0.32; m.metal = 1.0;
    m.em = acc * (1.0 - fin) * (1.0 - pipe) * live * 0.5;
    return m;
  }
  if (ln.x > 0.6 && q.x > 1.3) {
    // The far end: the last plate, and the bends of the heat pipes through it.
    m.base = vec3f(0.2, 0.21, 0.23); m.rough = 0.35; m.metal = 1.0;
    let pc = vec2f(q.z + 0.01 - 0.14 * clamp(round((q.z + 0.01) / 0.14), -1.0, 1.0), q.y - 0.72 - 0.26 * clamp(round((q.y - 0.72) / 0.26), -1.0, 1.0));
    m.base = mix(m.base, vec3f(0.8, 0.45, 0.26), sat((0.034 - length(pc)) / fw + 0.5));
    return m;
  }
  if (ln.z < -0.6) {
    // The back plate: matte black, plated, one long slot of light.
    let pl = plating(vec2f(q.x + 1.4, q.y), vec2f(0.45, 0.28), fw, 17.0);
    m.base = vec3f(0.02, 0.021, 0.023) * (0.7 + 0.6 * pl.y) * (1.0 - 0.6 * pl.x); m.rough = 0.5;
    m.em = acc * (aaIn(q.y, 0.7, 0.72, fw) * step(abs(q.x), 1.1) * live * 2.0 + pl.z * idle * 5.0);
  }
  return m;
}
// Buses of copper on the board: bands of parallel traces that jog together at 45 degrees. .x the copper, .y a
// coordinate along each trace (a different offset for each), for the signals that run them.
fn buses(p: vec2f, fw: f32) -> vec2f {
  let band = 0.17; let cell = 0.24; let pitch = 0.0105;
  let by = floor(p.y / band);
  let cx = p.x / cell + hash12(vec2f(by, 9.0)); let ci = floor(cx); let cf = cx - ci;
  let o0 = (hash12(vec2f(ci, by)) - 0.5) * 0.085; let dd = (hash12(vec2f(ci + 1.0, by)) - 0.5) * 0.085 - o0;
  let k = clamp((cf - 0.5) * cell / max(abs(dd), 1e-4) + 0.5, 0.0, 1.0);
  let idx = (p.y - (by + 0.5) * band - (o0 + dd * k)) / pitch;
  let nt = 2.0 + floor(hash12(vec2f(by, 3.0)) * 5.0);
  let fp = fw / pitch;
  let cu = pulse(idx - 0.25, 0.5, fp) * sat((nt * 0.5 - abs(idx)) / max(fp, 1e-3) + 0.5);
  let tr = floor(idx) + by * 7.0;
  return vec2f(cu, p.x * select(-1.0, 1.0, hash12(vec2f(tr, 1.0)) > 0.5) + hash12(vec2f(tr, 2.0)) * 5.0);
}
fn boardMat(q: vec3f, ln: vec3f, fw: f32, wake: f32, next: bool, acc: vec3f) -> ObjMat {
  let t = tnow();
  let idle = 0.35 + 0.65 * wake;
  if (q.y < 0.123) { return plinthMat(q, ln, fw, 0.08, acc * 6.0 * idle); }
  var m = ObjMat(STONE, 0.75, 0.0, vec3f(0.0), ln, 1.0);
  let l = boardLocal(q);
  let mm = l.xy;
  if (l.z < -0.022) {
    // The buttress under it: dark plated metal.
    let pl = plating(vec2f(select(q.x, q.z, abs(ln.x) > 0.6), q.y), vec2f(0.3, 0.2), fw, 23.0);
    m.base = vec3f(0.028, 0.03, 0.034) * (0.7 + 0.6 * pl.y) * (1.0 - 0.6 * pl.x); m.rough = 0.3 + 0.2 * pl.y; m.metal = 0.85;
    m.em = acc * pl.z * idle * 5.0;
    return m;
  }
  let yN = (mm.y + 1.15) / 2.3;
  let wk = wakeAt(yN, wake);
  let live = wk.x * forming(yN, next);
  if (l.z > 0.006) {
    // Its parts.
    m.base = vec3f(0.018, 0.018, 0.02); m.rough = 0.5;
    let top = dot(ln, vec3f(0.0, 0.574, 0.819)) > 0.6;
    if (abs(mm.y - 0.98) < 0.09) {
      // The pin header: gold pins in a dark strip.
      if (l.z > 0.04) { m.base = GOLD; m.rough = 0.25; m.metal = 1.0; }
    } else if (max(abs(mm.x - 0.22), abs(mm.y - 0.12)) < 0.31) {
      // The controller: black epoxy, legs down its sides, a frame of light etched in its lid.
      if (top) {
        let e = max(abs(mm.x - 0.22), abs(mm.y - 0.12));
        m.em = acc * (aaIn(e, 0.24, 0.246, fw) * 2.0 + sat((0.012 - length(mm - vec2f(0.02, 0.32))) / fw + 0.5) * 8.0) * live;
        m.rough = 0.4;
        m.base *= 0.7 + 0.6 * n2(mm * 3.0).r;
      } else {
        let leg = pulse((mm.x + mm.y) / 0.024, 0.5, fw / 0.024) * step(l.z, 0.03);
        m.base = mix(m.base, vec3f(0.6, 0.6, 0.62), leg); m.metal = leg; m.rough = mix(0.5, 0.25, leg);
      }
    } else if (mm.x < -0.4 && mm.y > 0.05 && mm.y < 0.7) {
      if (!top) { let leg = pulse(mm.x / 0.024, 0.5, fw / 0.024) * step(l.z, 0.02); m.base = mix(m.base, vec3f(0.6, 0.6, 0.62), leg); m.metal = leg; }
    } else if (mm.x > 0.6 && mm.y > 0.6) {
      // The oscillator's can: drawn steel.
      m.base = vec3f(0.4, 0.41, 0.43); m.rough = 0.22; m.metal = 1.0;
    } else if (mm.y < -0.7) {
      // A port: dark, gold in its mouth.
      let gold = pulse(mm.x / 0.03, 0.5, fw / 0.03) * aaIn(l.z, 0.03, 0.075, fw) * step(ln.y, -0.3);
      m.base = mix(m.base, GOLD, gold); m.metal = gold;
    } else if (mm.x > 0.5) {
      // Capacitors: aluminium cans scored across their tops, sleeved dark.
      if (top) {
        let cc = vec2f(mm.x - 0.62 - 0.19 * clamp(round((mm.x - 0.62) / 0.19), 0.0, 2.0), mm.y + 0.5);
        m.base = vec3f(0.42, 0.43, 0.45) * (1.0 - 0.6 * max(aaIn(abs(cc.x), -1.0, 0.004, fw), aaIn(abs(cc.y), -1.0, 0.004, fw))); m.rough = 0.3; m.metal = 1.0;
      } else { m.base = vec3f(0.02, 0.022, 0.03); m.rough = 0.35; }
    } else {
      // Inductors: grey ferrite, a turn of copper showing.
      m.base = mix(vec3f(0.07, 0.07, 0.075), vec3f(0.75, 0.42, 0.25), aaIn(l.z, 0.012, 0.024, fw) * f32(!top)); m.rough = 0.7;
    }
    return m;
  }
  // The board's face: dark solder mask over copper; buses of traces two ways, passives in ranks, gold where it is bare.
  m.base = vec3f(0.005, 0.026, 0.021); m.rough = 0.3;
  let zone = n2(mm * 0.8 + 0.7).g;
  let lay = n2(mm * 0.33 + 3.1).r;
  let ta = buses(mm, fw); let tb = buses(vec2f(mm.y + 3.7, mm.x - 1.3), fw);
  let wa = smoothstep(0.42, 0.52, lay); let wb = smoothstep(0.6, 0.5, lay);
  let inb = aaIn(mm.x, -1.2, 1.2, fw) * aaIn(mm.y, -1.1, 0.88, fw);
  let free = smoothstep(0.58, 0.52, zone) * inb;
  let cu = max(ta.x * wa, tb.x * wb) * free;
  m.base = mix(m.base, vec3f(0.012, 0.06, 0.044), cu);
  // Signals: short packets of light out along the traces.
  let pk = pulse(ta.y / 0.7 - t * 0.4, 0.05, fw / 0.7) * ta.x * wa + pulse(tb.y / 0.7 - t * 0.3, 0.05, fw / 0.7) * tb.x * wb;
  m.em = acc * (free * live * (cu * 0.22 + pk * 7.0) + cu * wk.y * 8.0);
  // Passives: small parts in ranks, each with two tinned ends.
  let pc = mm / vec2f(0.036, 0.024); let pid = floor(pc); let pf = pc - pid;
  let has = step(hash12(pid + 71.0), 0.55) * smoothstep(0.58, 0.62, zone) * inb;
  let body = aaIn(pf.x, 0.16, 0.84, fw / 0.036) * aaIn(pf.y, 0.24, 0.76, fw / 0.024) * has;
  let tin = body * (1.0 - aaIn(pf.x, 0.34, 0.66, fw / 0.036));
  m.base = mix(m.base, mix(vec3f(0.02), vec3f(0.3, 0.2, 0.11), step(0.5, hash12(pid + 5.0))), body);
  m.base = mix(m.base, vec3f(0.5, 0.5, 0.52), tin); m.metal = tin; m.rough = mix(m.rough, 0.3, tin);
  // A few status lights among them.
  m.em += acc * body * step(0.965, hash12(pid + 13.0)) * live * 9.0;
  // Vias: gold rings scattered where the traces turn; and the four mounting holes.
  let vc = mm / 0.045; let vid = floor(vc);
  let via = sat((0.2 - length(vc - vid - 0.5)) / (fw / 0.045) + 0.5) * step(hash12(vid + 31.0), 0.16) * free;
  let hole = length(abs(mm) - vec2f(1.13, 1.03));
  let pad = max(via, aaIn(hole, 0.03, 0.06, fw));
  m.base = mix(m.base, GOLD, pad); m.metal = max(m.metal, pad);
  m.base *= 1.0 - sat((0.03 - hole) / fw + 0.5);
  return m;
}
fn chipMat(q: vec3f, ln: vec3f, fw: f32, wake: f32, next: bool, acc: vec3f) -> ObjMat {
  let t = tnow();
  let idle = 0.35 + 0.65 * wake;
  if (q.y < 0.103) { return plinthMat(q, ln, fw, 0.06, acc * 6.0 * idle); }
  var m = ObjMat(STONE, 0.75, 0.0, vec3f(0.0), ln, 1.0);
  let l = chipLocal(q);
  let mm = l.xy;
  let am = max(abs(mm.x), abs(mm.y));
  if (l.z < -0.004 || am > 0.995) {
    if (q.y < 0.252 && l.z > -0.07) {
      // The socket's jaw: dark metal, a line of light where it grips.
      m.base = vec3f(0.03, 0.031, 0.035); m.rough = 0.4; m.metal = 0.85;
      m.em = acc * aaIn(q.y, 0.228, 0.236, fw) * step(0.6, ln.z) * wakeAt(0.0, wake).x * 2.5;
      return m;
    }
    // The package's edges and back: dark ceramic, the back a field of gold lands.
    m.base = vec3f(0.05, 0.048, 0.052); m.rough = 0.55;
    if (l.z < -0.05 && am < 0.94) {
      let g = mm / 0.03;
      let land = sat((0.3 - length(g - floor(g) - 0.5)) / (fw / 0.03) + 0.5);
      m.base = mix(m.base, GOLD, land); m.metal = land; m.rough = mix(0.55, 0.3, land);
    }
    return m;
  }
  if (am < 0.622 && l.z > 0.03) {
    // The die: a dark mirror, ten cores a side between scribe lanes, each a block of logic about its heart.
    let g = (mm + 0.62) / 1.24 * 10.0;
    let id = floor(g); let f = g - id; let fg = fw * 10.0 / 1.24;
    let wk = wakeAt((id.y + 0.5) / 10.0, wake);
    let sb = floor(f * 4.0);
    let tint = 0.5 + 0.5 * cos(6.2832 * (hash12(id * 4.0 + sb) * 0.7 + vec3f(0.0, 0.33, 0.67)));
    // Each block of logic is ruled one way or the other, too fine to see but as a sheen.
    let rule = mix(pulse(f.x * 40.0, 0.5, fg * 40.0), pulse(f.y * 40.0, 0.5, fg * 40.0), step(0.5, hash12(id * 4.0 + sb + 7.0)));
    m.base = mix(vec3f(0.07, 0.078, 0.1), tint * 0.16, 0.35 * sat(1.5 - fg * 3.0)) * (0.7 + 0.6 * rule); m.rough = 0.07; m.metal = 1.0;
    let lane = 1.0 - pulse(g.x - 0.04, 0.92, fg) * pulse(g.y - 0.04, 0.92, fg);
    let sub = 1.0 - pulse(f.x * 4.0 - 0.04, 0.92, fg * 4.0) * pulse(f.y * 4.0 - 0.04, 0.92, fg * 4.0);
    m.base *= (1.0 - 0.6 * lane) * (1.0 - 0.3 * sub); m.rough = mix(m.rough, 0.4, lane);
    let cell = max(abs(f.x - 0.5), abs(f.y - 0.5));
    let soma = sat((0.1 - cell) / fg + 0.5);
    let ring = aaIn(cell, 0.36, 0.385, fg);
    // Firing: waves crossing the grid from a wandering centre and along a diagonal, and each core's own spikes.
    let c1 = vec2f(4.5 + 3.5 * sin(t * 0.21), 4.5 + 3.5 * cos(t * 0.17));
    let w1 = pow(max(sin(length(id - c1) * 1.15 - t * 3.2), 0.0), 5.0);
    let w2 = pow(max(sin(dot(id, vec2f(0.55, 0.83)) * 0.9 - t * 1.9 + 1.0), 0.0), 8.0);
    let spike = step(0.9, hash12(id + floor(t * 3.0 + hash12(id) * 3.0)));
    var fire = 0.06 + 1.6 * w1 + 0.9 * w2 + 1.2 * spike;
    if (next) { fire *= step(0.5, hash12(id + floor(t * 1.5))) * forming((id.y + 0.5) / 10.0, true) * 1.6; }
    let sig = lane * pow(max(sin((g.x + g.y) * 3.1 - t * 6.0), 0.0), 6.0) * w1;
    m.em = acc * (wk.x * (soma * fire * 5.0 + ring * (0.08 + 0.5 * w1 + 0.3 * w2) + sig * 1.2) + wk.y * (soma + ring) * 8.0);
    return m;
  }
  if (am < 0.64) { m.base = vec3f(0.02); m.rough = 0.3; return m; }
  if (am > 0.755 && am < 0.935 && l.z > 0.006) {
    // The stiffener: a ring of dark brushed metal, bolted.
    m.base = vec3f(0.1, 0.103, 0.11) * (0.85 + 0.3 * n2(vec2f(mm.x * 0.6, mm.y * 9.0)).r); m.rough = 0.3; m.metal = 1.0;
    let along = select(mm.x, mm.y, abs(mm.x) > abs(mm.y));
    let bolt = sat((0.008 - length(vec2f(fract(along / 0.155) - 0.5, (am - 0.845) / 0.155) * 0.155)) / fw + 0.5);
    m.base = mix(m.base, vec3f(0.01), bolt);
    return m;
  }
  // The package's face: dark ceramic, ranks of small capacitors about the die, gold marks at the corners.
  m.base = vec3f(0.055, 0.053, 0.058); m.rough = 0.55;
  if (am < 0.755) {
    let along = select(mm.x, mm.y, abs(mm.x) > abs(mm.y));
    let cp = vec2f(along / 0.02, (am - 0.652) / 0.032);
    let part = aaIn(fract(cp.x), 0.2, 0.8, fw / 0.02) * aaIn(fract(cp.y), 0.15, 0.85, fw / 0.032) * step(hash12(floor(cp) + 3.0), 0.75) * step(abs(along), 0.6) * aaIn(cp.y, 0.0, 3.0, fw / 0.032);
    let tin = part * (1.0 - aaIn(fract(cp.y), 0.36, 0.64, fw / 0.032));
    m.base = mix(m.base, vec3f(0.3, 0.2, 0.11), part);
    m.base = mix(m.base, vec3f(0.5, 0.5, 0.52), tin); m.metal = tin;
  } else {
    let mark = aaIn(am, 0.95, 0.975, fw) * step(0.9, min(abs(mm.x), abs(mm.y)));
    m.base = mix(m.base, GOLD, mark); m.metal = mark;
  }
  return m;
}
fn shadeDevice(i: i32, p: vec3f, n: vec3f, rd: vec3f) -> vec3f {
  let b = objs[i * 4 + 1]; let c = objs[i * 4 + 2]; let d = objs[i * 4 + 3];
  let kind = i32(b.z + 0.5);
  let next = c.w > 0.5;
  let q = devLocal(i, p);
  let nxz = rot2(b.x) * n.xz;
  let ln = vec3f(nxz.x, n.y, nxz.y);
  let fw = shadeT * objPix() / b.y / max(dot(n, -rd), 0.3);
  // .x: how far the reader's pointer has stirred it.
  let acc = c.rgb * (1.0 + 0.7 * d.x);
  var m: ObjMat;
  if (kind == 0) { m = serverMat(q, ln, fw, b.w, next, acc); }
  else if (kind == 1) { m = deskMat(q, ln, fw, b.w, next, acc); }
  else if (kind == 2) { m = gpuMat(q, ln, fw, b.w, next, acc); }
  else if (kind == 3) { m = boardMat(q, ln, fw, b.w, next, acc); }
  else { m = chipMat(q, ln, fw, b.w, next, acc); }
  let wxz = rot2(-b.x) * m.n.xz;
  m.n = normalize(vec3f(wxz.x, m.n.y, wxz.y));
  // Toward its foot its own bulk hides the sky.
  m.occ *= 0.5 + 0.5 * sat(q.y / 0.4);
  return shadeObjMat(m, p, rd, 1.0);
}
fn shadeShip(i: i32, p: vec3f, n: vec3f, rd: vec3f) -> vec3f {
  let q = shipLocal(i, p);
  let c = objs[i * 4 + 2];
  let fw = shadeT * objPix() / objs[i * 4 + 1].w;
  let part = shipParts(q).y;
  let dk = deckY(q.x);
  // Everything is wet.
  var m = ObjMat(vec3f(0.02, 0.024, 0.03), 0.3, 0.0, vec3f(0.0), n, 1.0);
  if (part < 1.5) {
    if (q.y > dk - 0.07) {
      // The rail: worn oak.
      m.base = vec3f(0.2, 0.13, 0.07);
    } else if (abs(q.z) < hullHalf(q.x) - 0.2 && q.y < dk - 0.4) {
      // The deck: planks.
      m.base = vec3f(0.16, 0.12, 0.08) * (1.0 - 0.5 * aaLine(q.z / 0.16, 0.06, fw / 0.16)); m.rough = 0.5;
    } else {
      // The hull: tarred strakes, a pale sheer stripe, red lead below.
      let st = (dk - q.y) / 0.24;
      m.base *= 1.0 - 0.45 * aaLine(st, 0.05, fw / 0.24);
      m.base = mix(m.base, vec3f(0.4, 0.38, 0.33), aaIn(st, 0.55, 1.0, fw / 0.24));
      m.base = mix(m.base, vec3f(0.11, 0.028, 0.02), sat((0.15 - q.y) / fw + 0.5));
    }
  } else if (part < 2.5) {
    // The wheelhouse: weathered white, its windows warm with the lamp below.
    let dc = deckY(-3.9) - 0.5;
    m.base = vec3f(0.42, 0.41, 0.38) * (0.85 + 0.3 * n2(q.xy * 0.4).r); m.rough = 0.45;
    if (q.y > dc + 1.88) { m.base = vec3f(0.05, 0.05, 0.055); }
    let wy = aaIn(q.y, dc + 1.05, dc + 1.6, fw);
    let side = pulse((q.x + 5.05) / 0.76, 0.72, fw / 0.76) * aaIn(q.x, -5.0, -2.8, fw) * step(0.95, abs(q.z));
    let fore = pulse((q.z + 0.86) / 0.58, 0.8, fw / 0.58) * aaIn(abs(q.z), -1.0, 0.84, fw) * step(1.2, abs(q.x + 3.9));
    let win = wy * max(side, fore);
    m.base = mix(m.base, vec3f(0.01), win); m.rough = mix(m.rough, 0.08, win);
    m.em = c.rgb * c.w * win * 0.9;
  } else if (part < 3.5) {
    m.base = vec3f(0.2, 0.12, 0.06); m.rough = 0.35;
  } else if (part < 4.5) {
    // The sail: tanbark canvas in cloths, darker where it is wet; the lantern above it shows through the weave.
    let cloth = aaLine((q.x + q.y * 0.12) / 0.62, 0.02, fw / 0.62);
    m.base = vec3f(0.26, 0.095, 0.05) * (0.7 + 0.5 * n2(q.xy * 0.13).g) * (1.0 - 0.4 * cloth); m.rough = 0.85;
    m.em = lights(p, -n) * m.base * 0.35;
  } else {
    m.base = vec3f(0.03, 0.026, 0.022); m.rough = 0.7;
  }
  return shadeObjMat(m, p, rd, 1.0);
}
// The sun's light on a point of the tower, past the tower itself (its gallery shades the shaft beneath).
fn towerShadow(i: i32, p: vec3f, n: vec3f) -> f32 {
  let s = sunDir();
  if (u.v[5].w * max(dot(n, s), 0.0) <= 0.0) { return 1.0; }
  var t = 0.5; var sh = 1.0;
  for (var k = 0; k < select(10, 28, hq()); k++) {
    let d = objSDF(i, p + n * 0.08 + s * t);
    sh = min(sh, 9.0 * d / t);
    if (d < 0.01) { break; }
    t += clamp(d, 0.35, 5.0);
  }
  return sat(sh);
}
// Coursed pale granite, weathered: streaked beneath the gallery and the sills, salt and lichen at the foot; a
// dressed plinth and coved gallery, dark ironwork above, and the lantern room glazed in diamonds about its lamp
// (the elder light, whose own glow the scene draws inside it).
fn shadeTower(i: i32, p: vec3f, n: vec3f, rd: vec3f) -> vec3f {
  let a = objs[i * 4]; let b = objs[i * 4 + 1]; let c = objs[i * 4 + 2];
  let q = p - a.xyz; let H = b.x; let R = b.y;
  let y = q.y / H; let rr = length(q.xz); let ang = atan2(q.z, q.x);
  let fw = shadeT * objPix() / max(dot(n, -rd), 0.3);
  let lamp = c.rgb * c.w;
  var m = ObjMat(vec3f(0.5), 0.9, 0.0, vec3f(0.0), n, 1.0);
  let grain = n2(vec2f(ang * 1.2, q.y * 0.03)).r;
  if (b.z > 0.0 && (q.y < -H * 0.016 || rr > R * 1.25)) {
    // The sea rock: dark and wet, weed below.
    m.base = vec3f(0.05, 0.048, 0.045) * (0.55 + 0.9 * n2(q.xz * 0.11 + q.y * 0.07).g); m.rough = 0.55;
    return shadeObjMat(m, p, rd, 1.0);
  }
  if (y < 0.75) {
    let ch = max(H * 0.0085, 0.3);
    let cy = q.y / ch; let row = floor(cy);
    let bl = ch * 2.3;
    let cx = ang * rr / bl + 0.5 * (row - 2.0 * floor(row * 0.5)) + hash12(vec2f(row, 1.0));
    let joint = max(aaLine(cy, 0.055, fw / ch), aaLine(cx, 0.028, fw / bl));
    let hs = hash12(vec2f(floor(cx), row));
    var stone = vec3f(0.37, 0.345, 0.31) * (0.74 + 0.4 * mix(hs, 0.5, sat(fw / ch - 0.3))) * (0.75 + 0.5 * grain);
    // Broad weathering that holds from far off: each storey a shade of its own, rain-dark below every string course.
    let sty = y / 0.18; let stf = sty - floor(sty + 0.5);
    stone *= (0.86 + 0.24 * hash12(vec2f(floor(sty + 0.5), 4.0))) * (1.0 - 0.3 * exp(-max(-stf, 0.0) * 9.0) * step(stf, 0.0) * step(0.5, sty) * step(sty, 3.5));
    stone = mix(stone, vec3f(0.6, 0.5, 0.4), 0.25 * hash12(vec2f(floor(cx) + 3.0, row)) * sat(1.3 - fw / ch));
    let streak = smoothstep(0.42, 0.8, n2(vec2f(ang * 2.9, q.y * 0.006 + 0.3)).g) * smoothstep(0.15, 0.75, y);
    stone *= 1.0 - 0.55 * streak;
    let foot = exp(-max(q.y, 0.0) / (H * 0.1)) * (0.35 + 0.65 * n2(vec2f(ang * 0.8, q.y * 0.05)).b);
    stone = mix(stone, vec3f(0.19, 0.2, 0.13), 0.75 * foot);
    stone *= 1.0 - 0.4 * joint;
    m.base = stone; m.rough = 0.9;
    m.occ = 0.6 + 0.4 * smoothstep(0.75, 0.66, y);
    if (y > 0.05) {
      // Four windows climbing a quarter turn apiece, dressed in paler stone.
      for (var j = 0; j < 4; j++) {
        let wy = q.y - H * (0.2 + 0.15 * f32(j));
        var da = ang - (0.9 + 1.5708 * f32(j)); da -= 6.2832 * round(da / 6.2832);
        let wx = da * rr;
        let hw = H * 0.011; let hh = H * 0.025;
        let pane = aaIn(wx, -hw, hw, fw) * aaIn(wy, -hh, hh, fw);
        let dress = aaIn(wx, -hw * 1.7, hw * 1.7, fw) * aaIn(wy, -hh * 1.3, hh * 1.35, fw);
        m.base = mix(m.base, vec3f(0.5, 0.48, 0.44), (dress - pane) * 0.8);
        m.base = mix(m.base, vec3f(0.012), pane); m.rough = mix(m.rough, 0.12, pane);
        m.em += lamp * pane * 0.06 * (1.0 - 0.8 * max(aaIn(abs(wx), -1.0, hw * 0.12, fw), aaIn(abs(wy), -1.0, hw * 0.12, fw)));
      }
    } else {
      // The plinth and the door in it.
      var da = ang - 0.9; da -= 6.2832 * round(da / 6.2832);
      m.base = mix(m.base * 0.85, vec3f(0.05, 0.035, 0.025), aaIn(da * rr, -H * 0.014, H * 0.014, fw) * aaIn(q.y, -1.0, H * 0.046, fw));
    }
  } else if (y < 0.813) {
    // The cove and the gallery's deck.
    m.base = vec3f(0.4, 0.38, 0.35) * (0.82 + 0.3 * grain) * (1.0 - 0.3 * aaLine(ang * 12.0 / 6.2832, 0.03, fw / (rr * 0.52))); m.rough = 0.9;
    m.occ = 0.75;
  } else {
    // Ironwork: the rail, the murette, the astragals, the cupola; glass between.
    m.base = vec3f(0.028, 0.03, 0.03); m.rough = 0.5; m.metal = 0.7;
    if (y > 0.945) { m.base = mix(m.base, vec3f(0.06, 0.1, 0.085), 0.6 * n2(vec2f(ang * 1.6, q.y * 0.2)).r); m.rough = 0.6; m.metal = 0.5; }
    if (y > 0.852 && y < 0.94 && rr > R * 0.4 && rr < R * 0.47) {
      let pu = ang * 10.0 / 6.2832; let pv = (y - 0.852) / 0.088 * 2.0;
      let fu = fw / (rr * 0.628); let fv = fw / (H * 0.044);
      let bars = max(max(aaLine(pu + pv * 0.5, 0.035, fu), aaLine(pu - pv * 0.5, 0.035, fu)), aaLine(pv, 0.03, fv));
      // The lamp and its lens fill the middle of the room as the eye sees it.
      let mid = pow(max(dot(normalize(-rd.xz), normalize(n.xz)), 0.0), 3.0);
      m.base = mix(vec3f(0.015), m.base, bars); m.rough = mix(0.05, 0.5, bars); m.metal = mix(0.0, 0.7, bars);
      m.em = lamp * (0.45 + 1.7 * mid) * (1.0 - bars);
    }
  }
  return shadeObjMat(m, p, rd, towerShadow(i, p, n));
}
// The spire: light held in glass. Brighter where the eye looks deeper into it, veins of it rising, its facets'
// edges catching, the forming front brightest.
fn shadeSpire(i: i32, p: vec3f, n: vec3f, rd: vec3f) -> vec3f {
  let a = objs[i * 4]; let b = objs[i * 4 + 1]; let c = objs[i * 4 + 2]; let d = objs[i * 4 + 3];
  let q = p - a.xyz;
  let y = q.y / b.x;
  let cosv = max(dot(n, -rd), 0.0);
  let rim = pow(1.0 - cosv, 2.5);
  let ang = atan2(q.z, q.x) + q.y * 0.002;
  let vein = n2(vec2f(ang * 0.955, q.y / 300.0 - d.x * 0.3)).r;
  let fil = n2(vec2f(ang * 1.91 + 0.3, q.y / 90.0 - d.x * 0.8)).g;
  let rise = vein * vein * 1.5 + fil * fil * fil * 1.3;
  let bands = pow(0.5 + 0.5 * sin(y * 60.0 - d.x * 5.0), 10.0);
  let front = smoothstep(b.z - 0.05, b.z, y);
  let facet = abs(fract(ang * 6.0 / 6.2832) - 0.5);
  let edge = smoothstep(0.44, 0.5, facet);
  let core = mix(0.5, 1.0, rim) * (0.45 + rise) + bands * 0.45 + front * 3.0 + edge * 0.7;
  let env = envColor(reflect(rd, n)) * (0.04 + 0.96 * pow(1.0 - cosv, 5.0));
  return c.rgb * c.w * core * (0.6 + 0.4 * y) + env;
}
fn shadeSolid(i: i32, p: vec3f, n: vec3f, rd: vec3f) -> vec3f {
  let k = i32(objs[i * 4].w + 0.5);
  if (k == 2) { return shadeSpire(i, p, n, rd); }
  if (k == 4) { return shadeShip(i, p, n, rd); }
  if (k == 6) { return shadeTower(i, p, n, rd); }
  return shadeDevice(i, p, n, rd);
}
// What the solid forms show in a mirror at p looking along r, for the water: .rgb the form there, with the air
// between, and .a 1 where there is one (0 where the mirror shows what lies behind them).
fn solidsRefl(p: vec3f, r: vec3f, tmax: f32) -> vec4f {
  let so = traceSolids(p, r, tmax);
  if (so.y < 0.0) { return vec4f(0.0); }
  let i = i32(so.y);
  let q = p + r * so.x;
  let n = objNormal(i, q, so.x + length(p - eye()));
  return vec4f(fogApply(shadeSolid(i, q, n, r), p, r, so.x), 1.0);
}
// The dome's glass as a layer over everything behind it, clouds and sky included: what lies behind is scaled by
// .a and .rgb is added. The composite applies it after the clouds, so the shell stays whole above the horizon.
// Thin glass: it mirrors the sky at a glancing angle, a film on it turns that mirror faintly to colours, rain
// strikes it and runs down it in threads that catch every light, and where lightning lands rings run out over it
// through a crackle of light.
fn domeGlass(ro: vec3f, rd: vec3f, tScene: f32) -> vec4f {
  var A = 1.0; var B = vec3f(0.0);
  let n = i32(u.v[16].x);
  let tt = tnow();
  let wet = u.v[11].z;
  for (var i = 0; i < n; i++) {
    let a = objs[i * 4];
    if (i32(a.w + 0.5) != 3) { continue; }
    let R = objs[i * 4 + 1].w; let cc = objs[i * 4 + 2]; let hit = objs[i * 4 + 3];
    let h = raySph(ro - a.xyz, rd, R);
    if (h.y < 0.0 || h.x > tScene) { continue; }
    let wl = u.v[10].x;
    // The light the dome holds: a soft glow along the path inside it.
    let t0 = max(h.x, 0.0); let t1 = min(h.y, tScene);
    let inside = max(t1 - t0, 0.0) / R;
    B += cc.rgb * cc.w * inside * 0.05;
    // The sky overhead, once: what lights the rain on the glass, and what the far wall mirrors.
    let envUp = envColor(vec3f(0.0, 1.0, 0.0));
    for (var side = 0; side < 2; side++) {
      let th = select(h.x, h.y, side == 1);
      if (th < 0.0 || th > tScene) { continue; }
      let ph = ro + rd * th;
      if (ph.y < wl - 0.5) { continue; }
      let n0 = normalize(ph - a.xyz);
      let nn = n0 * select(1.0, -1.0, side == 1);
      let cosv = abs(dot(nn, rd));
      let F = 0.04 + 0.96 * pow(1.0 - cosv, 5.0);
      let rim = pow(1.0 - cosv, 3.0);
      let k = select(1.0, 0.3, side == 1);
      let lon = atan2(n0.z, n0.x);
      let arc = acos(clamp(n0.y, -1.0, 1.0)) * R;
      // The film: thicker toward the foot, where it has drained to.
      let film = 1.2 + 1.5 * (1.0 - n0.y) + 0.7 * n2(vec2f(lon * 0.318, n0.y * 1.4) + tt * 0.006).r;
      let irid = 0.5 + 0.5 * cos(6.2832 * (film * (0.4 + cosv) + vec3f(0.0, 0.33, 0.67)));
      // The strike: rings running out from it, and a crackle of light over the glass inside the first ring.
      let ang = acos(clamp(dot(n0, hit.xyz), -1.0, 1.0));
      let live = step(hit.w, 4.0);
      let ripple = (exp(-pow((ang - hit.w * 1.4) / 0.06, 2.0)) + 0.45 * exp(-pow((ang - hit.w * 0.85) / 0.04, 2.0)) + 0.25 * exp(-pow((ang - hit.w * 0.5) / 0.03, 2.0))) * exp(-hit.w * 1.3) * live;
      let spot = exp(-ang * ang / 0.004) * exp(-hit.w * 3.0);
      let cuv = n0.xz / (1.2 + n0.y) * 2.2 + hit.xz * 3.0;
      let vein = abs(n2(cuv).r - 0.5) + 0.5 * abs(n2(cuv * 2.7 + 0.31).g - 0.5);
      let crack = smoothstep(0.035, 0.0, vein) * smoothstep(hit.w * 1.4 + 0.05, hit.w * 1.4 - 0.25, ang) * exp(-hit.w * 2.4) * live;
      // The water line glows where the glass meets the sea.
      let wline = exp(-abs(ph.y - wl) * 1.6) * 0.25;
      var glint = vec3f(0.0);
      var veil = 0.0;
      if (wet > 0.0 && R > 20.0) {
        // Rain on it. Threads run down the meridians, each a bright head and a fading tail; the upper shell flickers
        // with strikes. They show by the light that falls on them.
        let L = lights(ph, nn) + envUp * 0.6;
        // A pixel's width on the glass: finer than this, a thread or a ring is spread over the pixel and dimmed.
        let px = th * objPix() / max(cosv, 0.25);
        let N = floor(R * 6.2832 / 0.9);
        let cw = R * 6.2832 / N * max(sin(acos(clamp(n0.y, -1.0, 1.0))), 0.05);
        let cu = lon / 6.2832 * N; let ci = floor(cu);
        let hs = hash12(vec2f(ci, 7.0));
        let wob = (n2(vec2f(ci * 0.137, arc * 0.03)).r - 0.5) * 0.7;
        let run = fract(arc / (14.0 + 30.0 * hs) - tt * (0.25 + 0.4 * hs) - hs * 9.0);
        let hw = max(0.035, 0.6 * px / cw);
        let thread = exp(-pow((cu - ci - 0.5 - wob) / hw, 2.0)) * (0.035 / hw) * pow(run, 8.0) * step(0.45, hs) * smoothstep(0.0, 0.25, 1.0 - n0.y);
        // Strikes: a small ring opening where a drop lands, gone in a third of a second; far off, only their sum.
        let sc = vec2f(cu * cw, arc) / 0.7;
        let sid = floor(sc);
        let sp = fract(tt * 3.0 + hash12(sid) * 11.0);
        let sh = hash12(sid + floor(tt * 3.0 + hash12(sid) * 11.0) * 13.0);
        let near = sat(1.6 - px / 0.12);
        let ring = exp(-pow((length(sc - sid - 0.5) - 0.3 * sp) / max(0.045, px / 0.7), 2.0)) * (1.0 - sp) * (1.0 - sp) * step(0.86, sh);
        let splash = mix(0.012, ring, near) * smoothstep(-0.1, 0.5, n0.y);
        // The water sheeting down it between the threads.
        let sheet = n2(vec2f(cu * 0.23, arc * 0.05 - tt * 0.45)).r * n2(vec2f(cu * 0.9 + 3.0, arc * 0.12 - tt * 0.8)).g;
        glint = L * (thread * 0.5 + splash * 0.4 + sheet * 0.015) * sat(wet);
        veil = (thread * 0.2 + splash * 0.08 + sheet * 0.04) * sat(wet);
      }
      var mirror = envUp;
      if (side == 0) { mirror = envColor(reflect(rd, nn)); }
      A *= (1.0 - F * k) * (1.0 - veil * k);
      B = B * (1.0 - F * k) + (mirror * F * mix(vec3f(1.0), irid * 1.7, 0.4) + cc.rgb * cc.w * (0.04 + rim * 0.7 * mix(vec3f(1.0), irid * 1.6, 0.3) + ripple * 3.0 + crack * 5.0 + spot * 8.0 + wline) + glint) * k;
    }
  }
  return vec4f(B, A);
}

`;

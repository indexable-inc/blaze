/**
 * The scene pass's shader, assembled from the modules: its bindings, then the sky, the objects' lights, the terrain,
 * fog, water, the solid forms and weather, then the fragment entry point that traces a pixel through all of them.
 */
import { COMMON, VS } from './common.wgsl';
import { OBJECT_LIGHTS, OBJECT_SOLIDS } from './objects.wgsl';
import { SKY_FOG, SKY_SCENE, SKY_WEATHER } from './sky.wgsl';
import { TERRAIN_SCENE, TERR_FILTERED, TERR_MANUAL } from './terrain.wgsl';
import { WATER_SCENE } from './water.wgsl';

/** The scene pass: everything solid or luminous, and the sky behind it, at the render scale. */
export const SCENE_FS = (filtered: boolean) => /* wgsl */ `
${COMMON}
${VS}
@group(0) @binding(1) var<storage, read> objs: array<vec4f>;
@group(0) @binding(2) var skyTex: texture_2d<f32>;
@group(0) @binding(3) var transTex: texture_2d<f32>;
@group(0) @binding(4) var terrTex: texture_2d<f32>;
@group(0) @binding(5) var noise2: texture_2d<f32>;
@group(0) @binding(6) var repS: sampler;
@group(0) @binding(7) var clampS: sampler;
@group(0) @binding(8) var mirS: sampler;
${filtered ? TERR_FILTERED : TERR_MANUAL}
fn n2(p: vec2f) -> vec4f { return textureSampleLevel(noise2, repS, p, 0.0); }
/** The 2D noise at uv, filtered to a pixel at distance t: \`period\` is the world size of one tile, so
 *  detail finer than the pixel averages out instead of shimmering. */
fn n2t(uv: vec2f, t: f32, period: f32) -> vec4f {
  // A pixel's footprint in texels of the finest level: t times the pixel's angle, over the texel's world size.
  let fp = t * 2.0 * u.v[1].w / u.v[4].y * 512.0 / period;
  return textureSampleLevel(noise2, repS, uv, max(log2(max(fp, 1e-6)), 0.0));
}
${SKY_SCENE}
${OBJECT_LIGHTS}
${TERRAIN_SCENE}
${SKY_FOG}
${WATER_SCENE}
${OBJECT_SOLIDS}
${SKY_WEATHER}

struct FO { @location(0) color: vec4f, @location(1) depth: vec4f, @location(2) glass: vec4f }
@fragment fn fs(v: VO) -> FO {
  let ro = eye(); let rd = camRay(v.uv);
  let reg = region();
  var t = INF; var kind = 0;
  if (u.v[15].y > 0.5) { t = marchTerrain(ro, rd, 60000.0, 240); if (t < INF) { kind = 1; } }
  if (u.v[10].z > 0.5 && reg != 4 && rd.y < 0.0) {
    let tw = (u.v[10].x - ro.y) / rd.y;
    if (tw > 0.0 && tw < t) { t = tw; kind = 2; }
  }
  if (reg == 4) { let to = marchOcean(ro, rd); if (to < t) { t = to; kind = 3; } }
  let so = traceSolids(ro, rd, min(t, 1e7));
  if (so.y >= 0.0) { t = so.x; kind = 4; }
  var col = vec3f(0.0);
  let p = ro + rd * t;
  if (kind == 0 && (reg == 0 || reg == 7) && rd.y < 0.0) {
    let pl = planet(ro, rd);
    if (pl.w < INF) { t = pl.w; kind = 5; col = pl.rgb; }
  }
  if (kind == 0) { col = skyColor(rd, true); }
  else if (kind == 1) { col = shadeTerrain(p, rd, t, false); }
  else if (kind == 2) { col = shadeWater(p, rd, t); }
  else if (kind == 3) { col = shadeOcean(p, rd, t); }
  else if (kind == 5) { }
  else {
    let i = i32(so.y);
    let n = objNormal(i, p, t);
    let k = i32(objs[i * 4].w + 0.5);
    if (k == 2) { col = shadeSpire(i, p, n, rd); }
    else if (k == 4) { col = shadeShip(i, p, n, rd); }
    else if (k == 6) { col = shadeTower(i, p, n, rd); }
    else { col = shadeDevice(i, p, n, rd); }
  }
  if (kind != 0 && kind != 5) { col = fogApply(col, ro, rd, t); }
  let glass = domeGlass(ro, rd, t);
  col += glows(ro, rd, t, true);
  col += rain(ro, rd, t);
  var o: FO;
  o.color = vec4f(max(col, vec3f(0.0)), 1.0);
  o.depth = vec4f(min(min(t, glowNear), 2e5), 0.0, 0.0, 1.0);
  o.glass = vec4f(glass.rgb + glowFront, glass.a);
  return o;
}
`;

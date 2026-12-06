/**
 * The one wind of "First fire". There is a single gust field, a function of the scene's clock, the place and the
 * weather, and everything that the wind moves reads it: the grass's lean and its pale sheen, the crowns and the ivy
 * (a beat later), the hung wire and the post's lamp, the rain's slant, the puddles' chop, the fire's lean and its
 * light, the smoke off the stack, the sparks, leaves, seeds and dust it carries, the drawn wind lines that ride its
 * fronts, and (on the CPU, from here) the sound and the characters. So the whole clearing answers the same gust at
 * the same moment as it sweeps across; nothing has a wobble of its own.
 *
 * A gust is a front of harder wind crossing the clearing downwind at `GUST.speed` m/s, one every `GUST.spacing` m
 * (about every seven seconds at a place), rising over a short edge and trailing off behind, with a lighter band
 * wandering between fronts and near-calm lulls. Its strength is 0..1; what moves a thing is that times the weather's
 * `wind` (1 the usual breeze, 1.7 a storm, 0.6 in fog), which the engine hands the shaders as `g.wind.z`.
 *
 * The shader functions (`WIND_WGSL`, put into shaders.wgsl.ts COMMON) and the TypeScript ones below are written from
 * the same numbers. ear.ts still carries its own copy of `gustWide` (the sound lane's file): it matches these numbers.
 */
import { Math } from './dmath';
import { clamp, smooth } from './math';

/** The gust fronts: their speed downwind (m/s), the distance between them (m), how far a front wanders across, and how fast its trailing edge dies. */
export const GUST = { speed: 2.7, spacing: 19, wander: 0.09, trail: 5.5 } as const;
/**
 * The way the wind blows (sky.ts `weatherAt`): at angle `base` (radians, from world x towards z), swinging `swing` either
 * side over about ten minutes: base + swing * sin(time * rate + phase), the phase the visit's (`Weather.windTurn`).
 */
export const WIND_TURN = { base: Math.atan2(-0.6, 0.8), swing: 0.3, rate: 0.011 } as const;
/** Each thing's lag (s) and the share of the way between fronts over which a front rises at it: the grass answers at once and sharply, the crowns a beat later and softer. */
export const ANSWER = { grass: [0, 0.07], crown: [0.7, 0.22] } as const;

const f32 = Math.fround;
const fract = (x: number) => x - Math.floor(x);
/** shaders.wgsl.ts `hash21`, in 32-bit floats as the GPU computes it. */
export function hash21(px: number, py: number): number {
	let qx = f32(fract(f32(px * 123.34)));
	let qy = f32(fract(f32(py * 456.21)));
	const d = f32(f32(qx * f32(qx + 45.32)) + f32(qy * f32(qy + 45.32)));
	qx = f32(qx + d);
	qy = f32(qy + d);
	return fract(f32(qx * qy));
}
/** shaders.wgsl.ts `vnoise`. */
export function vnoise(px: number, py: number): number {
	const ix = Math.floor(px);
	const iy = Math.floor(py);
	const fx = px - ix;
	const fy = py - iy;
	const ux = fx * fx * (3 - 2 * fx);
	const uy = fy * fy * (3 - 2 * fy);
	const a = hash21(ix, iy) + (hash21(ix + 1, iy) - hash21(ix, iy)) * ux;
	const b = hash21(ix, iy + 1) + (hash21(ix + 1, iy + 1) - hash21(ix, iy + 1)) * ux;
	return a + (b - a) * uy;
}

/** Where a place stands between fronts: `s` grows upwind, its whole part names the front, and the front's leading edge is where its fraction wraps. */
const frontS = (along: number, across: number, t: number) => (along - t * GUST.speed) / GUST.spacing + GUST.wander * Math.sin(across * 0.31 + t * 0.2) + 0.5;

/**
 * The gust at ground point (x, z) at second `t0` of the shaders' clock, 0..1: `lag` seconds late, its front rising
 * over `edge` of the way between fronts, the wind going `dir` ([x, z], unit: `Weather.windDir`). The grass is
 * `ANSWER.grass`, the crowns `ANSWER.crown`. What moves a thing is this times `Weather.wind`.
 */
export function gustWide(x: number, z: number, t0: number, lag: number, edge: number, dir: readonly [number, number]): number {
	const t = t0 - lag;
	const along = x * dir[0] + z * dir[1];
	const across = x * -dir[1] + z * dir[0];
	const s = frontS(along, across, t);
	const u = fract(s);
	const front = smooth(1, 1 - edge, u) * Math.exp(-Math.max(1 - edge - u, 0) * GUST.trail) * (0.6 + 0.4 * vnoise(across * 0.35, Math.floor(s)));
	const n = vnoise(along * 0.3 - t * 0.75, across * 0.16 + t * 0.05);
	return clamp(front * 1.1 + 0.45 * smooth(0.5, 0.85, n));
}

/** What the wind does at a place now, for whoever stands there (the characters: fur, ears, an aerial, bracing). */
export type WindHere = {
	/** Which way it blows, [x, z], unit. */
	dir: readonly [number, number];
	/** The gust, 0..1: a front arriving is a rise over about half a second, its trail a fall over two or three. */
	gust: number;
	/** How hard it pushes: the weather's strength times (a steady part plus the gust). About 0.2 in a calm lull, 1.2 in a fair gust, 2 in a storm's. */
	push: number;
	/** Seconds since the last front's leading edge passed this place (0 up to about 7): to brace before it, turn away as it hits. */
	since: number;
};
/** The wind at ground point (x, z), second `t`, in weather of strength `wind` blowing `dir` (`Weather.wind`, `Weather.windDir`). */
export function windHere(x: number, z: number, t: number, wind: number, dir: readonly [number, number]): WindHere {
	const gust = gustWide(x, z, t, ANSWER.grass[0], ANSWER.grass[1], dir);
	const s = frontS(x * dir[0] + z * dir[1], x * -dir[1] + z * dir[0], t);
	return { dir, gust, push: wind * (0.2 + gust), since: (1 - fract(s)) * (GUST.spacing / GUST.speed) };
}

const n = (v: number) => (Number.isInteger(v) ? `${v}.0` : `${v}`);
/**
 * The same field in WGSL, for shaders.wgsl.ts COMMON (after `vnoise`; it reads `g.sunDir.w`, the clock, and
 * `g.wind`: x, y the way it blows, z its strength).
 *   gustWide(p, lag, edge), gustAt(p) (the grass's), gustCrown(p) (the crowns'),
 *   frontAt(p): x the seconds since the last front's leading edge passed p, y that front's number.
 *   windDirAt(tm): the way the wind blew at second tm (`g.wind.w` is `Weather.windTurn`, below 0 when it holds still).
 *   gustWideDir(p, tm, dir, edge): gustWide at second tm with the wind blowing along dir (what a leaf met as it let go).
 */
export const WIND_WGSL = /* wgsl */ `
fn frontS(along: f32, across: f32, t: f32) -> f32 {
  return (along - t * ${n(GUST.speed)}) / ${n(GUST.spacing)} + ${n(GUST.wander)} * sin(across * 0.31 + t * 0.2) + 0.5;
}
fn windDirAt(tm: f32) -> vec2f {
  if (g.wind.w < 0.0) { return g.wind.xy; }
  let a = ${n(WIND_TURN.base)} + ${n(WIND_TURN.swing)} * sin(tm * ${n(WIND_TURN.rate)} + g.wind.w);
  return vec2f(cos(a), sin(a));
}
fn gustWide(p: vec3f, lag: f32, edge: f32) -> f32 { return gustWideDir(p, g.sunDir.w - lag, g.wind.xy, edge); }
fn gustWideDir(p: vec3f, t: f32, dir: vec2f, edge: f32) -> f32 {
  let along = dot(p.xz, dir);
  let across = dot(p.xz, vec2f(-dir.y, dir.x));
  let s = frontS(along, across, t);
  let u = fract(s);
  // Each front has its own strength along its length; the count changes where the front is nothing.
  let front = smoothstep(1.0, 1.0 - edge, u) * exp(-max(1.0 - edge - u, 0.0) * ${n(GUST.trail)}) * (0.6 + 0.4 * vnoise(vec2f(across * 0.35, floor(s))));
  let n = vnoise(vec2f(along * 0.3 - t * 0.75, across * 0.16 + t * 0.05));
  return clamp(front * 1.1 + 0.45 * smoothstep(0.5, 0.85, n), 0.0, 1.0);
}
fn gustAt(p: vec3f) -> f32 { return gustWide(p, ${n(ANSWER.grass[0])}, ${n(ANSWER.grass[1])}); }
fn gustCrown(p: vec3f) -> f32 { return gustWide(p, ${n(ANSWER.crown[0])}, ${n(ANSWER.crown[1])}); }
fn frontAt(p: vec3f) -> vec2f {
  let dir = g.wind.xy;
  let s = frontS(dot(p.xz, dir), dot(p.xz, vec2f(-dir.y, dir.x)), g.sunDir.w);
  return vec2f((1.0 - fract(s)) * ${n(GUST.spacing / GUST.speed)}, floor(s));
}
`;

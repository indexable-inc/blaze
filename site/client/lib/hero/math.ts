/**
 * Vectors, 4x4 matrices (column-major Float32Array, as WGSL reads them), a seeded random source and value noise for
 * the fire keeper diorama (client/lib/hero/). Everything here is pure and deterministic: the same seed builds the
 * same model on every machine, so a still can be rendered again.
 */
import { Math } from './dmath';
export type V3 = [number, number, number];
export type M4 = Float32Array;

export const v3 = (x: number, y: number, z: number): V3 => [x, y, z];
export const add = (a: V3, b: V3): V3 => [a[0] + b[0], a[1] + b[1], a[2] + b[2]];
export const sub = (a: V3, b: V3): V3 => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
export const mulS = (a: V3, s: number): V3 => [a[0] * s, a[1] * s, a[2] * s];
export const dot = (a: V3, b: V3) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
export const cross = (a: V3, b: V3): V3 => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
export const len = (a: V3) => Math.hypot(a[0], a[1], a[2]);
export const norm = (a: V3): V3 => {
	const l = len(a) || 1;
	return [a[0] / l, a[1] / l, a[2] / l];
};
export const lerp = (a: number, b: number, t: number) => a + (b - a) * t;
export const lerp3 = (a: V3, b: V3, t: number): V3 => [lerp(a[0], b[0], t), lerp(a[1], b[1], t), lerp(a[2], b[2], t)];
export const clamp = (x: number, a = 0, b = 1) => Math.min(b, Math.max(a, x));
export const smooth = (a: number, b: number, x: number) => {
	const t = clamp((x - a) / (b - a));
	return t * t * (3 - 2 * t);
};
export const TAU = Math.PI * 2;

export function ident(): M4 {
	const m = new Float32Array(16);
	m[0] = m[5] = m[10] = m[15] = 1;
	return m;
}
/** a * b: b is applied first. */
export function mul(a: M4, b: M4): M4 {
	const o = new Float32Array(16);
	for (let c = 0; c < 4; c++)
		for (let r = 0; r < 4; r++) o[c * 4 + r] = a[r] * b[c * 4] + a[4 + r] * b[c * 4 + 1] + a[8 + r] * b[c * 4 + 2] + a[12 + r] * b[c * 4 + 3];
	return o;
}
export function translate(x: number, y: number, z: number): M4 {
	const m = ident();
	m[12] = x;
	m[13] = y;
	m[14] = z;
	return m;
}
export function scale(x: number, y = x, z = x): M4 {
	const m = ident();
	m[0] = x;
	m[5] = y;
	m[10] = z;
	return m;
}
export function rotX(a: number): M4 {
	const m = ident();
	const c = Math.cos(a);
	const s = Math.sin(a);
	m[5] = c;
	m[6] = s;
	m[9] = -s;
	m[10] = c;
	return m;
}
export function rotY(a: number): M4 {
	const m = ident();
	const c = Math.cos(a);
	const s = Math.sin(a);
	m[0] = c;
	m[2] = -s;
	m[8] = s;
	m[10] = c;
	return m;
}
export function rotZ(a: number): M4 {
	const m = ident();
	const c = Math.cos(a);
	const s = Math.sin(a);
	m[0] = c;
	m[1] = s;
	m[4] = -s;
	m[5] = c;
	return m;
}
/** A turn of `a` radians about the unit axis `k`. */
export function rotAxis(k: V3, a: number): M4 {
	const c = Math.cos(a);
	const s = Math.sin(a);
	const t = 1 - c;
	const [x, y, z] = k;
	const m = ident();
	m.set([t * x * x + c, t * x * y + s * z, t * x * z - s * y, 0, t * x * y - s * z, t * y * y + c, t * y * z + s * x, 0, t * x * z + s * y, t * y * z - s * x, t * z * z + c, 0, 0, 0, 0, 1]);
	return m;
}
/** Every matrix given, multiplied left to right (the last is applied to a point first). */
export function chain(...ms: M4[]): M4 {
	let o = ms[0];
	for (let i = 1; i < ms.length; i++) o = mul(o, ms[i]);
	return o;
}
/** Turns about the point `p`: move to it, apply `m`, move back. */
export const about = (p: V3, m: M4): M4 => chain(translate(p[0], p[1], p[2]), m, translate(-p[0], -p[1], -p[2]));
export function xform(m: M4, p: V3): V3 {
	return [m[0] * p[0] + m[4] * p[1] + m[8] * p[2] + m[12], m[1] * p[0] + m[5] * p[1] + m[9] * p[2] + m[13], m[2] * p[0] + m[6] * p[1] + m[10] * p[2] + m[14]];
}
export function xdir(m: M4, p: V3): V3 {
	return [m[0] * p[0] + m[4] * p[1] + m[8] * p[2], m[1] * p[0] + m[5] * p[1] + m[9] * p[2], m[2] * p[0] + m[6] * p[1] + m[10] * p[2]];
}
/** A basis whose local +y runs along `dir`, placed at `at` (for tubes, posts and anything grown along a line). */
export function alongY(at: V3, dir: V3): M4 {
	const y = norm(dir);
	const ref: V3 = Math.abs(y[1]) > 0.95 ? [1, 0, 0] : [0, 1, 0];
	const x = norm(cross(ref, y));
	const z = cross(x, y);
	const m = ident();
	m.set([x[0], x[1], x[2], 0, y[0], y[1], y[2], 0, z[0], z[1], z[2], 0, at[0], at[1], at[2], 1]);
	return m;
}

/**
 * An orthographic view: `right`, `up` and `fwd` are the camera's axes, `centre` the world point in the middle of the
 * picture, `halfW`/`halfH` the half extents in world units, and depth runs from `centre - fwd * range` (0) to
 * `centre + fwd * range` (1).
 */
export function ortho(centre: V3, right: V3, up: V3, fwd: V3, halfW: number, halfH: number, range: number): M4 {
	const m = new Float32Array(16);
	const r = [right, up, fwd];
	const s = [1 / halfW, 1 / halfH, 0.5 / range];
	for (let row = 0; row < 3; row++) {
		for (let c = 0; c < 3; c++) m[c * 4 + row] = r[row][c] * s[row];
		m[12 + row] = -dot(r[row], centre) * s[row];
	}
	m[14] += 0.5;
	m[15] = 1;
	return m;
}

/**
 * mulberry32: a small seeded generator; `r()` is in [0, 1). Its state is an own key (`st`), not a closed-over
 * variable, so a record of the simulation holds it (state.ts).
 */
export function rng(seed: number) {
	const st = { a: seed >>> 0 };
	const r = () => {
		st.a = (st.a + 0x6d2b79f5) >>> 0;
		let t = st.a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	return Object.assign(r, {
		st,
		/** In [a, b). */
		in: (lo: number, hi: number) => lo + (hi - lo) * r(),
		/** One of `xs`. */
		pick: <T>(xs: readonly T[]): T => xs[Math.floor(r() * xs.length)],
		/** -1..1. */
		s: () => r() * 2 - 1,
	});
}
export type Rng = ReturnType<typeof rng>;

function hash2(x: number, y: number): number {
	let h = Math.imul(x | 0, 374761393) ^ Math.imul(y | 0, 668265263);
	h = Math.imul(h ^ (h >>> 13), 1274126177);
	return ((h ^ (h >>> 16)) >>> 0) / 4294967296;
}
/** Value noise in [0, 1], smooth, period-free. */
export function noise2(x: number, y: number): number {
	const xi = Math.floor(x);
	const yi = Math.floor(y);
	const fx = x - xi;
	const fy = y - yi;
	const ux = fx * fx * (3 - 2 * fx);
	const uy = fy * fy * (3 - 2 * fy);
	return lerp(lerp(hash2(xi, yi), hash2(xi + 1, yi), ux), lerp(hash2(xi, yi + 1), hash2(xi + 1, yi + 1), ux), uy);
}
/** Three octaves of `noise2`, in [0, 1]. */
export const fbm2 = (x: number, y: number) => (noise2(x, y) * 4 + noise2(x * 2.03 + 11, y * 2.03 + 5) * 2 + noise2(x * 4.1 + 3, y * 4.1 + 17)) / 7;

/** sRGB hex ("#d6401c") as 0..1 components, still sRGB (the vertex shader turns it linear). */
export function hex(h: string): V3 {
	const n = parseInt(h.slice(1), 16);
	return [((n >> 16) & 255) / 255, ((n >> 8) & 255) / 255, (n & 255) / 255];
}
/** A point on the Catmull-Rom curve through `pts`, `t` in [0, 1] over the whole of it. */
export function spline(pts: readonly V3[], t: number): V3 {
	const n = pts.length - 1;
	const f = clamp(t) * n;
	const i = Math.min(n - 1, Math.floor(f));
	const u = f - i;
	const p0 = pts[Math.max(0, i - 1)];
	const p1 = pts[i];
	const p2 = pts[i + 1];
	const p3 = pts[Math.min(n, i + 2)];
	const o: V3 = [0, 0, 0];
	for (let k = 0; k < 3; k++) {
		o[k] = 0.5 * (2 * p1[k] + (-p0[k] + p2[k]) * u + (2 * p0[k] - 5 * p1[k] + 4 * p2[k] - p3[k]) * u * u + (-p0[k] + 3 * p1[k] - 3 * p2[k] + p3[k]) * u * u * u);
	}
	return o;
}

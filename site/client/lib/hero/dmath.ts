/**
 * `Math` for the simulation, the same to the last bit in every engine. The engines' own sin, cos, atan2, hypot, exp
 * and the rest are each engine's library: Chrome's V8 runs fdlibm ports, Bun's JavaScriptCore the system's libm, and
 * they round apart (of 200 000 arguments: sin 7672, cos 8461, hypot 75257, acos 29294, atan 15424, exp 343, atan2
 * 136). A walk of the simulation in Bun then parts from the same walk in Chrome within its first step and by seconds
 * within minutes: the checks (Bun) would test a scene no visitor (Chrome) sees, and the opening's record (written in
 * Bun, read in Chrome) would not be the page's. scripts/hero-same-check.ts holds the two to one state.
 *
 * Each module whose numbers reach the simulation's state imports this `Math` in place of the global one (`import {
 * Math } from './dmath'`: the module's own binding shadows the global), so its `Math.sin(...)` is this one. These are
 * built only from what IEEE 754 fixes exactly in every engine (+, -, *, /, Math.sqrt, Math.round, bit access):
 * FreeBSD msun's kernels and fdlibm's atan, exp and log, ported; accuracy within a few ulp, not correctly rounded.
 * What IEEE fixes (sqrt, floor, round, min, max, abs, sign, fround, imul ...) is the engine's own. What has no port
 * here throws naming itself rather than run the engine's: write it here first. `Math.random` throws too: the
 * simulation's randomness is math.ts `rng`, seeded.
 *
 * The `**` operator is the engine's pow and cannot be replaced: with an exponent other than a whole number, write
 * `Math.pow` (hero-same-check refuses a `**` with any other exponent in these modules).
 */
const native = globalThis.Math;

const f64 = new Float64Array(1);
const u32 = new Uint32Array(f64.buffer);
/** The high 32 bits of `x` (sign, exponent, top of the mantissa): little-endian, as every engine here is. */
const hi = (x: number) => ((f64[0] = x), u32[1]!);
/** `x` with its high word set to `h`. */
const withHi = (x: number, h: number) => ((f64[0] = x), (u32[1] = h >>> 0), f64[0]);
/** 2^k for a whole k in -1022..1023, from its bits. */
const two = (k: number) => ((u32[0] = 0), (u32[1] = (k + 1023) << 20), f64[0]);
/** y * 2^k for a whole k, in two steps where 2^k alone would be out of range. */
const scale = (y: number, k: number) => (k > 1023 ? y * two(1023) * two(k - 1023) : k < -1022 ? y * two(-1022) * two(k + 1022) : y * two(k));

// ---- sin, cos, tan: Cody-Waite reduction by pi/2 (fdlibm's three 33-bit parts), FreeBSD k_sin.c and k_cos.c ----
const INV_PIO2 = 6.36619772367581382433e-1;
const PIO2_1 = 1.57079632673412561417e0;
const PIO2_2 = 6.07710050630396597660e-11;
const PIO2_3 = 2.02226624871116645580e-21;
const PIO2_3T = 8.47842766036889956997e-32;
/** `x` less the nearest multiple of pi/2, as hi + lo (`redHi`, `redLo`); returns which multiple, mod 4. */
let redHi = 0;
let redLo = 0;
function reduce(x: number): number {
	// fdlibm e_rem_pio2.c's medium case, all three rounds: n * PIO2_k is exact for |n| < 2^20 (each part has 33
	// bits); past that the reduction loses accuracy, the same everywhere.
	const n = native.round(x * INV_PIO2);
	let r = x - n * PIO2_1;
	let t = r;
	let w = n * PIO2_2;
	r = t - w;
	t = r;
	w = n * PIO2_3;
	r = t - w;
	w = n * PIO2_3T - (t - r - w);
	redHi = r - w;
	redLo = r - redHi - w;
	return ((n % 4) + 4) % 4;
}
const S1 = -1.66666666666666324348e-1;
const S2 = 8.33333333332248946124e-3;
const S3 = -1.98412698298579493134e-4;
const S4 = 2.75573137070700676789e-6;
const S5 = -2.50507602534068634195e-8;
const S6 = 1.58969099521155010221e-10;
const kSin = (x: number, y: number) => {
	const z = x * x;
	const w = z * z;
	const r = S2 + z * (S3 + z * S4) + z * w * (S5 + z * S6);
	const v = z * x;
	return x - (z * (0.5 * y - v * r) - y - v * S1);
};
const C1 = 4.16666666666666019037e-2;
const C2 = -1.38888888888741095749e-3;
const C3 = 2.48015872894767294178e-5;
const C4 = -2.75573143513906633035e-7;
const C5 = 2.08757232129817482790e-9;
const C6 = -1.13596475577881948265e-11;
const kCos = (x: number, y: number) => {
	const z = x * x;
	const w = z * z;
	const r = z * (C1 + z * (C2 + z * C3)) + w * w * (C4 + z * (C5 + z * C6));
	const hz = 0.5 * z;
	const v = 1 - hz;
	return v + (1 - v - hz + (z * r - x * y));
};
const PIO4 = 7.85398163397448278999e-1;
function sin(x: number): number {
	if (!Number.isFinite(x)) return Number.NaN;
	if (native.abs(x) <= PIO4) return native.abs(x) < 7.450580596923828e-9 ? x : kSin(x, 0);
	const q = reduce(x);
	return q === 0 ? kSin(redHi, redLo) : q === 1 ? kCos(redHi, redLo) : q === 2 ? -kSin(redHi, redLo) : -kCos(redHi, redLo);
}
function cos(x: number): number {
	if (!Number.isFinite(x)) return Number.NaN;
	if (native.abs(x) <= PIO4) return native.abs(x) < 7.450580596923828e-9 ? 1 : kCos(x, 0);
	const q = reduce(x);
	return q === 0 ? kCos(redHi, redLo) : q === 1 ? -kSin(redHi, redLo) : q === 2 ? -kCos(redHi, redLo) : kSin(redHi, redLo);
}
function tan(x: number): number {
	if (!Number.isFinite(x)) return Number.NaN;
	const q = native.abs(x) <= PIO4 ? ((redHi = x), (redLo = 0), 0) : reduce(x);
	const s = kSin(redHi, redLo);
	const c = kCos(redHi, redLo);
	return q % 2 === 0 ? s / c : -c / s;
}

// ---- atan, atan2: fdlibm s_atan.c and e_atan2.c ----
const ATAN_HI = [4.63647609000806093515e-1, 7.85398163397448278999e-1, 9.82793723247329054082e-1, 1.57079632679489655800e0];
const ATAN_LO = [2.26987774529616870924e-17, 3.06161699786838301793e-17, 1.39033110312309984516e-17, 6.12323399573676603587e-17];
const AT = [
	3.33333333333329318027e-1, -1.99999999998764832476e-1, 1.42857142725034663711e-1, -1.11111104054623557880e-1, 9.09088713343650656196e-2, -7.69187620504482999495e-2,
	6.66107313738753120669e-2, -5.83357013379057348645e-2, 4.97687799461593236017e-2, -3.65315727442169155270e-2, 1.62858201153657823623e-2,
] as const;
function atan(x: number): number {
	if (Number.isNaN(x)) return x;
	const ax = native.abs(x);
	if (ax >= 7.378697629483821e19) return x > 0 ? ATAN_HI[3]! + ATAN_LO[3]! : -ATAN_HI[3]! - ATAN_LO[3]!;
	let id = -1;
	let t = x;
	if (ax < 0.4375) {
		if (ax < 1.862645149230957e-9) return x;
	} else if (ax < 1.1875) {
		if (ax < 0.6875) ((id = 0), (t = (2 * ax - 1) / (2 + ax)));
		else ((id = 1), (t = (ax - 1) / (ax + 1)));
	} else if (ax < 2.4375) ((id = 2), (t = (ax - 1.5) / (1 + 1.5 * ax)));
	else ((id = 3), (t = -1 / ax));
	const z = t * t;
	const w = z * z;
	const s1 = z * (AT[0] + w * (AT[2] + w * (AT[4] + w * (AT[6] + w * (AT[8] + w * AT[10])))));
	const s2 = w * (AT[1] + w * (AT[3] + w * (AT[5] + w * (AT[7] + w * AT[9]))));
	if (id < 0) return t - t * (s1 + s2);
	const r = ATAN_HI[id]! - (t * (s1 + s2) - ATAN_LO[id]! - t);
	return x < 0 ? -r : r;
}
const PI = 3.1415926535897931160e0;
const PI_LO = 1.2246467991473531772e-16;
const neg = (x: number) => x < 0 || Object.is(x, -0);
function atan2(y: number, x: number): number {
	if (Number.isNaN(x) || Number.isNaN(y)) return Number.NaN;
	if (x === 1) return atan(y);
	const m = (neg(y) ? 1 : 0) | (neg(x) ? 2 : 0);
	if (y === 0) return m === 0 || m === 1 ? y : m === 2 ? PI : -PI;
	if (x === 0) return neg(y) ? -PI / 2 : PI / 2;
	if (!Number.isFinite(x)) {
		if (!Number.isFinite(y)) return [PI / 4, -PI / 4, (3 * PI) / 4, (-3 * PI) / 4][m]!;
		return [0, -0, PI, -PI][m]!;
	}
	if (!Number.isFinite(y)) return neg(y) ? -PI / 2 : PI / 2;
	const q = native.abs(y / x);
	const z = q > 1.152921504606847e18 ? PI / 2 + 0.5 * PI_LO : m & 2 && q < 8.673617379884035e-19 ? 0 : atan(q);
	return m === 0 ? z : m === 1 ? -z : m === 2 ? PI - (z - PI_LO) : z - PI_LO - PI;
}
/** From atan2 and the exact sqrt: within a few ulp, worst near +-1. */
const asin = (x: number) => (native.abs(x) > 1 ? Number.NaN : atan2(x, native.sqrt((1 - x) * (1 + x))));
const acos = (x: number) => (native.abs(x) > 1 ? Number.NaN : atan2(native.sqrt((1 - x) * (1 + x)), x));

// ---- exp: fdlibm e_exp.c ----
const LN2_HI = 6.93147180369123816490e-1;
const LN2_LO = 1.90821492927058770002e-10;
const INV_LN2 = 1.44269504088896338700e0;
const P1 = 1.66666666666666019037e-1;
const P2 = -2.77777777770155933842e-3;
const P3 = 6.61375632143793436117e-5;
const P4 = -1.65339022054652515390e-6;
const P5 = 4.13813679705723846039e-8;
function exp(x: number): number {
	if (Number.isNaN(x)) return x;
	if (x > 7.09782712893383973096e2) return Number.POSITIVE_INFINITY;
	if (x < -7.45133219101941108420e2) return 0;
	const ax = native.abs(x);
	let k = 0;
	let h = x;
	let l = 0;
	if (ax > 0.34657359027997264) {
		k = ax < 1.0397207708399179 ? (x < 0 ? -1 : 1) : native.trunc(INV_LN2 * x + (x < 0 ? -0.5 : 0.5));
		h = x - k * LN2_HI;
		l = k * LN2_LO;
	} else if (ax < 3.725290298461914e-9) return 1 + x;
	const r = h - l;
	const t = r * r;
	const c = r - t * (P1 + t * (P2 + t * (P3 + t * (P4 + t * P5))));
	if (k === 0) return 1 - ((r * c) / (c - 2) - r);
	return scale(1 - (l - (r * c) / (2 - c) - h), k);
}

// ---- log: fdlibm e_log.c ----
const LG1 = 6.666666666666735130e-1;
const LG2 = 3.999999999940941908e-1;
const LG3 = 2.857142874366239149e-1;
const LG4 = 2.222219843214978396e-1;
const LG5 = 1.818357216161805012e-1;
const LG6 = 1.531383769920937332e-1;
const LG7 = 1.479819860511658591e-1;
function log(x: number): number {
	if (Number.isNaN(x) || x < 0) return Number.NaN;
	if (x === 0) return Number.NEGATIVE_INFINITY;
	if (x === Number.POSITIVE_INFINITY) return x;
	let k = 0;
	if (x < 2.2250738585072014e-308) ((k -= 54), (x *= 18014398509481984));
	let hx = hi(x);
	k += (hx >>> 20) - 1023;
	hx &= 0x000fffff;
	const i = (hx + 0x95f64) & 0x100000;
	x = withHi(x, hx | (i ^ 0x3ff00000));
	k += i >>> 20;
	const f = x - 1;
	const dk = k;
	if ((0x000fffff & (2 + hx)) < 3) {
		if (f === 0) return k === 0 ? 0 : dk * LN2_HI + dk * LN2_LO;
		const R = f * f * (0.5 - 0.33333333333333333 * f);
		return k === 0 ? f - R : dk * LN2_HI - (R - dk * LN2_LO - f);
	}
	const s = f / (2 + f);
	const z = s * s;
	const w = z * z;
	const t1 = w * (LG2 + w * (LG4 + w * LG6));
	const t2 = z * (LG1 + w * (LG3 + w * (LG5 + w * LG7)));
	const R = t2 + t1;
	if (((hx - 0x6147a) | (0x6b851 - hx)) > 0) {
		const hfsq = 0.5 * f * f;
		return k === 0 ? f - (hfsq - s * (hfsq + R)) : dk * LN2_HI - (hfsq - (s * (hfsq + R) + dk * LN2_LO) - f);
	}
	return k === 0 ? f - s * (f - R) : dk * LN2_HI - (s * (f - R) - dk * LN2_LO - f);
}

/**
 * x^y: a whole y up to 64 by squaring (exact where the product is), else exp(y log x), whose error grows with |y log x|
 * (about that many ulp: fine for the eases and falloffs the simulation raises to a power).
 */
function pow(x: number, y: number): number {
	if (y === 0) return 1;
	if (Number.isNaN(x) || Number.isNaN(y)) return Number.NaN;
	if (native.trunc(y) === y && native.abs(y) <= 64) {
		let r = 1;
		let b = x;
		for (let n = native.abs(y); n > 0; n = native.trunc(n / 2), b *= b) if (n % 2) r *= b;
		return y < 0 ? 1 / r : r;
	}
	if (x < 0) return Number.NaN;
	if (x === 0) return y > 0 ? 0 : Number.POSITIVE_INFINITY;
	return exp(y * log(x));
}

/** The square root of the sum of squares, plainly: exact sqrt of a sum rounded the same everywhere. */
function hypot(...v: number[]): number {
	let s = 0;
	for (const x of v) s += x * x;
	return native.sqrt(s);
}

const none = (name: string) => () => {
	throw new Error(`dmath.ts: Math.${name} has no deterministic version here; the engine's own differs between Bun and Chrome: write one in dmath.ts`);
};
const own = Object.fromEntries(Object.getOwnPropertyNames(native).map((k) => [k, (native as unknown as Record<string, unknown>)[k]]));
for (const k of ['expm1', 'log1p', 'log2', 'log10', 'cbrt', 'sinh', 'cosh', 'tanh', 'asinh', 'acosh', 'atanh', 'f16round']) own[k] = none(k);
own.random = () => {
	throw new Error('dmath.ts: Math.random in the simulation: its randomness is math.ts `rng`, seeded');
};
/** The simulation's Math: `import { Math } from './dmath'`. */
export const Math: typeof globalThis.Math = Object.freeze(Object.assign(own, { sin, cos, tan, atan, atan2, asin, acos, exp, log, pow, hypot }) as unknown as typeof globalThis.Math);

/**
 * The storm sea's wave bands, in one table that two readers share: client/lib/film/water.wgsl.ts unrolls it into the
 * ocean's height function, and a scene asks `ride` for the sea under a hull so a ship heaves and leans on the same
 * hills the shader draws. Lengths in metres, angles in radians, time in seconds.
 *
 * A band is one train of waves: `lambda` long, travelling along (`dx`, `dz`), `amp` high as a fraction of the
 * World's `waves` (so the whole sea scales with one number), `phase` its offset. Deep-water dispersion gives its
 * speed (omega^2 = g k). The first `LONG` bands are the swell (the hills a ray is marched against and a ship rides);
 * the rest are the wind sea riding on them, down to waves several metres long. Below that the shader uses noise:
 * shorter trains of sines read as a grating.
 */

const G = 9.81;
/** The way the storm's swell runs: across the storm scene's line of sight and toward the camera, so its ridges recede. */
const HEADING = 1.98;
/** How far a band drags the bands shorter than itself toward its crests, in its own amplitudes. */
export const DRAG = 1.0;
/** The bands a ray is marched against and a hull rides. */
export const LONG = 6;

export type Band = {
	lambda: number;
	k: number;
	dx: number;
	dz: number;
	amp: number;
	omega: number;
	phase: number;
};

/** The swell: [wavelength, heading offset in degrees, amplitude as a fraction of `waves`]. Close lengths beat into groups. */
const SWELL: [number, number, number][] = [
	[210, 0, 0.46],
	[150, -14, 0.34],
	[110, 22, 0.26],
	[82, -34, 0.2],
	[60, 9, 0.15],
	[44, -21, 0.11],
];
/** The wind sea: each band this much shorter than the last, as steep, spread wider about the wind. */
const WIND = 6;
const RATIO = 1.42;

function make(): Band[] {
	const out: Band[] = [];
	const push = (lambda: number, deg: number, amp: number, i: number) => {
		const k = (2 * Math.PI) / lambda;
		const a = HEADING + (deg * Math.PI) / 180;
		// A fixed, well-spread phase per band (the golden angle), so the sea is the same every run.
		out.push({ lambda, k, dx: Math.cos(a), dz: Math.sin(a), amp, omega: Math.sqrt(G * k), phase: (i * 2.399963 + 0.7) % (2 * Math.PI) });
	};
	SWELL.forEach(([l, d, a], i) => {
		push(l, d, a, i);
	});
	const [l0, , a0] = SWELL[SWELL.length - 1]!;
	for (let j = 1; j <= WIND; j++) {
		const i = SWELL.length + j - 1;
		// Spread: alternating sides of the wind, wider as the waves shorten (short waves answer every gust).
		const spread = (18 + 5 * j) * (j % 2 ? 1 : -1) * (0.55 + 0.45 * Math.sin(j * 1.7));
		push(l0 / RATIO ** j, spread, a0 / RATIO ** j, i);
	}
	return out;
}

export const BANDS: Band[] = make();

/**
 * How much of the swell is left at the centre of a calm of radius `r` (the dome's water): all of it while the calm
 * is a point, a twenty-fifth once it is wide. The shader uses the same floor (`seaAmp` in water.wgsl.ts).
 */
export function calmFloor(r: number): number {
	return 1 + (0.04 - 1) * Math.min(1, Math.max(0, r / 40));
}

/** The swell's height at (x, z) at time t, for a sea of amplitude `waves`: the shader's `seaM`. */
export function swell(x: number, z: number, t: number, waves: number): number {
	let px = x;
	let pz = z;
	let h = 0;
	for (let i = 0; i < LONG; i++) {
		const b = BANDS[i]!;
		const th = (px * b.dx + pz * b.dz) * b.k - b.omega * t + b.phase;
		const u = 0.5 + 0.5 * Math.cos(th);
		const a = b.amp * waves;
		h += a * (2 * u * u - 0.75);
		const d = DRAG * a * Math.sin(th);
		px += b.dx * d;
		pz += b.dz * d;
	}
	return h;
}

/** The sea under a hull at (x, z): its height and its slope along x and z (metres per metre), over a hull `span` long. */
export function ride(x: number, z: number, t: number, waves: number, span = 12): { y: number; sx: number; sz: number } {
	const e = span / 2;
	return {
		y: swell(x, z, t, waves),
		sx: (swell(x + e, z, t, waves) - swell(x - e, z, t, waves)) / span,
		sz: (swell(x, z + e, t, waves) - swell(x, z - e, t, waves)) / span,
	};
}

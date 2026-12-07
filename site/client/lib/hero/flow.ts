/**
 * The air round what stands in the clearing: what the wind knows of the world, so what it carries goes round things
 * and never through them. Solved once, on the CPU, when the engine starts; the shader reads it as four small
 * textures (COMMON's `airAt`, `carry`, `keepOut`, `shelterAt`), so each frame's cost is a few texture reads a card.
 *
 *   A  the flow round the tall things (1 m and up), a 2D potential flow (Laplace, solved by over-relaxation) for a
 *      free wind along +x and one along +z: any wind is the sum of the two (the flow is linear in it). Air goes
 *      round the sides, faster at the corners, and stands still at a face it meets square on. Above a thing it
 *      blends back to the free wind (`tall`).
 *   B  what is solid (and in its g channel how far each place is from the nearest footprint: `footDist`, which keeps
 *      a fallen leaf out, `leafOut`). Every solid stands from the ground to its top, so what is solid is a height field: `stands`,
 *      per texel the highest top of anything that reaches into the texel at all, rounded up, read unfiltered. A point
 *      higher than that is outside every solid, exactly (no blur across a face, no stacking a plinth hides). Then
 *      `rise`, the low things' tops blurred outward (what is carried low rides up over a crate; whole for a texel's
 *      diagonal past the footprint, so a filtered read anywhere over it is its whole height), and `tall`, the tall
 *      things' tops blurred outward (how high the flow round them reaches).
 *   D  the tall things alone (`tallFoot`): how far each place is from the nearest of their footprints, and their tops,
 *      whole for a texel's diagonal past the footprint. What the air carries is put out of a tall thing along that
 *      distance's slope (`keepOut`), which a low thing next to it does not bend.
 *   C  the lee, for the wind's direction now (`shelter`): how sheltered a place on the ground is by what stands
 *      upwind of it, and how tall that is. Recomputed when the wind turns more than `TURN` (every few seconds at
 *      most: the wind's direction drifts slowly, sky.ts). Its other two channels never change: the ground's height
 *      and how much grass grows there (`groundAt`: where a leaf comes to lie, and how deep in the grass).
 *
 * The solids are the walkers' (`bodySolids`) with the machine and the trees as the air knows them (world.ts
 * `MACHINE_AIR`, `TRUNKS_AIR`).
 * scripts/hero-air-check.ts proves that nothing the wind carries is drawn inside one.
 */
import { Math } from './dmath';
import { bodySolids } from './body';
import { solidDist } from './nav';
import { FLOOR, MACHINE_AIR, PAD, SLAB, SOLIDS, type Solid, TRUNKS_AIR, grows, heightAt, slabAt, underNestRoof } from './world';

/** The ground the air is solved over, metres (outside it the wind is free and nothing stands). */
export const AIR = { x0: -16, z0: -15, size: 30 } as const;
/** Texels across A and C, and across B (finer: it says where a surface is). */
export const AIR_N = 120;
export const SOLID_N = 240;
/** Ranges the textures (rgba8unorm) hold: flow in free-wind units, heights in metres. */
export const AIR_RANGE = { flow: 2.5, height: 10 } as const;
/**
 * What is this tall or more the flow (A) goes round; what is lower all that is carried rides over. What is carried
 * within LIFT_REACH of a tall thing's top rides over it too (keepOut, airAtWhen): what it can clear, it clears, by its
 * own height and not the thing's. (A wind line at 0.97 m beside a 1.02 m drum was put round its rim, and the flow,
 * too coarse for a drum, bent it there: it popped 1.2 a second and turned 3.3 a second; hero-wind-check --shift.)
 */
export const TALL = 1;
/**
 * How far under a tall thing's top what is carried still rides over it (metres): what flies at one height goes round
 * from 10 cm lower; what rises through it is blended over 20 cm (overTall). (At half a metre seeds at 0.75 m rode 60 cm
 * up over the 1.2 m terminal, climbing 8 m/s, and popped.)
 */
export const LIFT_REACH = 0.35;
/** How far the wind may turn (radians) before the lee is worked out again. */
export const TURN = 0.02;
/** How far from a surface what the wind carries keeps, metres (the textures' error is well under it). */
export const AIR_GAP = 0.07;
/** The distances to a footprint B holds (metres, either way). */
export const FOOT = 1.6;
/** How far from every footprint a thing lying on the ground keeps (metres): more than B's texel reaches past one, so `standsAt` agrees it is out. */
export const LAY = 0.19;
/** The ground's heights C holds (metres): the meadow lies well inside them. */
export const GROUND_RANGE = { lo: -0.3, hi: 0.9 } as const;
/** The pad's slabs that are there, a bit each (row by row from PAD's corner): the shader's `groundAt` knows the pad exactly. */
export const SLAB_MASK = (() => {
	let m = 0;
	for (let j = 0; j < PAD.nz; j++) for (let i = 0; i < PAD.nx; i++) if (slabAt(PAD.x0 + (i + 0.5) * SLAB, PAD.z0 + (j + 0.5) * SLAB)) m |= 1 << (j * PAD.nx + i);
	return m >>> 0;
})();
/** Where on the ground a leaf lies (metres above y 0): on a slab its top, else the meadow. The CPU twin of the shader's `groundAt` (to within C's texel). */
export const groundHeight = (x: number, z: number): number => (slabAt(x, z) ? FLOOR : heightAt(x, z));
/** Over-relaxation sweeps for the flow (it starts from the free wind, exact far from anything). */
const ITERATIONS = 300;

/**
 * The solids the air goes round, each its top as a height above y 0 (a walker's `h` is how far a thing stands
 * above the ground or the pad it stands on: a crate on the slabs is 0.1 higher than its `h`).
 */
export function airSolids(): Solid[] {
	const air = new Set(['machine', 'machine-rear', 'tree', 'great-tree']);
	// (The desk and what the robot builds have their tops above y 0 already, projects.ts: a bird lights on the feeder's tray.)
	const stood = [...SOLIDS.filter((s) => !air.has(s.name)), ...TRUNKS_AIR].map((s) => (s.name === 'desk' || s.name.startsWith('works') || s.name === 'heap' ? s : { ...s, h: s.h + (slabAt(s.x, s.z) ? FLOOR : Math.max(0, heightAt(s.x, s.z))) }));
	return [...bodySolids(stood), ...MACHINE_AIR];
}

const byte = (v: number, lo: number, hi: number) => Math.max(0, Math.min(255, Math.round(((v - lo) / (hi - lo)) * 255)));
const smooth = (a: number, b: number, x: number) => {
	const t = Math.max(0, Math.min(1, (x - a) / (b - a)));
	return t * t * (3 - 2 * t);
};

export type Air = {
	/** A: AIR_N x AIR_N, rgba8: the flow for a free wind along +x (r, g: its x and z) and along +z (b, a). */
	flow: Uint8Array;
	/** B: SOLID_N x SOLID_N, rgba8: stands (rounded up), the distance to the nearest footprint (FOOT, negative inside), rise, tall. */
	solid: Uint8Array;
	/**
	 * D: SOLID_N x SOLID_N, rgba8: the tall things alone (`TALL` and up): the distance to the nearest of their footprints
	 * (FOOT, negative inside), and their top (whole for `SPREAD` past the footprint, rounded up); then the low things'
	 * top, held whole over their rise (`SPREAD` and `RISE_RAMP`) and rounded up as the rise is, so that the rise over
	 * it is the ramp's shape alone (keepOut).
	 */
	tallFoot: Uint8Array;
	/** C's two fixed channels, per texel: the meadow's height and how much grass grows there (b, a). */
	ground: Uint8Array;
	/** B's distance and top as numbers (the lee reads them). */
	dist: Float32Array;
	top: Float32Array;
	/** The solve's largest residual at the end (a check that it converged), free-wind units per texel. */
	residual: number;
};

/**
 * How far past a footprint B's rise and D's top hold its whole height (metres): a texel's diagonal, so a filtered read
 * anywhere over the footprint mixes only texels that hold all of it.
 */
const SPREAD = (AIR.size / SOLID_N) * Math.SQRT2 + 1e-4;
/**
 * How far past SPREAD a low thing's rise falls away to nothing (metres). The lift is the ramp's curve times the speed
 * squared: a seed carried at 2.4 m/s over a 0.52 m crate up a 0.5 m ramp was lifted at up to 70 m/s², 1.3 art px
 * of a frame's second difference, and seeds popped 3.4 a second (hero-wind-check); up a metre, a quarter of that.
 */
const RISE_RAMP = 1;
/** Works out A, B and D. About 20 ms. */
export function solveAir(solids: Solid[] = airSolids()): Air {
	// ---- B: what is solid ----
	const n = SOLID_N;
	const h = AIR.size / n;
	const dist = new Float32Array(n * n).fill(2);
	const top = new Float32Array(n * n);
	const topIn = new Float32Array(n * n);
	const stands = new Float32Array(n * n);
	const rise = new Float32Array(n * n);
	// (A texel's square reaches a footprint if its middle is within half its diagonal of it.)
	const reachIn = h * Math.SQRT1_2 + 1e-4;
	const tall = new Float32Array(n * n);
	const tallDist = new Float32Array(n * n).fill(2);
	const tallTop = new Float32Array(n * n);
	const lowHeld = new Float32Array(n * n);
	const reach = 1.6;
	for (const s of solids) {
		const ext = Math.max(s.hx, s.hz) * 1.5 + reach;
		const i0 = Math.max(1, Math.floor((s.x - ext - AIR.x0) / h)), i1 = Math.min(n - 2, Math.ceil((s.x + ext - AIR.x0) / h));
		const j0 = Math.max(1, Math.floor((s.z - ext - AIR.z0) / h)), j1 = Math.min(n - 2, Math.ceil((s.z + ext - AIR.z0) / h));
		for (let j = j0; j <= j1; j++)
			for (let i = i0; i <= i1; i++) {
				const k = j * n + i;
				const d = solidDist(s, AIR.x0 + (i + 0.5) * h, AIR.z0 + (j + 0.5) * h);
				if (d < dist[k]) {
					dist[k] = d;
					top[k] = s.h;
				}
				if (d < 0) topIn[k] = Math.max(topIn[k], s.h);
				if (d < reachIn) stands[k] = Math.max(stands[k], s.h);
				if (s.h < TALL) {
					rise[k] = Math.max(rise[k], s.h * (1 - smooth(SPREAD, SPREAD + RISE_RAMP, d)));
					lowHeld[k] = Math.max(lowHeld[k], s.h * (1 - smooth(SPREAD + RISE_RAMP, SPREAD + RISE_RAMP + 0.4, d)));
				} else {
					tall[k] = Math.max(tall[k], s.h * (1 - smooth(0, 1.5, d)));
					tallDist[k] = Math.min(tallDist[k], d);
					if (d < SPREAD) tallTop[k] = Math.max(tallTop[k], s.h);
				}
			}
	}
	const solid = new Uint8Array(n * n * 4);
	const tallFoot = new Uint8Array(n * n * 4);
	const up = (v: number) => Math.min(255, Math.ceil((v / AIR_RANGE.height) * 255 - 1e-6));
	for (let k = 0; k < n * n; k++) {
		// (Where things overlap, the highest of them; outside, the nearest one's top.)
		if (topIn[k] > 0) top[k] = topIn[k];
		solid[k * 4] = up(stands[k]);
		solid[k * 4 + 1] = byte(dist[k], -FOOT, FOOT);
		// (Rounded up, as stands is: over a low thing's footprint the rise is never under its top.)
		solid[k * 4 + 2] = up(rise[k]);
		solid[k * 4 + 3] = byte(tall[k], 0, AIR_RANGE.height);
		tallFoot[k * 4] = byte(tallDist[k], -FOOT, FOOT);
		tallFoot[k * 4 + 1] = up(tallTop[k]);
		tallFoot[k * 4 + 2] = up(lowHeld[k]);
	}

	// ---- A: the flow round the tall things ----
	const m = AIR_N;
	const g = AIR.size / m;
	const wall = new Uint8Array(m * m);
	for (const s of solids) {
		if (s.h < TALL) continue;
		const ext = Math.max(s.hx, s.hz) * 1.5 + g;
		const i0 = Math.max(1, Math.floor((s.x - ext - AIR.x0) / g)), i1 = Math.min(m - 2, Math.ceil((s.x + ext - AIR.x0) / g));
		const j0 = Math.max(1, Math.floor((s.z - ext - AIR.z0) / g)), j1 = Math.min(m - 2, Math.ceil((s.z + ext - AIR.z0) / g));
		for (let j = j0; j <= j1; j++) for (let i = i0; i <= i1; i++) if (solidDist(s, AIR.x0 + (i + 0.5) * g, AIR.z0 + (j + 0.5) * g) < 0) wall[j * m + i] = 1;
	}
	// The potential of each free wind, from the free wind's own (exact far away) and held there on the edge.
	const px = new Float64Array(m * m);
	const pz = new Float64Array(m * m);
	for (let j = 0; j < m; j++) for (let i = 0; i < m; i++) {
		px[j * m + i] = i * g;
		pz[j * m + i] = j * g;
	}
	// (A wall's side holds no flow through it: a wall neighbour stands in as the cell itself, so each open cell
	// takes the mean of its open neighbours. Their weights, 1/count or 0, are worked out once.)
	const open: number[] = [];
	const wt = new Float64Array(m * m * 4);
	for (let j = 1; j < m - 1; j++)
		for (let i = 1; i < m - 1; i++) {
			const k = j * m + i;
			if (wall[k]) continue;
			const c = 4 - wall[k - 1] - wall[k + 1] - wall[k - m] - wall[k + m];
			if (!c) continue;
			open.push(k);
			wt[k * 4] = wall[k - 1] ? 0 : 1 / c;
			wt[k * 4 + 1] = wall[k + 1] ? 0 : 1 / c;
			wt[k * 4 + 2] = wall[k - m] ? 0 : 1 / c;
			wt[k * 4 + 3] = wall[k + m] ? 0 : 1 / c;
		}
	const cells = Int32Array.from(open);
	const omega = 1.9;
	let residual = 0;
	for (let it = 0; it < ITERATIONS; it++) {
		residual = 0;
		for (let q = 0; q < cells.length; q++) {
			const k = cells[q];
			const a = wt[k * 4], b = wt[k * 4 + 1], c = wt[k * 4 + 2], d = wt[k * 4 + 3];
			const dx = a * px[k - 1] + b * px[k + 1] + c * px[k - m] + d * px[k + m] - px[k];
			const dz = a * pz[k - 1] + b * pz[k + 1] + c * pz[k - m] + d * pz[k + m] - pz[k];
			px[k] += omega * dx;
			pz[k] += omega * dz;
			const r = Math.max(Math.abs(dx), Math.abs(dz));
			if (r > residual) residual = r;
		}
	}
	const flow = new Uint8Array(m * m * 4);
	const grad = (p: Float64Array, k: number, step: number) => {
		const a = wall[k - step] ? p[k] : p[k - step];
		const b = wall[k + step] ? p[k] : p[k + step];
		const span = (wall[k - step] ? 0 : 1) + (wall[k + step] ? 0 : 1);
		return span ? (b - a) / (span * g) : 0;
	};
	for (let j = 0; j < m; j++)
		for (let i = 0; i < m; i++) {
			const k = j * m + i;
			const edge = i === 0 || j === 0 || i === m - 1 || j === m - 1;
			const v = wall[k] ? [0, 0, 0, 0] : edge ? [1, 0, 0, 1] : [grad(px, k, 1), grad(px, k, m), grad(pz, k, 1), grad(pz, k, m)];
			for (let c = 0; c < 4; c++) flow[k * 4 + c] = byte(v[c], -AIR_RANGE.flow, AIR_RANGE.flow);
		}
	// ---- C's fixed half: the meadow (its height at the texel's middle; the grass, the share of four points it grows at) ----
	const ground = new Uint8Array(m * m * 2);
	for (let j = 0; j < m; j++)
		for (let i = 0; i < m; i++) {
			const x = AIR.x0 + (i + 0.5) * g, z = AIR.z0 + (j + 0.5) * g;
			let grass = 0;
			for (const [a, b] of [[-0.25, -0.25], [0.25, -0.25], [-0.25, 0.25], [0.25, 0.25]]) grass += grows(x + a * g, z + b * g) ? 0.25 : 0;
			ground[(j * m + i) * 2] = byte(heightAt(x, z), GROUND_RANGE.lo, GROUND_RANGE.hi);
			ground[(j * m + i) * 2 + 1] = byte(grass, 0, 1);
		}
	return { flow, solid, tallFoot, ground, dist, top, residual: residual / g };
}

/**
 * C for a wind along `dir` (unit, x and z): per texel, how sheltered the ground is (r, 0..1) and the height of what
 * shelters it (g). A thing H tall shelters what is downwind of it for about five times H, the most just behind it;
 * the shader takes the shelter away above that height. Looked for 6 m upwind.
 */
export function shelterFor(air: Air, dir: readonly [number, number]): Uint8Array {
	const m = AIR_N;
	const g = AIR.size / m;
	const out = new Uint8Array(m * m * 4);
	for (let j = 0; j < m; j++)
		for (let i = 0; i < m; i++) {
			const [best, by] = shelterOf(air, dir, AIR.x0 + (i + 0.5) * g, AIR.z0 + (j + 0.5) * g);
			const k = (j * m + i) * 4;
			out[k] = byte(best, 0, 1);
			out[k + 1] = byte(by, 0, AIR_RANGE.height);
			out[k + 2] = air.ground[(j * m + i) * 2];
			out[k + 3] = air.ground[(j * m + i) * 2 + 1];
		}
	return out;
}

/**
 * The shelter at ground point (x, z) from the wind blowing along `dir`: how much (0..1), from the best of what stands
 * upwind within 6 m, and how tall that is (metres). `shelterFor` asks it of each texel.
 */
function shelterOf(air: Air, dir: readonly [number, number], x: number, z: number): [number, number] {
	const n = SOLID_N;
	const h = AIR.size / n;
	let best = 0, by = 0;
	for (let s = 1; s <= 24; s++) {
		const d = s * 0.25;
		const i = Math.floor((x - dir[0] * d - AIR.x0) / h), j = Math.floor((z - dir[1] * d - AIR.z0) / h);
		if (i < 0 || j < 0 || i >= n || j >= n) continue;
		const H = air.dist[j * n + i] < 0 ? air.top[j * n + i] : 0;
		if (H < 0.15) continue;
		const sh = Math.max(0, 1 - d / Math.min(6, 5 * H));
		if (sh > best) {
			best = sh;
			by = H;
		}
	}
	return [best, by];
}

/** How sheltered (x, y, z) is from the wind along `dir`, the shelter fading above what gives it (as the shader's `shelterAt` reads it), for one point. */
export function leePoint(air: Air, dir: readonly [number, number], x: number, y: number, z: number, roofBuilt = false): number {
	const [best, hs] = shelterOf(air, dir, x, z);
	const k = Math.max(0, Math.min(1, (y - 0.6 * hs) / (0.5 * hs + 0.2)));
	const base = best * (1 - k * k * (3 - 2 * k));
	return roofBuilt && underNestRoof(x, y, z) ? Math.max(base, 0.72) : base;
}

const w = (v: number) => (Number.isInteger(v) ? `${v}.0` : `${+v.toFixed(6)}`);
/**
 * The air in the shader (COMMON). Group 0's bindings 1 to 4 (engine.ts). Every function here is a few texture reads;
 * `carry` is a short march of them, for what moves with the wind (cards, falling leaves), in their vertices only.
 */
/**
 * The tall things, each judged on its own by what is carried (overTall): its footprint as nav.ts `solidDist` has it
 * (x, z, hx, hz; cos and sin of its yaw, its radius or -1, its top, negative for one nothing rides over). Nothing rides
 * over the trees: their solid is the trunk up to the crown's top, and what flies that high goes through the leaves.
 * (One field of the tops near p, held over each rise, could not say which thing a carried one is over: where a 4.9 m
 * stack's held top fell away beside the 2.1 m cabinets, a wind line riding over the cabinets dropped 37 cm in a frame.)
 */
function clearable(): string {
	const ss = airSolids().filter((s) => s.h >= TALL);
	const a = ss.map((s) => `vec4f(${w(s.x)}, ${w(s.z)}, ${w(s.hx)}, ${w(s.hz)})`);
	const b = ss.map((s) => `vec4f(${w(Math.cos(s.yaw))}, ${w(Math.sin(s.yaw))}, ${w(s.r ?? -1)}, ${w(s.name === 'tree' || s.name === 'great-tree' ? -s.h : s.h)})`);
	return `const CLEAR_N = ${ss.length};\nconst CLEAR_AT = array<vec4f, ${ss.length}>(${a.join(', ')});\nconst CLEAR_HOW = array<vec4f, ${ss.length}>(${b.join(', ')});`;
}

export const AIR_WGSL = /* wgsl */ `
@group(0) @binding(1) var airFlow: texture_2d<f32>;
@group(0) @binding(2) var airSolid: texture_2d<f32>;
@group(0) @binding(3) var airLee: texture_2d<f32>;
@group(0) @binding(4) var airSamp: sampler;
@group(0) @binding(6) var airTall: texture_2d<f32>;
fn airUv(p: vec2f) -> vec2f { return (p - vec2f(${w(AIR.x0)}, ${w(AIR.z0)})) / ${w(AIR.size)}; }
// How high what stands at p reaches: nothing above it is inside a solid (the texel's own value, never blended with a
// neighbour's, and rounded up).
fn standsAt(p: vec2f) -> f32 {
  let ij = clamp(vec2i(floor(airUv(p) * ${w(SOLID_N)})), vec2i(0), vec2i(${SOLID_N - 1}));
  return textureLoad(airSolid, ij, 0).x * ${w(AIR_RANGE.height)};
}
// Near p: how high what is carried low must ride (over a crate), and how high the flow round the tall things reaches.
fn riseAt(p: vec2f) -> vec2f {
  return textureSampleLevel(airSolid, airSamp, airUv(p), 0.0).zw * ${w(AIR_RANGE.height)};
}
// How sheltered p is from the wind now (0..1): by what stands upwind of it, if that is taller than p is high.
// How far p is from the nearest solid's footprint (metres, negative inside, within FOOT), filtered: it changes
// smoothly as p moves.
fn footDist(p: vec2f) -> f32 {
  return textureSampleLevel(airSolid, airSamp, airUv(p), 0.0).y * ${w(2 * FOOT)} - ${w(FOOT)};
}
// D: how far p is from the nearest tall thing's footprint (metres, negative inside, within FOOT, filtered: it changes
// smoothly as p moves), and how high the tall things there reach (whole anywhere over a footprint).
fn tallFoot(p: vec2f) -> vec2f {
  let c = textureSampleLevel(airTall, airSamp, airUv(p), 0.0);
  return vec2f(c.x * ${w(2 * FOOT)} - ${w(FOOT)}, c.y * ${w(AIR_RANGE.height)});
}
// What is carried at p, flying at height hy, and the tall things it can clear (CLEAR_*): x how much it rides over
// them (0..1), the most any one of them takes it, as hy is within LIFT_REACH of that one's top, over a ramp from its
// footprint; y how far up that takes p (the gap and 10 cm over the top, clear of keepOut's push below, times the
// same). hy is the height it flies at, the same the whole flight (the height its carry runs at): judged on p's own
// height, which bobs, a 20 cm band switching a half-metre lift made every bob a jump (seeds popped 8 to 13 a second).
// held: hy is one height the whole flight (the wind lines, the seeds), and whether it rides over is yes or no, 10 cm
// below LIFT_REACH under the top; else a 20 cm band of hy blends the two, for what rises through it (the embers).
// (Blended for a held height too, a wind line at 0.58 m went 0.6 of the way over the 1.02 m drum, for good: lifted
// to 0.97 m, under the top, and its flow 0.6 free, it went half through the drum and half round, shaking 1.6 px.)
// The ramp is RISE_RAMP or six times the lift, whichever is longer: its bend, 6 lift / ramp², is under 1/(6 lift) a
// metre. (At three times, seeds carried 6 m/s in a storm up 60 cm over the 1.2 m terminal popped at the ramp's ends.)
// The flow is the free wind's (dir) in that measure (airAtWhen): what goes over a drum does not also swerve round it;
// less where the free wind would take it, in its next half metre, into a tall thing it goes round, whose flow it
// keeps there. (Over the 1.1 m socket in the free wind a wind line ran into the 15 cm between it and the 3 m firebox,
// and keepOut threw it 14 cm round in a frame. Judged on how near that thing was, not on where the wind takes it, a
// line over a drum 28 cm off the cabinets' end kept their flow, which parts round the drum: it swerved 50 degrees in a
// tenth of a second, over the drum.)
${clearable()}
fn clearDist(i: i32, xz: vec2f) -> f32 {
  let a = CLEAR_AT[i];
  let b = CLEAR_HOW[i];
  let dx = xz - a.xy;
  if (b.z >= 0.0) { return length(dx) - b.z; }
  let uv = abs(vec2f(dx.x * b.x - dx.y * b.y, dx.x * b.y + dx.y * b.x)) - a.zw;
  return length(max(uv, vec2f(0.0))) + min(max(uv.x, uv.y), 0.0);
}
fn overTall(p: vec3f, hy: f32, dir: vec2f, held: bool) -> vec2f {
  var o = vec2f(0.0);
  var round = 0.0;
  for (var i = 0; i < CLEAR_N; i++) {
    let b = CLEAR_HOW[i];
    let d = clearDist(i, p.xz);
    let over = select(0.0, select(smoothstep(b.w - ${w(LIFT_REACH + 0.2)}, b.w - ${w(LIFT_REACH)}, hy), step(b.w - ${w(LIFT_REACH + 0.1)}, hy), held), b.w > 0.0);
    round = max(round, (1.0 - over) * (1.0 - smoothstep(${w(SPREAD)}, ${w(SPREAD + 0.3)}, clearDist(i, p.xz + dir * 0.5))));
    if (over <= 0.0) { continue; }
    let top = b.w + AIR_GAP + 0.1;
    let k = over * (1.0 - smoothstep(${w(SPREAD)}, ${w(SPREAD)} + max(${w(RISE_RAMP)}, 6.0 * wanted(top - hy)), d));
    o = max(o, vec2f(k, k * wanted(top - p.y)));
  }
  return vec2f(o.x * (1.0 - round), o.y);
}
// The clearance still wanted when x is how far under it p is: a smooth max with 0 over 15 cm either way, never under
// max(x, 0) (4 cm at 0). (A sharper one, over 8 cm, set what fell onto a low thing's top down hard: seeds popped.)
fn wanted(x: f32) -> f32 {
  let h = clamp(0.5 + x / 0.3, 0.0, 1.0);
  return x * h + 0.15 * h * (1.0 - h);
}
fn shelterAt(p: vec3f) -> f32 {
  let c = textureSampleLevel(airLee, airSamp, airUv(p.xz), 0.0);
  let hs = c.y * ${w(AIR_RANGE.height)};
  return c.x * (1.0 - smoothstep(0.6 * hs, 1.1 * hs + 0.2, p.y));
}
// The air's flow at p, across the ground, in units of the free wind (g.wind.xy at 1): round the sides of what stands,
// faster at its corners, still at a face it meets square on; free again above it; slow in its lee, and wandering
// there, an eddy across the wind: airAtWhen as it was at second tm with the wind blowing along dir, airAt now.
fn airAt(p: vec3f) -> vec2f { return airAtWhen(p, g.sunDir.w, g.wind.xy, false); }
fn airAtWhen(p: vec3f, tm: f32, dir: vec2f, held: bool) -> vec2f {
  let a = textureSampleLevel(airFlow, airSamp, airUv(p.xz), 0.0) * ${w(2 * AIR_RANGE.flow)} - ${w(AIR_RANGE.flow)};
  var v = a.xy * dir.x + a.zw * dir.y;
  let tall = riseAt(p.xz).y;
  v = mix(v, dir, max(smoothstep(tall - 0.3, tall + 0.8, p.y), overTall(p, p.y, dir, held).x));
  let s = shelterAt(p);
  return v * (1.0 - 0.6 * s) + vec2f(-dir.y, dir.x) * s * 0.45 * sin(tm * 1.3 + p.x * 1.7 + p.z * 1.1);
}
// Where the air takes what it carries from p0 over a run of dist metres of free wind: along the flow, round what
// stands in its way. Midpoint steps of a fixed 20 cm, so the run goes through the same points every frame, and its
// end slides along the last step on a curve that leaves and meets each point at the air's own speed (steps that
// followed dist, in count or in length, moved every point of the run each frame, and what was carried shook; a
// straight part-step turned it a little at each point). Past 48 steps (9.6 m) the steps lengthen.
// carrySince: for what set off at second tm (a seed when its front took it), through the air as it was then: what it
// has already flown through does not change under it. (Run through the eddy as it wanders now, a seed's whole run
// swung with it, and one whose run met a post square on swept round it, 2 m in a fifth of a second.) Its run is then
// one streamline, which it goes along: the caller keeps p0 fixed over the flight too (a start that slides each frame
// is a new streamline each frame, and one either side of where the air parts round a post ends on the other side).
// held: it flies at p0's height the whole flight (overTall).
fn carry(p0: vec3f, dist: f32) -> vec3f { return carrySince(p0, dist, g.sunDir.w, false); }
fn carrySince(p0: vec3f, dist: f32, tm: f32, held: bool) -> vec3f {
  let dir = windDirAt(tm);
  var p = p0;
  let h = max(0.2, dist / 48.0);
  let n = min(floor(dist / h), 47.0);
  var v1 = airAtWhen(p, tm, dir, held);
  for (var i = 0; i < 48; i++) {
    if (f32(i) >= n) { break; }
    let v2 = airAtWhen(p + vec3f(v1.x, 0.0, v1.y) * (0.5 * h), tm, dir, held);
    p += vec3f(v2.x, 0.0, v2.y) * h;
    v1 = airAtWhen(p, tm, dir, held);
  }
  let u = clamp(dist / h - n, 0.0, 1.0);
  let v2 = airAtWhen(p + vec3f(v1.x, 0.0, v1.y) * (0.5 * h), tm, dir, held);
  let q = p + vec3f(v2.x, 0.0, v2.y) * h;
  let v3 = airAtWhen(q, tm, dir, held);
  let u2 = u * u;
  let u3 = u2 * u;
  return p * (2.0 * u3 - 3.0 * u2 + 1.0) + q * (3.0 * u2 - 2.0 * u3) + vec3f(v1.x, 0.0, v1.y) * (h * (u3 - 2.0 * u2 + u)) + vec3f(v3.x, 0.0, v3.y) * (h * (u3 - u2));
}
// The ground under p: x how high it is (on the pad, a slab's top), y how much grass grows there (0..1). The pad is
// exact (SLAB_MASK); a leaf bridges the few centimetres between two slabs, so only an edge with no slab beyond it is
// one. The meadow is C's, to within its texel (a centimetre or two).
fn slabIs(ij: vec2f) -> f32 {
  if (ij.x < 0.0 || ij.y < 0.0 || ij.x >= ${w(PAD.nx)} || ij.y >= ${w(PAD.nz)}) { return 0.0; }
  return f32((${SLAB_MASK}u >> u32(ij.y * ${w(PAD.nx)} + ij.x)) & 1u);
}
fn onSlab(p: vec2f) -> f32 {
  let u = (p - vec2f(${w(PAD.x0)}, ${w(PAD.z0)})) / ${w(SLAB)};
  let ij = floor(u);
  if (slabIs(ij) < 0.5) { return 0.0; }
  let f = (u - ij) * ${w(SLAB)};
  let open = vec4f(1.0) - vec4f(slabIs(ij - vec2f(1.0, 0.0)), slabIs(ij + vec2f(1.0, 0.0)), slabIs(ij - vec2f(0.0, 1.0)), slabIs(ij + vec2f(0.0, 1.0)));
  let far = 9.0 * (vec4f(1.0) - open);
  let e = min(min(f.x + far.x, ${w(SLAB)} - f.x + far.y), min(f.y + far.z, ${w(SLAB)} - f.y + far.w));
  return smoothstep(0.02, 0.04, e);
}
fn groundAt(p: vec2f) -> vec2f {
  let c = textureSampleLevel(airLee, airSamp, airUv(p), 0.0);
  let slab = onSlab(p);
  return vec2f(mix(c.z * ${w(GROUND_RANGE.hi - GROUND_RANGE.lo)} + ${w(GROUND_RANGE.lo)}, ${w(FLOOR)}, slab), c.w * (1.0 - slab));
}
// A leaf (on its way down or lying) at p, kept out of what stands: below a solid's top it is put out of the
// footprint by LAY the nearest way, along the distance's slope, so it moves smoothly as p moves (keepOut's escapes,
// a ring of tries and a jump to the top, made it hop); within a quarter metre of the top it is put out only
// partly, so one coming down onto a crate slides off its edge as it settles. w: how much of it shows: deep in a
// footprint, and where the nearest way out is not one way (its middle), it is hidden, as it would hop from side to
// side there (one carried into a tree's trunk goes out of sight in it, as it would behind it).
fn leafOut(p: vec3f) -> vec4f {
  let d = footDist(p.xz);
  if (d >= ${w(LAY)}) { return vec4f(p, 1.0); }
  let r = riseAt(p.xz);
  let top = max(r.x, r.y);
  // (From 15 cm over: the top read here is blurred outward and rounded to 4 cm, and reads up to a tenth low at an edge.)
  let k = 1.0 - smoothstep(top + 0.15, top + 0.4, p.y);
  if (k <= 0.0) { return vec4f(p, 1.0); }
  // (Up to three steps down the slope: where solids overlap (the machine on its plinth) the distance is the deepest
  // one's, and one step out of it can end inside the next.)
  let e = 0.05;
  var q = p.xz;
  var dq = d;
  var gl0 = -1.0;
  for (var i = 0; i < 3; i++) {
    if (dq >= ${w(LAY)}) { break; }
    let gr = vec2f(footDist(q + vec2f(e, 0.0)) - footDist(q - vec2f(e, 0.0)), footDist(q + vec2f(0.0, e)) - footDist(q - vec2f(0.0, e)));
    let gl = length(gr);
    if (gl0 < 0.0) { gl0 = gl; }
    q += gr / max(gl, 1e-5) * (${w(LAY)} - dq);
    dq = footDist(q);
  }
  // (Not clear of it after them, by the 6 cm the filtered distance can be off at a small thing's corner, it is
  // hidden, fading as it moves: one on a narrow thing's middle line (a log), where the slope points nowhere, is out
  // of sight in it anyway.)
  let o = mix(p.xz, q, k);
  return vec4f(o.x, p.y, o.y, mix(1.0, smoothstep(0.35, 0.75, gl0 / (2.0 * e)) * (1.0 - smoothstep(0.2, 0.4, -d)) * smoothstep(0.0, 0.06, dq), k));
}
// Nothing the wind carries is inside a solid. What is low it rides over: a smooth max with the rise, whole over a low
// thing's footprint. Out of a tall thing it is put as a leaf is (leafOut): below its top, out of its footprint the
// nearest way along D's distance's slope, so it moves smoothly as p moves, sliding round it. (It was put out the
// shorter way, up onto the top read from B's texel or to the first open place of a ring of tries: as p went on the
// place jumped, from try to try round a post and down off a pipe's texel edge, and butterflies and seeds hopped up to
// 30 art pixels a frame.) w: how much of it shows: deep in a footprint, and where the way out is not one way (a
// post's middle, between two things), it is hidden, as it would jump from side to side there. What goes through a
// tall thing's middle cannot slide round it without a jump somewhere (no smooth map puts a disc's middle on its
// rim), so what flies a set loop keeps its loop clear of the tall things (plants.ts, the butterflies).
const AIR_GAP = ${w(AIR_GAP)};
fn insideAir(p: vec3f, gap: f32) -> bool {
  return p.y < standsAt(p.xz) + gap;
}
// keepOutAt: and over the tall things it can clear, flying at height hy (overTall); keepOut, what has no set height
// (the embers, motes, dust, butterflies), round every tall thing.
fn keepOut(p0: vec3f) -> vec4f { return keepOutAt(p0, -100.0); }
fn keepOutAt(p0: vec3f, hy: f32) -> vec4f {
  var p = p0;
  // (Up by the clearance it wants under the top times the ramp's shape (the rise over the held top): whatever its
  // height it climbs the whole ramp. A smooth max with the rise met the ramp where the rise reached it, high on its
  // steepest part: a wind line at 0.62 m climbed 30 cm over 20 cm before a 0.85 m stove. Under AIR_GAP, where that
  // is short of the rise by a little where low things overlap, the rise itself.)
  let held = textureSampleLevel(airTall, airSamp, airUv(p.xz), 0.0).z * ${w(AIR_RANGE.height)};
  let rise = riseAt(p.xz).x;
  let low = max(p0.y + wanted(held + AIR_GAP - p0.y) * clamp(rise / max(held, 0.01), 0.0, 1.0), rise + AIR_GAP);
  // (And over a tall thing it can clear: overTall.)
  p.y = max(low, p0.y + overTall(p0, hy, vec2f(0.0), true).y);
  let tf = tallFoot(p.xz);
  if (tf.x >= AIR_GAP) { return vec4f(p, 1.0); }
  // (Over the top, by the gap and 10 cm more, it is free; between, put out partly: over the top it is out anyway.)
  let over = 1.0 - smoothstep(tf.y + AIR_GAP, tf.y + AIR_GAP + 0.1, p.y);
  if (over <= 0.0) { return vec4f(p, 1.0); }
  // (Up to three steps down the slope: where tall things overlap one step out of one can end inside the next.)
  let e = 0.05;
  var q = p.xz;
  var dq = tf.x;
  var gl0 = -1.0;
  for (var i = 0; i < 3; i++) {
    if (dq >= AIR_GAP) { break; }
    let gr = vec2f(tallFoot(q + vec2f(e, 0.0)).x - tallFoot(q - vec2f(e, 0.0)).x, tallFoot(q + vec2f(0.0, e)).x - tallFoot(q - vec2f(0.0, e)).x);
    let gl = length(gr);
    if (gl0 < 0.0) { gl0 = gl; }
    q += gr / max(gl, 1e-5) * (AIR_GAP - dq);
    dq = tallFoot(q).x;
  }
  // (Not out by half the gap after them, the filtered distance off at a corner, it is hidden.)
  let o = mix(p.xz, q, over);
  // (And what still ends in one below its top is hidden: just over the cabinets' top, put partly out towards their
  // edge, a mote ended 2.7 cm inside the boiler 4.5 cm beyond it, drawn at a fifth of its size.)
  let fin = tallFoot(o);
  let clear = max(smoothstep(0.0, 0.5 * AIR_GAP, fin.x), smoothstep(fin.y, fin.y + AIR_GAP, p.y));
  return vec4f(o.x, p.y, o.y, clear * mix(1.0, smoothstep(0.35, 0.75, gl0 / (2.0 * e)) * (1.0 - smoothstep(0.2, 0.4, -tf.x)) * smoothstep(0.5 * AIR_GAP, 0.8 * AIR_GAP, dq), over));
}
`;

/**
 * The earthworms of the clearing. After rain they come up out of the soil in the gaps between the flagstones and on
 * the trodden path, and lie half out on the wet stone and earth: more of them the wetter it is, and back down, slowly,
 * as it dries. The robin comes down for them (birds.ts). All in closed form, a function of the second and of how wet it
 * was then (sky.ts `Weather.wetAt`), so a still, the page and the checks see the same worms.
 *
 * There are `WORMS` places a worm can be at once (slots). Each slot lives in cycles of its own length, a few minutes:
 * in each cycle its worm has its own burrow (`siteOf`, hashed with the cycle), its own length and lie, and its own
 * wetness at which it comes up (`thr`). Through the cycle it comes up when the ground is wet past `thr` and goes back
 * down when it dries below it, at the pace the wetness changes; near the cycle's end it goes down for good, and the
 * next cycle's worm comes up somewhere else. So the number up rises with wetness, and a place a worm left stays empty.
 *
 * About two worms in five are marked for the robin (`fate`): the robin's round in which it comes down for that worm.
 * Whether it catches it is birds.ts's to say (a fox may flush it first); either way the worm is gone after that round,
 * eaten or gone back down, and its slot stays empty for the rest of the cycle. An eaten worm never comes back.
 */
import { type V3, clamp, smooth } from './math';
import { poolAt } from './water';
import { PAD, PLACES, SLAB, WALK, groundAt, pathMid, slabAt, solidAt } from './world';

/** How wet the ground is at second `t` (sky.ts `Weather.wetAt`). */
export type WetAt = (t: number) => number;
/** How many worms can be up at once. */
export const WORMS = 12;
/** The birds' round (birds.ts: each bird's daily trip and its bouts of foraging come once a round), s. */
export const ROUND = 36;
/** When in its round the robin sets off for a worm, and about when its beak reaches it (for the fate's window). */
export const BOUT_AT = 1.5;
/** About when, from its round's start, the robin has its worm (a worm marked for a round goes down soon after if it did not). */
export const CATCH_AT = 9;

const hash = (a: number, b: number, c = 0) => {
	const x = Math.sin(a * 127.1 + b * 311.7 + c * 74.7 + 19.19) * 43758.5453;
	return x - Math.floor(x);
};

/** A worm: which slot, which of its cycles, where its burrow is, which way it lies, its length when all out (m). */
export type Worm = {
	k: number;
	j: number;
	/** Its burrow's mouth, on the ground; its tail stays in it. */
	at: V3;
	yaw: number;
	len: number;
	/** The wetness it comes up at. */
	thr: number;
	/** Its cycle, seconds of the clock. */
	born: number;
	dies: number;
	/** The robin's round it is marked for, or null. */
	fate: number | null;
};

/** Slot `k`'s cycle: its length and how far through the clock's first it starts. */
const cycleLen = (k: number) => 170 + 140 * hash(k, 1);
const cycleOff = (k: number) => cycleLen(k) * hash(k, 2);
/** Which cycle of slot `k` second `t` is in. */
export const cycleAt = (k: number, t: number) => Math.floor((t + cycleOff(k)) / cycleLen(k));

/**
 * Where slot `k`'s worm of cycle `j` has its burrow, or null when none of the tries is a place for one: in a gap
 * between two flagstones or at the pad's worn edge (most), or on the trodden path; clear of anything that
 * stands by 0.32 m (room for the robin to come at it), out of every hollow that holds water, on the open ground the
 * walkers have (world.ts `WALK`), and within reach of the robin's wire.
 */
export function siteOf(k: number, j: number): { at: V3; yaw: number } | null {
	for (let n = 0; n < 12; n++) {
		const h = (c: number) => hash(k * 31 + n, j, c);
		let x: number;
		let z: number;
		if (h(1) < 0.85) {
			// A flagstone's edge, pushed out into the gap beside it.
			const i = Math.floor(h(2) * PAD.nx);
			const jj = Math.floor(h(3) * PAD.nz);
			const side = Math.floor(h(4) * 4);
			const along = 0.15 + 0.7 * h(5);
			const x0 = PAD.x0 + i * SLAB;
			const z0 = PAD.z0 + jj * SLAB;
			[x, z] = side === 0 ? [x0, z0 + along * SLAB] : side === 1 ? [x0 + SLAB, z0 + along * SLAB] : side === 2 ? [x0 + along * SLAB, z0] : [x0 + along * SLAB, z0 + SLAB];
			const inward: [number, number] = side === 0 ? [1, 0] : side === 1 ? [-1, 0] : side === 2 ? [0, 1] : [0, -1];
			// (A slab on one side of the gap at least: this one.)
			if (!slabAt(x + inward[0] * 0.2, z + inward[1] * 0.2)) continue;
		} else {
			z = 3.5 + 1.2 * h(2);
			x = pathMid(z) + 0.5 * (h(3) - 0.5);
		}
		if (!okForWorm(x, z)) continue;
		return { at: [x, groundAt(x, z), z], yaw: h(6) * 2 * Math.PI };
	}
	return null;
}
/** Whether (x, z) is open ground a worm may lie on and the robin come at. */
export function okForWorm(x: number, z: number): boolean {
	if (x < WALK.x0 || x > WALK.x1 || z < WALK.z0 || z > WALK.z1) return false;
	if (WALK.out.some((o) => x > o.x0 && x < o.x1 && z > o.z0 && z < o.z1)) return false;
	if (solidAt(x, z, 0.32)) return false;
	for (const [dx, dz] of [[0, 0], [0.12, 0], [-0.12, 0], [0, 0.12], [0, -0.12]]) if (poolAt(x + dx, z + dz, 1) > -0.02) return false;
	const home = PLACES.perches[0].at;
	return Math.hypot(x - home[0], z - home[2]) < 4.6;
}

const worms = new Map<string, Worm | null>();
/** Slot `k`'s worm of cycle `j`, or null when that cycle has none (no place for it). */
export function wormOf(k: number, j: number): Worm | null {
	const key = `${k}:${j}`;
	const had = worms.get(key);
	if (had !== undefined) return had;
	const site = siteOf(k, j);
	let w: Worm | null = null;
	if (site) {
		const born = j * cycleLen(k) - cycleOff(k);
		const dies = born + cycleLen(k);
		// The robin's rounds whose catch falls well inside the worm's cycle; about two worms in five get one.
		const c0 = Math.ceil((born + 30 - CATCH_AT) / ROUND);
		const c1 = Math.floor((dies - 40 - CATCH_AT) / ROUND);
		const fate = hash(k, j, 7) < 0.4 && c1 >= c0 ? c0 + Math.floor(hash(k, j, 8) * (c1 - c0 + 1)) : null;
		w = { k, j, at: site.at, yaw: site.yaw, len: 0.17 + 0.07 * hash(k, j, 9), thr: 0.22 + 0.68 * hash(k, j, 10), born, dies, fate };
	}
	if (worms.size > 4000) worms.clear();
	worms.set(key, w);
	return w;
}

/**
 * How far out of its burrow worm `w` would be at `t` if nothing came for it, 0..1: up as the ground is wet past its
 * `thr` (over a fifth more of wetness), and only within its cycle (up over its first 16 s, down over its last 20).
 */
export function wormOut(w: Worm, t: number, wetAt: WetAt): number {
	if (t <= w.born + 4 || t >= w.dies - 4) return 0;
	const will = smooth(w.born + 4, w.born + 16, t) * (1 - smooth(w.dies - 24, w.dies - 4, t));
	return will * smooth(w.thr, w.thr + 0.2, clamp(wetAt(t)));
}

/** The worms whose cycle covers second `t`, one a slot (those that have one). */
export function wormsNear(t: number): Worm[] {
	const out: Worm[] = [];
	for (let k = 0; k < WORMS; k++) {
		const w = wormOf(k, cycleAt(k, t));
		if (w) out.push(w);
	}
	return out;
}

const bouts = new WeakMap<WetAt, Map<number, Worm | null>>();
/**
 * The worm the robin comes down for in its round `c`, or null: of those marked for that round, the first that is all
 * but out when it sets off. A function of the weather alone (what the Sim does to the robin does not change it).
 */
export function boutWorm(c: number, wetAt: WetAt): Worm | null {
	let m = bouts.get(wetAt);
	if (!m) {
		m = new Map();
		bouts.set(wetAt, m);
	}
	const had = m.get(c);
	if (had !== undefined) return had;
	const t = c * ROUND + BOUT_AT;
	let got: Worm | null = null;
	for (const w of wormsNear(t)) if (w.fate === c && wormOut(w, t, wetAt) > 0.85 && wormOut(w, t + CATCH_AT, wetAt) > 0.85) {
		got = w;
		break;
	}
	if (m.size > 400) m.clear();
	m.set(c, got);
	return got;
}

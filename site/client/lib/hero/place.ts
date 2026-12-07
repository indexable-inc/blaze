/**
 * Shared geometric placement constraints and stand/lay-slot derivation for the robot's works (`projects.ts` and
 * `scripts/hero-place-check.ts`). One canonical source for the fire-mirror exclusion (`hidesFire`), solid clearance
 * (`sideDist`, `nearestSolid`), head-bow clearance (`BOW_SPEC`, `bowRoom`), wind-up key clearance (`BACK_SPEC`,
 * `backRoom`), facing window (`TURNED`), arm-reach envelope (`ARM_REACH`), and constraint-derived stand/lay placement
 * (`deriveStand`, `deriveLaySlots`). Pure math over world solids; zero DOM or WebGPU.
 */
import { Math } from './dmath';
import type { V3 } from './math';
import { RB } from './rig';
import { PLACES, type Solid, WORKS } from './world';

/** Where a walker stands for something: (x, z), facing `face` (radians, `Mover.h` convention). */
export type Stand = { x: number; z: number; face: number };

/**
 * The turns from facing the eye at which the robot stands at the works (behave.ts `ROBOT_ACTS` `turned`, in degrees):
 * about 20 to its right at a post, 25 to its left laying parts down, square to it at the heap.
 */
export const TURNED = [-40, 25] as const;
/** The head when it bows to the ground: this far ahead of its middle, as low as this, and this far from a solid's side. */
export const BOW_SPEC = { fwd: 0.37, y: 0.6, clear: 0.42 } as const;
/** The key on its back: this far behind its middle, at this height, this far from a solid's side. */
export const BACK_SPEC = { fwd: 0.6, y: 0.55, clear: 0.06 } as const;
/** The fire's margin: `Walker.clearMirror` keeps this far out of the image beyond the robot's radius. */
export const FIRE_MARGIN = 0.05;
/** The robot's height for what it hides behind it (behave.ts `Robot.tall`). */
export const ROBOT_TALL = 1.05;
/** Robot build-stand arm reach envelope from stand centre to work site: radial distance and right-hand lateral offset. */
export const ARM_REACH = { min: 0.52, max: 0.76, ideal: 0.68, right: 0.3 } as const;
/** How far before the robot's middle a laid part must lie to clear its barrel and toes. */
export const TOES = 0.44;

const TILT = Math.PI / 6;

/** Turned `deg` degrees to its left from facing the eye: the facing (behave.ts `Mover.h`). */
export const turned = (deg: number): number => -Math.PI / 4 + (deg * Math.PI) / 180;
/** Turn in degrees to the left of facing the eye, wrapped to [-180, 180). */
export const turnDeg = (face: number): number => ((((face + Math.PI / 4) * 180) / Math.PI + 540) % 360) - 180;
/** The stand from which a thing at (x, z) is `fwd` ahead and `right` to the right, facing `h`. */
export const standFor = (x: number, z: number, h: number, fwd: number, right: number): Stand => ({
	x: x - fwd * Math.cos(h) - right * Math.sin(h),
	z: z + fwd * Math.sin(h) - right * Math.cos(h),
	face: h,
});
/** World point `fwd` ahead of stand `s`, `right` to its right, at height `y`. */
export const ahead = (s: Stand, fwd: number, right: number, y = 0): V3 => [
	s.x + fwd * Math.cos(s.face) + right * Math.sin(s.face),
	y,
	s.z - fwd * Math.sin(s.face) + right * Math.cos(s.face),
];

/**
 * Whether a body standing at (x, z), `r` wide and `h` tall, is in the way of the fire's mirror image. From this
 * camera (looking down at `TILT` along -x -z) a thing's reflection in standing water lies straight below it on the
 * picture: the firebox door's lies on the stone `rise / tan(TILT)` toward the eye from the door's foot, and a body
 * hides the ground behind it for `h / tan(TILT)`. So: in the door's column, from just behind the image to as far
 * before it as the body is tall.
 */
export function hidesFire(x: number, z: number, r: number, h: number): boolean {
	const door = PLACES.door;
	const across = (x - door[0] - (z - door[2])) / Math.SQRT2;
	const toward = (x - door[0] + (z - door[2])) / Math.SQRT2;
	const image = door[1] / Math.tan(TILT);
	return Math.abs(across) < 0.4 + r && toward > image - 0.9 - r && toward < image + 0.5 + h / Math.tan(TILT);
}

/** Flat distance from (x, z) to the side of solid `s` (0 inside a box, negative inside a round solid). */
export function sideDist(s: Solid, x: number, z: number): number {
	if (s.r !== undefined) return Math.hypot(x - s.x, z - s.z) - s.r;
	const c = Math.cos(s.yaw);
	const sn = Math.sin(s.yaw);
	const dx = x - s.x;
	const dz = z - s.z;
	const lx = dx * c - dz * sn;
	const lz = dx * sn + dz * c;
	return Math.hypot(Math.max(0, Math.abs(lx) - s.hx), Math.max(0, Math.abs(lz) - s.hz));
}

/** The nearest solid in `solids` to (x, z) standing up to height `y` (the feeder counted with its tray on above half-height). */
export function nearestSolid(solids: readonly Solid[], x: number, z: number, y = 0): { d: number; name: string } {
	const feeder = WORKS.feeder;
	const trayR = Math.hypot(feeder.tray.hx, feeder.tray.hz);
	let best = { d: Infinity, name: '' };
	for (const s of solids) {
		if (s.h < y) continue;
		const d = s.name === 'works-feeder' && y > feeder.len / 2 ? Math.hypot(x - s.x, z - s.z) - trayR : sideDist(s, x, z);
		if (d < best.d) best = { d, name: s.name };
	}
	return best;
}

/** Head clearance when the robot bows straight ahead at stand `s`. */
export function bowRoom(solids: readonly Solid[], s: Stand): { d: number; name: string } {
	return nearestSolid(solids, s.x + BOW_SPEC.fwd * Math.cos(s.face), s.z - BOW_SPEC.fwd * Math.sin(s.face), BOW_SPEC.y);
}

/**
 * Wind-up key clearance behind the robot at stand `s` at `s.face`, and (when `legs` are given) along the clearer turn
 * arc between `s.face` and each arrival/departure heading (exact match to `Robot.turnTo`).
 */
export function backRoom(solids: readonly Solid[], s: Stand, legs: readonly number[] = []): { d: number; name: string } {
	const keyAt = (h: number) => nearestSolid(solids, s.x - BACK_SPEC.fwd * Math.cos(h), s.z + BACK_SPEC.fwd * Math.sin(h), BACK_SPEC.y);
	let worst = keyAt(s.face);
	for (const leg of legs) {
		const turn = ((((s.face - leg) % (2 * Math.PI)) + 3 * Math.PI) % (2 * Math.PI)) - Math.PI;
		const arcs = [turn, turn - Math.sign(turn) * 2 * Math.PI].map((t) => {
			let w = keyAt(leg);
			for (let k = 1; k <= 24; k++) {
				const r = keyAt(leg + (t * k) / 24);
				if (r.d < w.d) w = r;
			}
			return w;
		});
		const best = arcs[0].d >= arcs[1].d ? arcs[0] : arcs[1];
		if (best.d < worst.d) worst = best;
	}
	return worst;
}

/** Assert that a stand's facing stays within `TURNED`; throws loudly if outside. */
export function assertTurned(name: string, s: Stand, where = 'place.ts') {
	const deg = turnDeg(s.face);
	if (deg < TURNED[0] || deg > TURNED[1]) throw new Error(`${where}: the ${name} stand faces ${deg.toFixed(1)} degrees from the eye, outside TURNED [${TURNED.join(', ')}]`);
}

export type WorkSiteSpec = {
	name: string;
	/** World (x, z) of the work site or grip target. */
	site: readonly [number, number];
	/** Radial distance from stand centre to site (fixed or [min, max]). */
	dist: number | readonly [number, number];
	/** Lateral offset of site to the robot's right (fixed or [min, max]). */
	right: number | readonly [number, number];
	/** Allowed facing turn in degrees from facing the eye (fixed or [lo, hi], clamped to TURNED). */
	turn: number | readonly [number, number];
	/** Preferred turn (degrees) when `turn` is a range. */
	preferTurn?: number;
	/** Preferred radial distance when `dist` is a range. */
	preferDist?: number;
	/** Preferred lateral offset when `right` is a range. */
	preferRight?: number;
	/** Optional lay-stand facing (degrees) at the same (x, z) that must pass `bowRoom` and `backRoom`. */
	layTurn?: number;
	/** Minimum clearance beyond `RB.radius` (default 0.04 m). */
	roomMargin?: number;
	/** Whether the stand must also stay clear of the fire's mirror image (default true). */
	avoidFire?: boolean;
};

const rangeOf = (v: number | readonly [number, number]): readonly [number, number] => (typeof v === 'number' ? [v, v] : v);
const sampleRange = (lo: number, hi: number, step: number): number[] => {
	if (hi <= lo + 1e-9) return [lo];
	const out: number[] = [];
	const n = Math.max(1, Math.round((hi - lo) / step));
	for (let i = 0; i <= n; i++) out.push(lo + ((hi - lo) * i) / n);
	return out;
};

/**
 * Derive a feasible robot stand for `spec` against `solids` once at module load (< 1 ms): tries the preferred
 * `(turn, dist, right)` first and, if blocked by fire-mirror, solid room, back-key, or lay-stand bow constraints,
 * searches the allowed spec envelope for the highest-scoring feasible stand. Throws loudly if no stand satisfies all
 * constraints.
 */
export function deriveStand(spec: WorkSiteSpec, solids: readonly Solid[]): Stand {
	const [tLo0, tHi0] = rangeOf(spec.turn);
	const tLo = Math.max(TURNED[0], tLo0);
	const tHi = Math.min(TURNED[1], tHi0);
	const [dLo, dHi] = rangeOf(spec.dist);
	const [rLo, rHi] = rangeOf(spec.right);
	const prefT = spec.preferTurn ?? (tLo + tHi) / 2;
	const prefD = spec.preferDist ?? (dLo + dHi) / 2;
	const prefR = spec.preferRight ?? (rLo + rHi) / 2;
	const roomNeed = RB.radius + (spec.roomMargin ?? 0.04);
	const avoidFire = spec.avoidFire ?? true;

	const evalCand = (deg: number, dist: number, right: number): { stand: Stand; score: number; fail: string | null } => {
		const fwd2 = dist * dist - right * right;
		if (fwd2 <= 0) return { stand: { x: spec.site[0], z: spec.site[1], face: turned(deg) }, score: -Infinity, fail: 'geometry' };
		const s = standFor(spec.site[0], spec.site[1], turned(deg), Math.sqrt(fwd2), right);
		if (avoidFire && hidesFire(s.x, s.z, RB.radius + FIRE_MARGIN, ROBOT_TALL)) return { stand: s, score: -Infinity, fail: 'fire' };
		const room = nearestSolid(solids, s.x, s.z);
		if (room.d < roomNeed) return { stand: s, score: -Infinity, fail: `room(${room.name} ${room.d.toFixed(2)})` };
		const back = backRoom(solids, s);
		if (back.d < BACK_SPEC.clear) return { stand: s, score: -Infinity, fail: `back(${back.name} ${back.d.toFixed(2)})` };
		let bowMargin = 0.2;
		if (spec.layTurn !== undefined) {
			const lay: Stand = { x: s.x, z: s.z, face: turned(spec.layTurn) };
			const bow = bowRoom(solids, lay);
			if (bow.d < BOW_SPEC.clear) return { stand: s, score: -Infinity, fail: `bow(${bow.name} ${bow.d.toFixed(2)})` };
			const layBack = backRoom(solids, lay);
			if (layBack.d < BACK_SPEC.clear) return { stand: s, score: -Infinity, fail: `layBack(${layBack.name} ${layBack.d.toFixed(2)})` };
			bowMargin = Math.min(0.4, bow.d - BOW_SPEC.clear);
		}
		const pen =
			Math.abs(deg - prefT) * 0.04 +
			Math.abs(dist - prefD) * 4 +
			Math.abs(right - prefR) * 3;
		const bonus = Math.min(0.3, room.d - roomNeed) * 0.5 + Math.min(0.25, back.d - BACK_SPEC.clear) * 0.6 + bowMargin * 0.4;
		return { stand: s, score: bonus - pen, fail: null };
	};

	// Fast path: exact preferred tuple.
	const pref = evalCand(prefT, prefD, prefR);
	if (!pref.fail) return pref.stand;

	const turns = sampleRange(tLo, tHi, 2.5);
	const dists = sampleRange(dLo, dHi, 0.02);
	const rights = sampleRange(rLo, rHi, 0.02);
	let best: { stand: Stand; score: number } | null = null;
	const reasons = new Set<string>();
	for (const deg of turns) {
		for (const dist of dists) {
			for (const right of rights) {
				const c = evalCand(deg, dist, right);
				if (c.fail) {
					reasons.add(c.fail.split('(')[0]);
					continue;
				}
				if (!best || c.score > best.score) best = { stand: c.stand, score: c.score };
			}
		}
	}
	if (!best) {
		throw new Error(`place.ts: deriveStand("${spec.name}") found no feasible stand around (${spec.site[0].toFixed(2)}, ${spec.site[1].toFixed(2)}); blocked by [${[...reasons].join(', ')}]`);
	}
	return best.stand;
}

export type LaySlotSpec = {
	name: string;
	/** Preferred (fwd, right) in the lay stand's frame (for a rod with `len`, its centre's `right`). */
	fwd: number;
	right: number;
	/** Part footprint radius for solid clearance and inter-part spacing. */
	r: number;
	/** If > 0, a rod laid crosswise along the stand's right axis of length `len` centred at `right`. */
	len?: number;
	/** Minimum clearance from world solids (default 0.05 m). */
	solidMargin?: number;
	/** Minimum gap from other laid slots in the same call (default 0.02 m). */
	partMargin?: number;
	/** Minimum distance from the robot's middle (default `TOES + r`). */
	minFwd?: number;
};

export type LaySlot = { fwd: number; right: number; pos: V3 };

/**
 * Derive non-overlapping, solid-clear lay slots before `stand` for a project's parts (< 1 ms at load).
 * Each slot keeps its preferred `(fwd, right)` when clear of solids and earlier slots, or shifts minimally within
 * arm reach; throws loudly if a part cannot be placed.
 */
export function deriveLaySlots<T extends readonly LaySlotSpec[]>(
	stand: Stand,
	specs: T,
	solids: readonly Solid[],
	y = 0,
): Record<T[number]['name'], LaySlot> {
	const placed: { pts: readonly [number, number][]; r: number; name: string }[] = [];
	const out = {} as Record<string, LaySlot>;

	const samplePts = (fwd: number, right: number, len: number): [number, number][] => {
		if (len <= 0) {
			const p = ahead(stand, fwd, right, y);
			return [[p[0], p[2]]];
		}
		const pts: [number, number][] = [];
		for (const f of [-0.5, 0, 0.5]) {
			const p = ahead(stand, fwd, right + f * len, y);
			pts.push([p[0], p[2]]);
		}
		return pts;
	};

	const fits = (spec: LaySlotSpec, fwd: number, right: number): { ok: boolean; pts: [number, number][]; reason: string } => {
		const minFwd = spec.minFwd ?? TOES + spec.r;
		if (fwd < minFwd - 1e-6) return { ok: false, pts: [], reason: 'toes' };
		const pts = samplePts(fwd, right, spec.len ?? 0);
		const margin = spec.solidMargin ?? 0.05;
		for (const [x, z] of pts) {
			const s = nearestSolid(solids, x, z);
			if (s.d < spec.r + margin) return { ok: false, pts, reason: `solid(${s.name})` };
		}
		const pMargin = spec.partMargin ?? 0.02;
		for (const other of placed) {
			for (const [ax, az] of pts) {
				for (const [bx, bz] of other.pts) {
					if (Math.hypot(ax - bx, az - bz) < spec.r + other.r + pMargin) return { ok: false, pts, reason: `overlap(${other.name})` };
				}
			}
		}
		return { ok: true, pts, reason: '' };
	};

	for (const spec of specs) {
		const exact = fits(spec, spec.fwd, spec.right);
		if (exact.ok) {
			placed.push({ pts: exact.pts, r: spec.r, name: spec.name });
			out[spec.name] = { fwd: spec.fwd, right: spec.right, pos: ahead(stand, spec.fwd, spec.right, y) };
			continue;
		}
		let best: { fwd: number; right: number; pts: [number, number][]; cost: number } | null = null;
		const minFwd = spec.minFwd ?? TOES + spec.r;
		for (let df = -0.16; df <= 0.24 + 1e-6; df += 0.04) {
			const fwd = spec.fwd + df;
			if (fwd < minFwd - 1e-6 || fwd > 0.9) continue;
			for (let dr = -0.24; dr <= 0.24 + 1e-6; dr += 0.04) {
				const right = spec.right + dr;
				const f = fits(spec, fwd, right);
				if (!f.ok) continue;
				const cost = Math.hypot(df, dr);
				if (!best || cost < best.cost) best = { fwd, right, pts: f.pts, cost };
			}
		}
		if (!best) {
			throw new Error(`place.ts: deriveLaySlots("${spec.name}") found no clear lay slot before (${stand.x.toFixed(2)}, ${stand.z.toFixed(2)}); preferred failed on ${exact.reason}`);
		}
		placed.push({ pts: best.pts, r: spec.r, name: spec.name });
		out[spec.name] = { fwd: best.fwd, right: best.right, pos: ahead(stand, best.fwd, best.right, y) };
	}
	return out as Record<T[number]['name'], LaySlot>;
}

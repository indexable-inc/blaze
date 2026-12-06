/**
 * The ivy's hanging strands, as ropes: a stem tied at its top to an edge (world.ts `ivy`), hanging under its own
 * weight, pushed by the wind (its gusts and the lee of what stands upwind, the same field the shaders read), kept
 * its length and kept out of what it hangs over. Its leaves ride on it (shaders.wgsl.ts `plant`, kinds 3 and 4: a
 * leaf turns with the stretch of stem it is on, a stalk is drawn between two of its points), so a leaf can never be
 * anywhere but on its stem.
 *
 * A position-based rope: Verlet steps of a fixed length (`ROPE.hz` a second, wherever the frames fall), each a few
 * rounds of keeping every stretch its length and every point out of the solids, then one pass from the top down that
 * gives each stretch its length exactly. What is drawn is between the last two steps, as far as the frame's second
 * is past the first: the same motion at 30, 60 or 120 frames a second. The clock jumping (a still at another hour,
 * the page coming back) starts it again hanging still, `ROPE.warm` seconds early, so it has settled by then.
 *
 * Sans-IO: `Ropes.at` is told the second and the air and answers the points; engine.ts uploads them (group 0,
 * binding 5) and the checks (hero-wind-check) read the same object.
 */
import { Math } from './dmath';
import type { V3 } from './math';
import { ANSWER, gustWide } from './wind';

/** Something a strand may not go into, as a distance (negative inside). Boxes and cylinders are axis-aligned. */
export type Collider =
	| { k: 'box'; c: V3; h: V3 }
	| { k: 'cylX'; y: number; z: number; r: number; x0: number; x1: number }
	| { k: 'cylY'; x: number; z: number; r: number; y0: number; y1: number }
	| { k: 'capsule'; a: V3; b: V3; r: number }
	| { k: 'floor'; y: number };

/** A hanging strand: tied at `top`, `len` metres of stem in `segs` stretches, hanging off a face that looks along `out` (horizontal, unit). `hit`: the colliders (indices) it can reach. */
export type Strand = { top: V3; len: number; segs: number; out: V3; hit: number[] };

/**
 * hz: steps a second. iters: rounds of the stretches and the solids a step. warm: seconds it is run before a jump's
 * second. drag: how fast it takes the air's speed, per second (a leafy stem is light for what it catches). wind: the
 * air's speed in m/s at `g.wind.z` 1 and a full gust. room: how far its middle keeps from a solid (its leaves are
 * round it). jump: a clock step longer than this starts it again.
 */
export const ROPE = { hz: 120, iters: 4, warm: 0.5, drag: 2.2, wind: 2.3, room: 0.035, jump: 1 } as const;

/**
 * A planted bug, for the checks: `free` goes through solids, `drift` lets its stretches stretch, `jolt` takes the pass
 * that keeps the length for a speed (the bug that shook the strands: their leaves break the jitter limits).
 */
export type RopePlant = 'free' | 'drift' | 'jolt';
/**
 * The air the ropes are in at a frame: the way it blows, its strength (`g.wind.z`), and how sheltered a point is when
 * it blows a given way (flow.ts `leePoint`; none: open). The lee must be a function of the way alone:
 * the strands ask it of their own steps of direction (`LEE_STEP`), so what they do never depends on what came before.
 */
export type RopeAir = { dir: readonly [number, number]; wind: number; lee?: ((dir: readonly [number, number], x: number, y: number, z: number) => number) | null };
/** The step of wind direction (radians) at which the strands take the lee, between which they blend it. */
const LEE_STEP = 0.1;

/** A vector's length (Math.hypot is several times slower, and this runs some 10^4 times a frame). */
const len3 = (x: number, y: number, z: number) => Math.sqrt(x * x + y * y + z * z);

export function colliderDist(c: Collider, x: number, y: number, z: number): number {
	switch (c.k) {
		case 'box': {
			const qx = Math.abs(x - c.c[0]) - c.h[0];
			const qy = Math.abs(y - c.c[1]) - c.h[1];
			const qz = Math.abs(z - c.c[2]) - c.h[2];
			return len3(Math.max(qx, 0), Math.max(qy, 0), Math.max(qz, 0)) + Math.min(Math.max(qx, qy, qz), 0);
		}
		case 'cylX': {
			const d = len3(y - c.y, z - c.z, 0) - c.r;
			const a = Math.max(c.x0 - x, x - c.x1);
			return len3(Math.max(d, 0), Math.max(a, 0), 0) + Math.min(Math.max(d, a), 0);
		}
		case 'cylY': {
			const d = len3(x - c.x, z - c.z, 0) - c.r;
			const a = Math.max(c.y0 - y, y - c.y1);
			return len3(Math.max(d, 0), Math.max(a, 0), 0) + Math.min(Math.max(d, a), 0);
		}
		case 'capsule': {
			const bx = c.b[0] - c.a[0], by = c.b[1] - c.a[1], bz = c.b[2] - c.a[2];
			const px = x - c.a[0], py = y - c.a[1], pz = z - c.a[2];
			const h = Math.max(0, Math.min(1, (px * bx + py * by + pz * bz) / (bx * bx + by * by + bz * bz)));
			return len3(px - bx * h, py - by * h, pz - bz * h) - c.r;
		}
		case 'floor':
			return y - c.y;
	}
}

/** The nearest of `list` (indices into `all`) to a point: its distance. */
export function nearest(all: readonly Collider[], list: readonly number[], x: number, y: number, z: number): number {
	let d = Infinity;
	for (const i of list) d = Math.min(d, colliderDist(all[i], x, y, z));
	return d;
}

export class Ropes {
	/** Each strand's first point (all its points follow) and how many it has (segs + 1). */
	readonly first: Int32Array;
	readonly count: Int32Array;
	/** Each strand's stretch length. */
	readonly seg: Float32Array;
	readonly n: number;
	/** Every point now (at step `step`), where it was at the step before (`prev`, what is drawn from), and the step
	 * before as its speed has it (`old`: Verlet's, which touching a solid changes): xyz each. */
	readonly pos: Float32Array;
	readonly prev: Float32Array;
	readonly old: Float32Array;
	/** What is drawn: xyz and 0, a point a vec4, between `old` and `pos` as the frame's second falls. */
	readonly out: Float32Array;
	/** The step `pos` is at (its second is step / ROPE.hz); NaN before the first. */
	step = Number.NaN;
	/** How many times it has started again (a jump of the clock): the checks ask that a run has one start. */
	starts = 0;
	plant: RopePlant | null = null;
	/** The air at the last frame, and its second: a step between two frames takes the air between them. */
	private air0: { t: number; dir: [number, number]; wind: number } | null = null;
	/** Each strand's lee (at its middle) for the wind from each step of direction (`LEE_STEP`), as asked. */
	private lees = new Map<number, Float32Array>();

	constructor(
		readonly strands: readonly Strand[],
		readonly solids: readonly Collider[],
	) {
		this.first = new Int32Array(strands.length);
		this.count = new Int32Array(strands.length);
		this.seg = new Float32Array(strands.length);
		let n = 0;
		strands.forEach((s, i) => {
			this.first[i] = n;
			this.count[i] = s.segs + 1;
			this.seg[i] = s.len / s.segs;
			n += s.segs + 1;
		});
		this.n = n;
		this.pos = new Float32Array(n * 3);
		this.old = new Float32Array(n * 3);
		this.prev = new Float32Array(n * 3);
		this.out = new Float32Array(Math.max(4, n * 4));
	}

	/** The points at second `t` in `air` (into `out`, which is returned). */
	at(t: number, air: RopeAir): Float32Array {
		const H = 1 / ROPE.hz;
		const k = Math.floor(t * ROPE.hz + 1e-6);
		if (!(k >= this.step) || k - this.step > ROPE.jump * ROPE.hz) {
			this.rest(k - Math.round(ROPE.warm * ROPE.hz));
			this.starts++;
			this.air0 = null;
		}
		// (Each step takes the air as it was at its own second, between the last frame's and this one's: the same
		// steps whether the frames come 30 or 120 times a second.)
		const a0 = this.air0 ?? { t, dir: [air.dir[0], air.dir[1]] as [number, number], wind: air.wind };
		const ang0 = Math.atan2(a0.dir[1], a0.dir[0]);
		let dAng = Math.atan2(air.dir[1], air.dir[0]) - ang0;
		dAng -= Math.round(dAng / (2 * Math.PI)) * 2 * Math.PI;
		while (this.step < k) {
			this.step++;
			const ts = this.step * H;
			const u = t > a0.t ? Math.max(0, Math.min(1, (ts - a0.t) / (t - a0.t))) : 1;
			const ang = ang0 + dAng * u;
			this.sub(ts, { dir: [Math.cos(ang), Math.sin(ang)], wind: a0.wind + (air.wind - a0.wind) * u, lee: air.lee });
		}
		this.air0 = { t, dir: [air.dir[0], air.dir[1]], wind: air.wind };
		const a = Math.max(0, Math.min(1, t * ROPE.hz - k));
		const { pos, prev, out } = this;
		for (let i = 0; i < this.n; i++) {
			out[i * 4] = prev[i * 3] + (pos[i * 3] - prev[i * 3]) * a;
			out[i * 4 + 1] = prev[i * 3 + 1] + (pos[i * 3 + 1] - prev[i * 3 + 1]) * a;
			out[i * 4 + 2] = prev[i * 3 + 2] + (pos[i * 3 + 2] - prev[i * 3 + 2]) * a;
			out[i * 4 + 3] = 0;
		}
		return out;
	}

	/** Strand j's lee in `air`: blended between the two steps of direction either side of the way it blows. */
	private leeOf(j: number, air: RopeAir): number {
		const u = Math.atan2(air.dir[1], air.dir[0]) / LEE_STEP;
		const b = Math.floor(u);
		const w = u - b;
		return this.leeAt(b, air)[j] * (1 - w) + this.leeAt(b + 1, air)[j] * w;
	}
	private leeAt(b: number, air: RopeAir): Float32Array {
		let got = this.lees.get(b);
		if (!got) {
			const dir: [number, number] = [Math.cos(b * LEE_STEP), Math.sin(b * LEE_STEP)];
			got = new Float32Array(this.strands.length);
			for (let j = 0; j < this.strands.length; j++) {
				const s = this.strands[j];
				got[j] = air.lee?.(dir, s.top[0], s.top[1] - s.len * 0.5, s.top[2]) ?? 0;
			}
			this.lees.set(b, got);
		}
		return got;
	}

	/** Every strand hanging straight down from its top, a little off the face it hangs from, at rest, at step `k`. */
	private rest(k: number) {
		this.strands.forEach((s, j) => {
			const f = this.first[j];
			for (let i = 0; i < this.count[j]; i++) {
				const p = [s.top[0] + s.out[0] * ROPE.room * Math.min(i, 1), s.top[1] - this.seg[j] * i, s.top[2] + s.out[2] * ROPE.room * Math.min(i, 1)];
				for (let c = 0; c < 3; c++) this.pos[(f + i) * 3 + c] = this.old[(f + i) * 3 + c] = this.prev[(f + i) * 3 + c] = p[c];
			}
		});
		this.step = k;
	}

	/** Out of every solid it can reach, by `room`: along the solid's slope, measured on either side. */
	private keepOut(j: number, i: number) {
		if (this.plant === 'free') return;
		const s = this.strands[j];
		const p = this.pos;
		const b = i * 3;
		for (let pass = 0; pass < 2; pass++) {
			let moved = false;
			for (const ci of s.hit) {
				const c = this.solids[ci];
				const x = p[b], y = p[b + 1], z = p[b + 2];
				const d = colliderDist(c, x, y, z);
				if (d >= ROPE.room) continue;
				const e = 1e-3;
				let gx = colliderDist(c, x + e, y, z) - colliderDist(c, x - e, y, z);
				let gy = colliderDist(c, x, y + e, z) - colliderDist(c, x, y - e, z);
				let gz = colliderDist(c, x, y, z + e) - colliderDist(c, x, y, z - e);
				const gl = len3(gx, gy, gz);
				if (gl < 1e-9) {
					gx = s.out[0];
					gy = 0;
					gz = s.out[2];
				} else {
					gx /= gl;
					gy /= gl;
					gz /= gl;
				}
				const m = ROPE.room - d;
				p[b] += gx * m;
				p[b + 1] += gy * m;
				p[b + 2] += gz * m;
				// (It slides along what it touches, slowed: the step's motion across the face is gone, both ways, so the push
				// out is not kept as a speed that bounces it off, and a third of the motion along it.)
				const o = this.old;
				const vx = p[b] - o[b], vy = p[b + 1] - o[b + 1], vz = p[b + 2] - o[b + 2];
				const vn = vx * gx + vy * gy + vz * gz;
				o[b] = p[b] - (vx - gx * vn) * 0.67;
				o[b + 1] = p[b + 1] - (vy - gy * vn) * 0.67;
				o[b + 2] = p[b + 2] - (vz - gz * vn) * 0.67;
				moved = true;
			}
			if (!moved) break;
		}
	}

	/** One step, ending at second `t`. */
	private sub(t: number, air: RopeAir) {
		const H = 1 / ROPE.hz;
		const { pos, old, prev } = this;
		const jolt = this.plant === 'jolt';
		const iters = this.plant === 'drift' ? 1 : ROPE.iters;
		for (let j = 0; j < this.strands.length; j++) {
			const s = this.strands[j];
			const f = this.first[j];
			const nc = this.count[j];
			const L = this.seg[j];
			// The air at its middle: the gust as the crowns take it, less in the lee, and a slow wander across it of its own.
			const mx = s.top[0], my = s.top[1] - s.len * 0.5, mz = s.top[2];
			const gust = gustWide(mx, mz, t, ANSWER.crown[0], ANSWER.crown[1], air.dir);
			const lee = air.lee ? this.leeOf(j, air) : 0;
			let speed = ROPE.wind * air.wind * (0.25 + 0.75 * gust) * (1 - 0.8 * lee);
			const across = 0.18 * Math.sin(t * 0.9 + j * 2.4) + 0.1 * Math.sin(t * 0.37 + j * 0.7);
			const wx = (air.dir[0] - air.dir[1] * across) * speed;
			const wz = (air.dir[1] + air.dir[0] * across) * speed;
			// Verlet: what it was doing, less the drag of the air against it, plus its weight.
			const keep = Math.exp(-ROPE.drag * H);
			for (let i = 1; i < nc; i++) {
				const b = (f + i) * 3;
				const vx = (pos[b] - old[b]) / H, vy = (pos[b + 1] - old[b + 1]) / H, vz = (pos[b + 2] - old[b + 2]) / H;
				// (The air's pull, solved over the step: v goes toward the wind's speed as exp(-drag t), not past it.)
				const nx = wx + (vx - wx) * keep, ny = (vy + 9.8 / ROPE.drag) * keep - 9.8 / ROPE.drag, nz = wz + (vz - wz) * keep;
				old[b] = prev[b] = pos[b];
				old[b + 1] = prev[b + 1] = pos[b + 1];
				old[b + 2] = prev[b + 2] = pos[b + 2];
				pos[b] += nx * H;
				pos[b + 1] += ny * H;
				pos[b + 2] += nz * H;
			}
			// Its stretches kept their length, and out of the solids, a few rounds; the top is tied.
			for (let it = 0; it < iters; it++) {
				for (let i = 1; i < nc; i++) {
					const a = (f + i - 1) * 3, b = (f + i) * 3;
					const dx = pos[b] - pos[a], dy = pos[b + 1] - pos[a + 1], dz = pos[b + 2] - pos[a + 2];
					const d = len3(dx, dy, dz) || 1e-9;
					const e = (d - L) / d;
					const wa = i === 1 ? 0 : 0.5;
					const wb = 1 - wa;
					pos[a] += dx * e * wa;
					pos[a + 1] += dy * e * wa;
					pos[a + 2] += dz * e * wa;
					pos[b] -= dx * e * wb;
					pos[b + 1] -= dy * e * wb;
					pos[b + 2] -= dz * e * wb;
				}
				// (Out of the solids on the last round only: the pass from the top down asks again, and each ask is most of a step's time.)
				if (it === iters - 1) for (let i = 1; i < nc; i++) this.keepOut(j, f + i);
			}
			if (this.plant === 'drift') continue;
			// From the top down, each stretch exactly its length; then out of the solids once more (where it lies on one,
			// the length gives by a millimetre or two rather than the stem going in). This only puts each point where it
			// belongs: its step before moves with it, so the fix is not taken for a speed (that fed the swing and shook it).
			for (let i = 1; i < nc; i++) {
				const a = (f + i - 1) * 3, b = (f + i) * 3;
				const dx = pos[b] - pos[a], dy = pos[b + 1] - pos[a + 1], dz = pos[b + 2] - pos[a + 2];
				const d = len3(dx, dy, dz) || 1e-9;
				const ex = pos[a] + (dx / d) * L - pos[b], ey = pos[a + 1] + (dy / d) * L - pos[b + 1], ez = pos[a + 2] + (dz / d) * L - pos[b + 2];
				pos[b] += ex;
				pos[b + 1] += ey;
				pos[b + 2] += ez;
				if (!jolt) {
					old[b] += ex;
					old[b + 1] += ey;
					old[b + 2] += ez;
				}
				this.keepOut(j, f + i);
			}
		}
	}
}

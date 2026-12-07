/**
 * Where a walker of "First fire" may put its feet, and how it gets from one place to another: a grid over the
 * clearing made from the world's footprints (`SOLIDS`, world.ts) grown by the walker's radius, A* over it, and a
 * string-pulled path. Plan view only: a point is `[x, z]` in metres.
 *
 * Two tests, one coarse and one exact. The grid (`Grid.blocked`) is conservative: a cell is open only if a walker
 * anywhere in it, with `slack` to spare, touches nothing. `clear(x, z, r)` is the exact one (the true distance to
 * every footprint): the mover in behave.ts commits a step only when it holds, so the grid's coarseness can make a
 * path longer but never lets a body into a thing. scripts/hero-nav-check.ts asserts that with the exact test.
 *
 * No DOM and no GPU here: the check script runs this in bun.
 */
import { Math } from './dmath';
import { SOLIDS, WALK, type Solid } from './world';

export type P2 = [number, number];
const clampTo = (v: number, lo: number, hi: number) => Math.min(hi, Math.max(lo, v));
export const CELL = 0.1;

/** How far (x, z) is from the footprint of `s`: negative inside it. */
/** The room a route likes to keep from solids and from the other walker, metres beyond its own radius. */
export const COMFORT = 0.3;
export function solidDist(s: Solid, x: number, z: number): number {
	const dx = x - s.x;
	const dz = z - s.z;
	if (s.r !== undefined) return Math.hypot(dx, dz) - s.r;
	const c = Math.cos(s.yaw);
	const n = Math.sin(s.yaw);
	const u = Math.abs(dx * c - dz * n) - s.hx;
	const v = Math.abs(dx * n + dz * c) - s.hz;
	return Math.hypot(Math.max(u, 0), Math.max(v, 0)) + Math.min(Math.max(u, v), 0);
}
/** The distance from (x, z) to the nearest footprint in `solids`, and which. */
export function nearest(x: number, z: number, solids: readonly Solid[] = SOLIDS): { d: number; s: Solid | null } {
	let d = Infinity;
	let s: Solid | null = null;
	for (const k of solids) {
		const q = solidDist(k, x, z);
		if (q < d) {
			d = q;
			s = k;
		}
	}
	return { d, s };
}
/** A box of ground: `x0`..`x1` by `z0`..`z1`. */
export type Box = { x0: number; x1: number; z0: number; z1: number };
/** Walkable ground: a box, less the boxes in `out` (the corners of it that are not the clearing). */
export type Bounds = Box & { out?: readonly Box[] };
/** `b` with `d` taken off it all round: its box `d` in from each side, each box cut out of it `d` wider. */
export const inset = (b: Bounds, d: number): Bounds => ({ x0: b.x0 + d, x1: b.x1 - d, z0: b.z0 + d, z1: b.z1 - d, out: b.out?.map((o) => ({ x0: o.x0 - d, x1: o.x1 + d, z0: o.z0 - d, z1: o.z1 + d })) });
/** Whether a body of radius `r` at (x, z) is wholly on the ground `b`: inside its box and clear of every box cut out of it. */
export function within(b: Bounds, x: number, z: number, r: number): boolean {
	if (x < b.x0 + r || x > b.x1 - r || z < b.z0 + r || z > b.z1 - r) return false;
	if (b.out)
		for (const o of b.out) {
			const dx = Math.max(o.x0 - x, 0, x - o.x1);
			const dz = Math.max(o.z0 - z, 0, z - o.z1);
			if (dx * dx + dz * dz < r * r || (dx === 0 && dz === 0)) return false;
		}
	return true;
}
/** Whether a body of radius `r` at (x, z) is inside the walkable bounds and touches no footprint. The exact test. */
export function clear(x: number, z: number, r: number, solids: readonly Solid[] = SOLIDS, b: Bounds = WALK): boolean {
	if (!within(b, x, z, r)) return false;
	for (const k of solids) if (solidDist(k, x, z) < r) return false;
	return true;
}

/**
 * The distance to the nearest of some footprints, anywhere in the bounds, cheap enough to ask thousands of times
 * in a search: the exact distances at the corners of cells a twentieth of a metre across (each worked out the
 * first time it is wanted), smoothed between them. Good to a centimetre, but for the cell at a box's very corner.
 * Nothing is further than `FAR`: beyond that it does not matter how far.
 */
const FAR = 1;
export class Field {
	private readonly nx: number;
	private readonly nz: number;
	private readonly d: Float32Array;
	private readonly x0: number;
	private readonly z0: number;
	constructor(
		readonly solids: readonly Solid[],
		readonly bounds: Bounds = WALK,
		readonly cell = 0.05,
	) {
		// (A metre beyond the bounds each way: a nose or a tail's end reaches past where a middle may stand.)
		this.x0 = bounds.x0 - 1;
		this.z0 = bounds.z0 - 1;
		this.nx = Math.ceil((bounds.x1 - bounds.x0 + 2) / cell) + 2;
		this.nz = Math.ceil((bounds.z1 - bounds.z0 + 2) / cell) + 2;
		this.d = new Float32Array(this.nx * this.nz).fill(Number.NaN);
	}
	private corner(i: number, j: number): number {
		const c = j * this.nx + i;
		let v = this.d[c];
		if (v !== v) {
			const x = this.x0 + i * this.cell;
			const z = this.z0 + j * this.cell;
			v = FAR;
			for (const k of this.around(x, z)) v = Math.min(v, solidDist(k, x, z));
			this.d[c] = v;
		}
		return v;
	}
	/** The solids within `FAR` of anywhere in the square metre (x, z) is in: the few a corner there need measure. */
	private around(x: number, z: number): readonly Solid[] {
		const key = Math.floor(x) * 4096 + Math.floor(z);
		let near = this.near.get(key);
		if (!near) {
			near = this.solids.filter((k) => solidDist(k, Math.floor(x) + 0.5, Math.floor(z) + 0.5) < FAR + 0.71);
			this.near.set(key, near);
		}
		return near;
	}
	private readonly near = new Map<number, readonly Solid[]>();
	at(x: number, z: number): number {
		const fx = clampTo((x - this.x0) / this.cell, 0, this.nx - 1.001);
		const fz = clampTo((z - this.z0) / this.cell, 0, this.nz - 1.001);
		const i = Math.floor(fx);
		const j = Math.floor(fz);
		const u = fx - i;
		const v = fz - j;
		return (this.corner(i, j) * (1 - u) + this.corner(i + 1, j) * u) * (1 - v) + (this.corner(i, j + 1) * (1 - u) + this.corner(i + 1, j + 1) * u) * v;
	}
}

/** A disc to keep out of for one plan: the other walker, standing. */
export type Disc = { x: number; z: number; r: number };

export class Grid {
	readonly nx: number;
	readonly nz: number;
	readonly blocked: Uint8Array;
	private g: Float32Array;
	private from: Int32Array;
	private state: Uint8Array;
	private heap: number[] = [];
	private f: Float32Array;
	/**
	 * Each end of a path snapped to its own nearest open cell, whichever stretch of open cells that is in (scripts/
	 * hero-nav-check.ts --plant pocket: its `walk back` rule must FAIL).
	 */
	blind = false;

	/** `radius`: the walker's body. `slack`: what a path keeps clear beyond it, so a turn's arc has room. */
	constructor(
		readonly radius: number,
		readonly slack = 0.08,
		readonly solids: readonly Solid[] = SOLIDS,
		readonly bounds: Bounds = WALK,
	) {
		this.nx = Math.ceil((bounds.x1 - bounds.x0) / CELL);
		this.nz = Math.ceil((bounds.z1 - bounds.z0) / CELL);
		const n = this.nx * this.nz;
		this.blocked = new Uint8Array(n);
		this.spare = new Float32Array(n);
		this.g = new Float32Array(n);
		this.f = new Float32Array(n);
		this.from = new Int32Array(n);
		this.state = new Uint8Array(n);
		const reach = radius + slack + CELL * 0.7072;
		for (let j = 0; j < this.nz; j++)
			for (let i = 0; i < this.nx; i++) {
				const [x, z] = this.centre(i, j);
				this.blocked[j * this.nx + i] = clear(x, z, reach, solids, bounds) ? 0 : 1;
				this.spare[j * this.nx + i] = nearest(x, z, solids).d - radius;
			}
	}
	centre(i: number, j: number): P2 {
		return [this.bounds.x0 + (i + 0.5) * CELL, this.bounds.z0 + (j + 0.5) * CELL];
	}
	cell(x: number, z: number): [number, number] {
		return [Math.floor((x - this.bounds.x0) / CELL), Math.floor((z - this.bounds.z0) / CELL)];
	}
	private shut(i: number, j: number, discs: readonly Disc[]): boolean {
		if (i < 0 || j < 0 || i >= this.nx || j >= this.nz) return true;
		if (this.blocked[j * this.nx + i]) return true;
		if (discs.length) {
			const [x, z] = this.centre(i, j);
			for (const d of discs) if ((x - d.x) ** 2 + (z - d.z) ** 2 < (d.r + CELL * 0.7072) ** 2) return true;
		}
		return false;
	}
	/** Whether the grid lets a walker stand at (x, z). */
	open(x: number, z: number, discs: readonly Disc[] = []): boolean {
		const [i, j] = this.cell(x, z);
		return !this.shut(i, j, discs);
	}
	/** The open cell nearest to (x, z) within `within` metres, as its centre; null if there is none. */
	snap(x: number, z: number, discs: readonly Disc[] = [], within = 1.2): P2 | null {
		const [ci, cj] = this.cell(x, z);
		if (!this.shut(ci, cj, discs)) return this.centre(ci, cj);
		const R = Math.ceil(within / CELL);
		let best: P2 | null = null;
		let bd = within * within;
		for (let dj = -R; dj <= R; dj++)
			for (let di = -R; di <= R; di++) {
				if (this.shut(ci + di, cj + dj, discs)) continue;
				const c = this.centre(ci + di, cj + dj);
				const d = (c[0] - x) ** 2 + (c[1] - z) ** 2;
				if (d < bd) {
					bd = d;
					best = c;
				}
			}
		return best;
	}
	/** Which stretch of joined open cells each cell is in (0 for a shut one): two cells can be walked between only if they share it. */
	private room: Int16Array | null = null;
	private rooms(): Int16Array {
		if (this.room) return this.room;
		const room = new Int16Array(this.nx * this.nz);
		let n = 0;
		for (let c0 = 0; c0 < room.length; c0++) {
			if (this.blocked[c0] || room[c0]) continue;
			n++;
			const queue = [c0];
			room[c0] = n;
			for (let q = 0; q < queue.length; q++) {
				const c = queue[q];
				const ci = c % this.nx;
				const cj = Math.floor(c / this.nx);
				for (const [di, dj] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
					const ni = ci + di;
					const nj = cj + dj;
					if (ni < 0 || nj < 0 || ni >= this.nx || nj >= this.nz) continue;
					const k = nj * this.nx + ni;
					if (this.blocked[k] || room[k]) continue;
					room[k] = n;
					queue.push(k);
				}
			}
		}
		this.room = room;
		return room;
	}
	/** Which stretch of joined open cells (x, z)'s cell is in (0: shut). */
	roomAt(p: P2): number {
		const [i, j] = this.cell(p[0], p[1]);
		return i < 0 || j < 0 || i >= this.nx || j >= this.nz ? 0 : this.rooms()[j * this.nx + i];
	}
	/**
	 * The open cell nearest to (x, z), within `within` metres of it, that can be walked to from `from` (and is not
	 * under one of `discs`): a goal for a place somebody pointed at. Null when there is none: a pocket shut in by
	 * footprints is open, and cannot be reached.
	 */
	reachable(from: P2, x: number, z: number, discs: readonly Disc[] = [], within = 1.2): P2 | null {
		const s = this.snap(from[0], from[1]);
		if (!s) return null;
		const room = this.rooms();
		const [si, sj] = this.cell(s[0], s[1]);
		const mine = room[sj * this.nx + si];
		const [ci, cj] = this.cell(x, z);
		const R = Math.ceil(within / CELL);
		let best: P2 | null = null;
		let bd = within * within;
		for (let dj = -R; dj <= R; dj++)
			for (let di = -R; di <= R; di++) {
				const i = ci + di;
				const j = cj + dj;
				if (this.shut(i, j, discs) || room[j * this.nx + i] !== mine) continue;
				const c = this.centre(i, j);
				const d = (c[0] - x) ** 2 + (c[1] - z) ** 2;
				if (d < bd) {
					bd = d;
					best = c;
				}
			}
		return best;
	}
	/** Whether the straight line from a to b stays in open cells. */
	/** Each cell's room to spare: how far its middle is from the nearest footprint, beyond the walker's radius. */
	private spare: Float32Array;
	/** Routes keep this much room when they can (a step costs more the nearer it passes a solid or a disc); 0 for the shortest way. */
	comfort = COMFORT;
	private tight(c: number, discs: readonly Disc[]): number {
		if (this.comfort <= 0) return 0;
		let room = this.spare[c];
		if (discs.length) {
			const [x, z] = this.centre(c % this.nx, Math.floor(c / this.nx));
			for (const d of discs) room = Math.min(room, Math.hypot(x - d.x, z - d.z) - d.r - this.radius);
		}
		return room < this.comfort ? 1 - Math.max(room, 0) / this.comfort : 0;
	}
	sees(a: P2, b: P2, discs: readonly Disc[] = [], floor = 0): boolean {
		const d = Math.hypot(b[0] - a[0], b[1] - a[1]);
		const n = Math.max(1, Math.ceil(d / (CELL * 0.4)));
		for (let k = 0; k <= n; k++) {
			const t = k / n;
			const x = a[0] + (b[0] - a[0]) * t;
			const z = a[1] + (b[1] - a[1]) * t;
			if (!this.open(x, z, discs)) return false;
			if (floor > 0) {
				const [i, j] = this.cell(x, z);
				if (1 - this.tight(j * this.nx + i, discs) < floor) return false;
			}
		}
		return true;
	}

	/**
	 * The open cell nearest to `from`, counted in steps over open cells, at which `ok` holds: somewhere a walker can
	 * actually get to (to be out of another's way, say). Null when there is none within `within` metres of walking.
	 */
	refuge(from: P2, discs: readonly Disc[], ok: (x: number, z: number) => boolean, within = 8): P2 | null {
		const s = this.snap(from[0], from[1], discs);
		if (!s) return null;
		const [si, sj] = this.cell(s[0], s[1]);
		const nx = this.nx;
		this.state.fill(0);
		const queue = [sj * nx + si];
		this.state[queue[0]] = 1;
		this.g[queue[0]] = 0;
		for (let q = 0; q < queue.length; q++) {
			const c = queue[q];
			const ci = c % nx;
			const cj = Math.floor(c / nx);
			const [x, z] = this.centre(ci, cj);
			if (ok(x, z)) return [x, z];
			if (this.g[c] * CELL > within) continue;
			for (const [di, dj] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
				const ni = ci + di;
				const nj = cj + dj;
				if (this.shut(ni, nj, discs)) continue;
				const n = nj * nx + ni;
				if (this.state[n]) continue;
				this.state[n] = 1;
				this.g[n] = this.g[c] + 1;
				queue.push(n);
			}
		}
		return null;
	}

	/**
	 * The way from `a` to `b` round everything, as corner points (the first is `a`, the last `b`), or null when there
	 * is none. `a` and `b` themselves may lie in shut cells close to a thing (a mark at the terminal does): the path
	 * then starts and ends with a short straight leg to the nearest open cell, which the mover walks under the exact test.
	 * The two ends' cells are in one stretch of open cells where there is one within reach of both (`reachable`): the
	 * nearest open cell to a fox standing close against the stack was one of three shut in between the stack's feet,
	 * the yard's 31 cm off, and it stood there with no way anywhere for good.
	 */
	path(a: P2, b: P2, discs: readonly Disc[] = []): P2[] | null {
		let s = this.snap(a[0], a[1], discs);
		let e = this.snap(b[0], b[1], discs);
		if (!s || !e) return null;
		if (!this.blind && this.roomAt(s) !== this.roomAt(e)) {
			const s2 = this.reachable(b, a[0], a[1], discs);
			if (s2) s = s2;
			else e = this.reachable(a, b[0], b[1], discs) ?? e;
		}
		const [si, sj] = this.cell(s[0], s[1]);
		const [ei, ej] = this.cell(e[0], e[1]);
		const nx = this.nx;
		const start = sj * nx + si;
		const goal = ej * nx + ei;
		this.state.fill(0);
		const heap = this.heap;
		heap.length = 0;
		const f = this.f;
		const push = (c: number) => {
			heap.push(c);
			let i = heap.length - 1;
			while (i > 0) {
				const p = (i - 1) >> 1;
				if (f[heap[p]] <= f[heap[i]]) break;
				[heap[p], heap[i]] = [heap[i], heap[p]];
				i = p;
			}
		};
		const pop = (): number => {
			const top = heap[0];
			const last = heap.pop() as number;
			if (heap.length) {
				heap[0] = last;
				let i = 0;
				for (;;) {
					const l = 2 * i + 1;
					const r = l + 1;
					let m = i;
					if (l < heap.length && f[heap[l]] < f[heap[m]]) m = l;
					if (r < heap.length && f[heap[r]] < f[heap[m]]) m = r;
					if (m === i) break;
					[heap[m], heap[i]] = [heap[i], heap[m]];
					i = m;
				}
			}
			return top;
		};
		const h = (c: number) => {
			const dx = Math.abs((c % nx) - ei);
			const dz = Math.abs(Math.floor(c / nx) - ej);
			return (Math.max(dx, dz) + 0.4142 * Math.min(dx, dz)) * 1.001;
		};
		this.g[start] = 0;
		f[start] = h(start);
		this.from[start] = -1;
		this.state[start] = 1;
		push(start);
		let found = false;
		while (heap.length) {
			const c = pop();
			if (this.state[c] === 2) continue;
			this.state[c] = 2;
			if (c === goal) {
				found = true;
				break;
			}
			const ci = c % nx;
			const cj = Math.floor(c / nx);
			for (let dj = -1; dj <= 1; dj++)
				for (let di = -1; di <= 1; di++) {
					if (!di && !dj) continue;
					const ni = ci + di;
					const nj = cj + dj;
					if (this.shut(ni, nj, discs)) continue;
					// No cutting a corner between two shut cells.
					if (di && dj && (this.shut(ci + di, cj, discs) || this.shut(ci, cj + dj, discs))) continue;
					const n = nj * nx + ni;
					if (this.state[n] === 2) continue;
					const g = this.g[c] + (di && dj ? 1.4142 : 1) * (1 + 2.5 * this.tight(n, discs));
					if (this.state[n] === 1 && g >= this.g[n]) continue;
					this.g[n] = g;
					f[n] = g + h(n);
					this.from[n] = c;
					this.state[n] = 1;
					push(n);
				}
		}
		if (!found) return null;
		const cells: P2[] = [];
		for (let c = goal; c >= 0; c = this.from[c]) cells.push(this.centre(c % nx, Math.floor(c / nx)));
		cells.reverse();
		// Pull the string tight: from each kept point, go on to the farthest one it can see.
		const ease = cells.map((q) => {
			const [ci, cj] = this.cell(q[0], q[1]);
			return 1 - this.tight(cj * nx + ci, discs);
		});
		const least = new Array<number>(cells.length).fill(1);
		const out: P2[] = [cells[0]];
		let i = 0;
		while (i < cells.length - 1) {
			let j = cells.length - 1;
			// (Not tighter than the cells' way was between the two: the room the search paid for is kept.)
			let m = 1;
			for (let k = i; k < cells.length; k++) {
				m = Math.min(m, ease[k]);
				least[k] = m;
			}
			while (j > i + 1 && !this.sees(cells[i], cells[j], discs, least[j] - 0.05)) j--;
			out.push(cells[j]);
			i = j;
		}
		if (Math.hypot(out[0][0] - a[0], out[0][1] - a[1]) > 1e-6) out.unshift(a);
		const last = out[out.length - 1];
		if (Math.hypot(last[0] - b[0], last[1] - b[1]) > 1e-6) out.push(b);
		return out;
	}
}

/** The length of a path. */
export function pathLength(p: readonly P2[]): number {
	let d = 0;
	for (let i = 1; i < p.length; i++) d += Math.hypot(p[i][0] - p[i - 1][0], p[i][1] - p[i - 1][1]);
	return d;
}
/** The smallest signed turn from heading `a` to heading `b`. */
export const turnTo = (a: number, b: number) => Math.atan2(Math.sin(b - a), Math.cos(b - a));
/** A heading as a unit step in plan: heading 0 looks along +x, a quarter turn looks along -z (as `rotY` turns +x). */
export const dirOf = (h: number): P2 => [Math.cos(h), -Math.sin(h)];
export const headingOf = (dx: number, dz: number) => Math.atan2(-dz, dx);

type Scratch = { n: number; g: Float32Array; prev: Int32Array; shut: Uint8Array; rooms: Float32Array; sweeps: Float32Array; key: Float32Array; node: Int32Array };
let scratch: Scratch | null = null;
/** A place and a heading. */
export type Pose = [x: number, z: number, h: number];
const BINS = 24;
/**
 * A way for a long body through close quarters: from a pose to another (or to any pose `goal` accepts), by turns
 * on the spot, steps forward, short steps back or to the side, and arcs, each of which the whole body fits
 * through. A search over places a tenth of a metre apart and headings fifteen degrees apart, out to `reach`
 * metres from where it starts. `room(x, z, h)`: the least room the body has at a pose, which every pose on the
 * way keeps above `gap` (a start with less may only move to more). `soft`: what a pose costs besides, per metre
 * (a tail with nowhere to lie). `sweep`: the room what trails behind the body has at a pose (its tail), which
 * every pose of a turn or an arc keeps above nothing: where a turn would sweep the tail into something, it steps
 * out first to where it would not. It prefers going forward to backing, and backing to stepping sideways; it turns
 * where the turn is free, and otherwise steps out to where it is: an animal's three-point turn. The poses to
 * pass through, in order, without the start; null if there is no such way within `budget` poses looked at.
 * A generator: it looks at `chunk` poses and yields, so that a search is spread over the steps of the one who
 * waits for it (who stands a moment, as one does before a turn in a tight place) and no step pays for it all.
 */
export function* poseSearch(from: Pose, room: (x: number, z: number, h: number) => number, soft: (x: number, z: number, h: number) => number, goal: Pose | ((x: number, z: number, h: number) => boolean), gap: number, reach = 1.2, budget = 1500, sweep: ((x: number, z: number, h: number) => number) | null = null, chunk = 80): Generator<void, Pose[] | null, void> {
	const N = Math.ceil(reach / CELL);
	const W = 2 * N + 1;
	const dh = (2 * Math.PI) / BINS;
	const size = W * W * BINS;
	const H = 4 * N + 3;
	const B2 = 2 * BINS;
	// (One set of arrays, kept and used again: a search is made and done with before the next is begun, and a
	// megabyte made new for each would be the collector's work in the middle of a frame.)
	if (!scratch || scratch.n !== N) scratch = { n: N, g: new Float32Array(size), prev: new Int32Array(size), shut: new Uint8Array(size), rooms: new Float32Array(H * H * B2), sweeps: new Float32Array(H * H * B2), key: new Float32Array(size * 4), node: new Int32Array(size * 4) };
	const { g, prev, shut, rooms, sweeps } = scratch;
	let { key: hk, node: hn } = scratch;
	g.fill(Infinity);
	prev.fill(-1);
	shut.fill(0);
	rooms.fill(Number.NaN);
	if (sweep) sweeps.fill(Number.NaN);
	// (Room is asked at half steps of heading and of place too: kept, since many moves pass through the same ones.)
	const half = (i2: number, j2: number, k2: number) => i2 + 2 * N + 1 + (j2 + 2 * N + 1) * H + (((k2 % B2) + B2) % B2) * H * H;
	const roomAt = (i2: number, j2: number, k2: number) => {
		const key = half(i2, j2, k2);
		let r = rooms[key];
		if (r !== r) {
			r = room(from[0] + (i2 * CELL) / 2, from[1] + (j2 * CELL) / 2, from[2] + (k2 * dh) / 2);
			rooms[key] = r;
		}
		return r;
	};
	const sweepAt = (i2: number, j2: number, k2: number) => {
		const key = half(i2, j2, k2);
		let r = sweeps[key];
		if (r !== r) {
			r = (sweep as (x: number, z: number, h: number) => number)(from[0] + (i2 * CELL) / 2, from[1] + (j2 * CELL) / 2, from[2] + (k2 * dh) / 2);
			sweeps[key] = r;
		}
		return r;
	};
	const id = (i: number, j: number, k: number) => i + N + (j + N) * W + k * W * W;
	const poseOf = (n: number): Pose => {
		const k = Math.floor(n / (W * W));
		const j = Math.floor((n - k * W * W) / W) - N;
		const i = (n % W) - N;
		return [from[0] + i * CELL, from[1] + j * CELL, from[2] + k * dh];
	};
	const to = typeof goal === 'function' ? null : goal;
	const done = (x: number, z: number, h: number) => (to ? Math.hypot(x - to[0], z - to[1]) <= CELL * 0.75 && Math.abs(turnTo(h, to[2])) <= dh * 0.55 : (goal as (x: number, z: number, h: number) => boolean)(x, z, h));
	// (Leant on a little more than is exact: a way a few steps longer, found in a third of the looking.)
	const guess = (x: number, z: number, h: number) => (to ? 1.4 * (Math.max(0, Math.hypot(x - to[0], z - to[1]) - CELL * 0.75) + 0.2 * Math.abs(turnTo(h, to[2]))) : 0);
	let heaped = 0;
	const push = (f: number, n: number) => {
		if (heaped === hk.length) {
			const k2 = new Float32Array(heaped * 2);
			const n2 = new Int32Array(heaped * 2);
			k2.set(hk);
			n2.set(hn);
			hk = k2;
			hn = n2;
			(scratch as Scratch).key = k2;
			(scratch as Scratch).node = n2;
		}
		let c = heaped++;
		while (c > 0) {
			const up = (c - 1) >> 1;
			if (hk[up] <= f) break;
			hk[c] = hk[up];
			hn[c] = hn[up];
			c = up;
		}
		hk[c] = f;
		hn[c] = n;
	};
	const pop = (): number => {
		const top = hn[0];
		heaped--;
		if (heaped > 0) {
			const f = hk[heaped];
			const n = hn[heaped];
			let c = 0;
			for (;;) {
				let m = 2 * c + 1;
				if (m >= heaped) break;
				if (m + 1 < heaped && hk[m + 1] < hk[m]) m++;
				if (hk[m] >= f) break;
				hk[c] = hk[m];
				hn[c] = hn[m];
				c = m;
			}
			hk[c] = f;
			hn[c] = n;
		}
		return top;
	};
	const start = id(0, 0, 0);
	if (to && done(from[0], from[1], from[2])) return [[to[0], to[1], from[2] + turnTo(from[2], to[2])]];
	g[start] = 0;
	push(guess(from[0], from[1], from[2]), start);
	let found = -1;
	let looked = 0;
	while (heaped > 0 && looked < budget) {
		const n = pop();
		if (shut[n]) continue;
		shut[n] = 1;
		if (++looked % chunk === 0) yield;
		const k = Math.floor(n / (W * W));
		const j = Math.floor((n - k * W * W) / W) - N;
		const i = (n % W) - N;
		const x = from[0] + i * CELL;
		const z = from[1] + j * CELL;
		const h = from[2] + k * dh;
		if (done(x, z, h)) {
			found = n;
			break;
		}
		const here = roomAt(2 * i, 2 * j, 2 * k);
		const ok = (r: number) => r >= gap || r > here;
		const trail = sweep ? sweepAt(2 * i, 2 * j, 2 * k) : 0;
		const swept = (r: number) => r >= 0 || r > trail;
		const go = (di: number, dj: number, dk: number, cost: number) => {
			const ni = i + di;
			const nj = j + dj;
			if (ni < -N || ni > N || nj < -N || nj > N) return;
			const nk = (k + dk + BINS) % BINS;
			const m = id(ni, nj, nk);
			if (shut[m]) return;
			const there = roomAt(2 * ni, 2 * nj, 2 * (k + dk));
			if (!ok(there)) return;
			// (Half way too, unless both ends have room enough that the middle must: a step is a hand's breadth.)
			if ((here < gap + 0.1 || there < gap + 0.1) && !ok(roomAt(2 * i + di, 2 * j + dj, 2 * k + dk))) return;
			if (dk && sweep) {
				const end = sweepAt(2 * ni, 2 * nj, 2 * (k + dk));
				if (!swept(end) || ((trail < 0.1 || end < 0.1) && !swept(sweepAt(2 * i + di, 2 * j + dj, 2 * k + dk)))) return;
			}
			const px = from[0] + ni * CELL;
			const pz = from[1] + nj * CELL;
			const ph = from[2] + nk * dh;
			const len = Math.hypot(di, dj) * CELL;
			const c = g[n] + cost + soft(px, pz, ph) * Math.max(len, 0.03);
			if (c < g[m]) {
				g[m] = c;
				prev[m] = n;
				push(c + guess(px, pz, ph), m);
			}
		};
		go(0, 0, 1, 0.045);
		go(0, 0, -1, 0.045);
		for (let di = -1; di <= 1; di++)
			for (let dj = -1; dj <= 1; dj++) {
				if (!di && !dj) continue;
				const len = Math.hypot(di, dj) * CELL;
				const rel = Math.abs(turnTo(h, headingOf(di, dj)));
				if (rel <= 0.62) {
					go(di, dj, 0, len * (1 + 0.6 * rel));
					go(di, dj, 1, len * (1 + 0.6 * rel) + 0.02);
					go(di, dj, -1, len * (1 + 0.6 * rel) + 0.02);
				} else if (rel >= Math.PI - 0.62) go(di, dj, 0, len * 2.2);
				else go(di, dj, 0, len * 3.2);
			}
	}
	if (found < 0) return null;
	// Back along the way found, keeping only the poses where what it is doing changes.
	const chain: number[] = [];
	for (let n = found; n !== -1; n = prev[n]) chain.push(n);
	chain.reverse();
	const out: Pose[] = [];
	const kind = (a: number, b: number) => b - a;
	let run = 0;
	for (let c = 1; c < chain.length; c++) {
		// (A long turn is kept in pieces of under a quarter turn, so the way round it was found is the way it is made.)
		if (c + 1 < chain.length && kind(chain[c - 1], chain[c]) === kind(chain[c], chain[c + 1]) && ++run < 5) continue;
		run = 0;
		out.push(poseOf(chain[c]));
	}
	if (to) {
		const last = out.length ? out[out.length - 1] : from;
		if (Math.hypot(last[0] - to[0], last[1] - to[1]) > 1e-3 || Math.abs(turnTo(last[2], to[2])) > 1e-3) out.push([to[0], to[1], last[2] + turnTo(last[2], to[2])]);
	}
	// (Headings run on from one pose to the next, never jumping a whole turn.)
	let h = from[2];
	for (const q of out) {
		q[2] = h + turnTo(h, q[2]);
		h = q[2];
	}
	return out;
}

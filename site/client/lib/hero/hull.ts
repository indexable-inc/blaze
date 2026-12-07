/**
 * The bodies of everyone in "First fire" as capsules, fitted from the meshes the picture draws (actors.ts), and the
 * one place collision between them, and between them and the world's solids, is measured. One home: the walkers'
 * solvers (behave.ts), the collision check (scripts/hero-collide-check.ts) and anything that wants to know where a
 * body is (the grass that a foot or a tail pushes aside) read `Hull`.
 *
 * The fit. Skinning is rigid (one bone a vertex), so each bone's own triangles are a rigid piece: it gets the fewest
 * capsules that hold every one of its vertices (a capsule round the piece along its long axis, split in two where
 * two hold it in much less room, a few times over; each triangle goes whole to one side, so nothing drawn lies
 * between two). A triangle stitched across two bones (the fox's coat, its brush of a tail) lies inside the hull of
 * its corners, which are on two bones: it gets a seam capsule from the middle of its corners on the one bone to the
 * middle of those on the other, as wide as the furthest of them, so the coat is held however the joint bends. Every
 * vertex is inside the posed hull, by construction (`fitError` measures it: 0).
 *
 * Posed, each capsule's ends ride their bones (a bone that scales, a fluffed tail, a breathing chest, widens it by
 * its largest scale). The broadphase is a box per capsule and per body, and a fixed tree of boxes over the world's
 * solids (built once: they never move); there are a few bodies, so bodies against bodies are box tests. The
 * narrowphase is exact: segment against segment, and a segment against a solid's signed distance (convex along a
 * line, so its least is found by golden section).
 */
import { Math } from './dmath';
import { RIG, buildActors } from './actors';
import { type Ball, type Room, barrelDistXYZ, headDistXYZ, solidDist3XYZ } from './body';
import { type M4, type V3 } from './math';
import { Mesh, STRIDE } from './mesh';
import { ABONE } from './rig';
import { type Bounds, inset, solidDist, within } from './nav';
import { BONE, FLOOR, PLACES, SURFACES, type Solid, TOP_DEPTH, heightAt, slabGap, topAt } from './world';

/** Who a capsule belongs to. */
export const WHO_HULL = { robot: 0, fox: 1, birdA: 2, birdB: 3, squirrel: 4 } as const;
export type HullWho = keyof typeof WHO_HULL;
export const HULL_WHO = Object.keys(WHO_HULL) as HullWho[];

/** A capsule in the rest frame: end `a` on bone `bone`, end `b` on bone `bone2` (the same bone but at a seam), radius `r`. */
export type Cap = { who: number; part: string; bone: number; a: V3; bone2: number; b: V3; r: number };

const BONE_NAME: Record<number, string> = {
	...Object.fromEntries(Object.entries(ABONE).map(([k, v]) => [v, k])),
	[BONE.birdA]: 'birdA',
	[BONE.birdB]: 'birdB',
	[BONE.birdAHead]: 'birdA head',
	[BONE.birdBHead]: 'birdB head',
	// (Each bird's wings, tail and feet: `birdA armL` and so on.)
	...Object.fromEntries(
		(['A', 'B'] as const).flatMap((w) =>
			(['ArmL', 'HandL', 'ArmR', 'HandR', 'Tail', 'Feet'] as const).map((p) => [BONE[`bird${w}${p}`], `bird${w} ${p[0].toLowerCase()}${p.slice(1)}`]),
		),
	),
	// The squirrel's (squirrel.ts): `sq body` and so on; not its nut or its crumbs, which are no body.
	...Object.fromEntries((['Body', 'Head', 'TailA', 'TailB', 'TailC', 'Fore', 'Hind'] as const).map((p) => [BONE[`sq${p}`], `sq ${p[0].toLowerCase()}${p.slice(1)}`])),
};
const whoOfBone = (b: number): number => {
	const n = BONE_NAME[b];
	if (n === undefined) return -1;
	return n.startsWith('robot') ? WHO_HULL.robot : n.startsWith('fox') ? WHO_HULL.fox : n.startsWith('sq ') ? WHO_HULL.squirrel : n.startsWith('birdA') ? WHO_HULL.birdA : WHO_HULL.birdB;
};

// ---------------------------------------------------------------- the fit

type Fit = { a: V3; b: V3; r: number; vol: number };
const capVol = (r: number, l: number) => Math.PI * r * r * l + (4 / 3) * Math.PI * r * r * r;

/** The axes of some points (the covariance's eigenvectors, longest first, by power iteration and deflation) and their middle. */
function axesOf(p: Float64Array, ids: readonly number[]): { c: V3; us: V3[] } {
	const c: V3 = [0, 0, 0];
	for (const i of ids) for (let k = 0; k < 3; k++) c[k] += p[i * 3 + k];
	for (let k = 0; k < 3; k++) c[k] /= ids.length || 1;
	const m = [0, 0, 0, 0, 0, 0, 0, 0, 0];
	for (const i of ids) {
		const d = [p[i * 3] - c[0], p[i * 3 + 1] - c[1], p[i * 3 + 2] - c[2]];
		for (let r = 0; r < 3; r++) for (let k = 0; k < 3; k++) m[r * 3 + k] += d[r] * d[k];
	}
	const us: V3[] = [];
	for (let k = 0; k < 2; k++) {
		// (Started off the largest diagonal, a little askew, so a symmetric piece does not stall on a zero.)
		let u: V3 = m[0] >= m[4] && m[0] >= m[8] ? [1, 0.013, 0.021] : m[4] >= m[8] ? [0.017, 1, 0.011] : [0.012, 0.019, 1];
		for (let it = 0; it < 60; it++) {
			const v: V3 = [m[0] * u[0] + m[1] * u[1] + m[2] * u[2], m[3] * u[0] + m[4] * u[1] + m[5] * u[2], m[6] * u[0] + m[7] * u[1] + m[8] * u[2]];
			const l = Math.hypot(v[0], v[1], v[2]);
			if (l < 1e-12) break;
			u = [v[0] / l, v[1] / l, v[2] / l];
		}
		us.push(u);
		const lam = u[0] * (m[0] * u[0] + m[1] * u[1] + m[2] * u[2]) + u[1] * (m[3] * u[0] + m[4] * u[1] + m[5] * u[2]) + u[2] * (m[6] * u[0] + m[7] * u[1] + m[8] * u[2]);
		for (let r = 0; r < 3; r++) for (let q = 0; q < 3; q++) m[r * 3 + q] -= lam * u[r] * u[q];
	}
	const [a, b] = us;
	us.push([a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]);
	return { c, us };
}

/** The least capsule along one of the points' axes that holds them all (each end as near the middle as its points let it). */
function fitPoints(p: Float64Array, ids: readonly number[]): Fit {
	const { c, us } = axesOf(p, ids);
	let best: Fit | null = null;
	for (const u of us) {
		const f = fitAlong(p, ids, c, u);
		if (!best || f.vol < best.vol) best = f;
	}
	return best as Fit;
}
function fitAlong(p: Float64Array, ids: readonly number[], c: V3, u: V3): Fit {
	const ts: number[] = [];
	const ds: number[] = [];
	let r = 0;
	for (const i of ids) {
		const d: V3 = [p[i * 3] - c[0], p[i * 3 + 1] - c[1], p[i * 3 + 2] - c[2]];
		const t = d[0] * u[0] + d[1] * u[1] + d[2] * u[2];
		const q = Math.sqrt(Math.max(0, d[0] * d[0] + d[1] * d[1] + d[2] * d[2] - t * t));
		ts.push(t);
		ds.push(q);
		r = Math.max(r, q);
	}
	// The radius may be more than the widest point needs, for shorter ends: the least volume of a few tries.
	let best: Fit | null = null;
	for (const k of [1, 1.05, 1.12, 1.22, 1.35, 1.5]) {
		const R = r * k + 1e-5;
		let hi = -Infinity;
		let lo = Infinity;
		for (let j = 0; j < ts.length; j++) {
			const s = Math.sqrt(Math.max(0, R * R - ds[j] * ds[j]));
			hi = Math.max(hi, ts[j] - s);
			lo = Math.min(lo, ts[j] + s);
		}
		let fit: Fit;
		if (lo <= hi) fit = { a: [c[0] + u[0] * lo, c[1] + u[1] * lo, c[2] + u[2] * lo], b: [c[0] + u[0] * hi, c[1] + u[1] * hi, c[2] + u[2] * hi], r: R, vol: capVol(R, hi - lo) };
		else {
			// (Shorter than round: a ball, about the middle of where the ends would be.)
			const m = (lo + hi) / 2;
			const o: V3 = [c[0] + u[0] * m, c[1] + u[1] * m, c[2] + u[2] * m];
			let rr = 0;
			for (const i of ids) rr = Math.max(rr, Math.hypot(p[i * 3] - o[0], p[i * 3 + 1] - o[1], p[i * 3 + 2] - o[2]));
			fit = { a: o, b: o, r: rr + 1e-5, vol: capVol(rr, 0) };
		}
		if (!best || fit.vol < best.vol) best = fit;
	}
	return best as Fit;
}

/** A rigid piece's triangles (as corner index triples) split into the capsules that hold it in least room. */
function fitPiece(p: Float64Array, tris: readonly (readonly [number, number, number])[], budget: number): Fit[] {
	const corners = (ts: readonly (readonly [number, number, number])[]) => [...new Set(ts.flat())];
	const whole = fitPoints(p, corners(tris));
	if (budget <= 1 || tris.length < 8) return [whole];
	// Cut across each of its axes by the triangles' middles, at a few places; keep the best cut if it saves enough.
	const { c, us } = axesOf(p, corners(tris));
	let best: { vol: number; at: number; order: number[] } | null = null;
	for (const u of us) {
		const mid = tris.map((t) => {
			let s = 0;
			for (const i of t) s += (p[i * 3] - c[0]) * u[0] + (p[i * 3 + 1] - c[1]) * u[1] + (p[i * 3 + 2] - c[2]) * u[2];
			return s / 3;
		});
		const order = tris.map((_, i) => i).sort((x, y) => mid[x] - mid[y]);
		for (let q = 1; q < 10; q++) {
			const at = Math.round((q / 10) * order.length);
			if (at < 4 || order.length - at < 4) continue;
			const A = fitPoints(p, corners(order.slice(0, at).map((i) => tris[i])));
			const B = fitPoints(p, corners(order.slice(at).map((i) => tris[i])));
			if (!best || A.vol + B.vol < best.vol) best = { vol: A.vol + B.vol, at, order };
		}
	}
	if (!best || best.vol > SPLIT * whole.vol) return [whole];
	const left = best.order.slice(0, best.at).map((i) => tris[i]);
	const right = best.order.slice(best.at).map((i) => tris[i]);
	const half = Math.max(1, Math.floor(budget / 2));
	return [...fitPiece(p, left, half), ...fitPiece(p, right, budget - half)];
}

/** How many capsules a bone's own piece may take, and how much less room a cut in two must hold it in to be taken. */
const BUDGET = 16;
const SPLIT = 0.92;

/**
 * The capsules of every body in a built mesh: each actor bone's own triangles, and a seam for each pair of bones a
 * triangle is stitched across. `verts`/`idx` as `Mesh.finish` gives them (positions in each bone's rest frame).
 */
export function fitHull(verts: Uint8Array, idx: Uint32Array, nv: number): HullFit {
	const f32 = new Float32Array(verts.buffer, verts.byteOffset, nv * (STRIDE / 4));
	const p = new Float64Array(nv * 3);
	const bone = new Int32Array(nv);
	for (let i = 0; i < nv; i++) {
		p[i * 3] = f32[i * 8];
		p[i * 3 + 1] = f32[i * 8 + 1];
		p[i * 3 + 2] = f32[i * 8 + 2];
		bone[i] = verts[i * STRIDE + 20];
	}
	const own = new Map<number, [number, number, number][]>();
	const seam = new Map<string, { b0: number; b1: number; v0: Set<number>; v1: Set<number> }>();
	for (let t = 0; t + 2 < idx.length; t += 3) {
		const tri: [number, number, number] = [idx[t], idx[t + 1], idx[t + 2]];
		const bs = [...new Set(tri.map((i) => bone[i]))];
		if (bs.some((b) => whoOfBone(b) < 0)) continue;
		if (bs.length === 1) {
			const l = own.get(bs[0]) ?? [];
			l.push(tri);
			own.set(bs[0], l);
			continue;
		}
		// (Stitched across bones: a seam between each two of them.)
		for (let x = 0; x < bs.length; x++)
			for (let y = x + 1; y < bs.length; y++) {
				const [b0, b1] = bs[x] < bs[y] ? [bs[x], bs[y]] : [bs[y], bs[x]];
				const key = `${b0}|${b1}`;
				const s = seam.get(key) ?? { b0, b1, v0: new Set<number>(), v1: new Set<number>() };
				for (const i of tri) {
					if (bone[i] === b0) s.v0.add(i);
					else if (bone[i] === b1) s.v1.add(i);
					// (A corner on a third bone: its own place, in the nearer end's frame, is not known here. Not met.)
					else throw new Error(`hull: a triangle across three bones (${bs.join(', ')})`);
				}
				seam.set(key, s);
			}
	}
	const caps: Cap[] = [];
	for (const [b, tris] of [...own].sort((x, y) => x[0] - y[0]))
		for (const f of fitPiece(p, tris, BUDGET)) caps.push({ who: whoOfBone(b), part: BONE_NAME[b], bone: b, a: f.a, bone2: b, b: f.b, r: f.r });
	for (const s of seam.values()) {
		const mid = (vs: Set<number>): V3 => {
			const c: V3 = [0, 0, 0];
			for (const i of vs) for (let k = 0; k < 3; k++) c[k] += p[i * 3 + k] / vs.size;
			return c;
		};
		const a = mid(s.v0);
		const b = mid(s.v1);
		let r = 0;
		for (const i of s.v0) r = Math.max(r, Math.hypot(p[i * 3] - a[0], p[i * 3 + 1] - a[1], p[i * 3 + 2] - a[2]));
		for (const i of s.v1) r = Math.max(r, Math.hypot(p[i * 3] - b[0], p[i * 3 + 1] - b[1], p[i * 3 + 2] - b[2]));
		caps.push({ who: whoOfBone(s.b0), part: `${BONE_NAME[s.b0]}~${BONE_NAME[s.b1]}`, bone: s.b0, a, bone2: s.b1, b, r: r + 1e-5 });
	}
	// Each bone's piece: its convex bound (how far each of `DIRS` its vertices reach), and the places on it the check
	// measures (its vertices, and its own triangles' edges every `EDGE` metres).
	const byBone = new Map<number, number[]>();
	for (let i = 0; i < nv; i++) {
		if (whoOfBone(bone[i]) < 0) continue;
		const l = byBone.get(bone[i]) ?? [];
		l.push(i);
		byBone.set(bone[i], l);
	}
	const pieces: Piece[] = [];
	for (const [b, vs] of [...byBone].sort((x, y) => x[0] - y[0])) {
		const reach = new Float64Array(K).fill(-Infinity);
		for (const i of vs)
			for (let k = 0; k < K; k++) {
				const d = DIRS[k * 3] * p[i * 3] + DIRS[k * 3 + 1] * p[i * 3 + 1] + DIRS[k * 3 + 2] * p[i * 3 + 2];
				if (d > reach[k]) reach[k] = d;
			}
		const at: number[] = [];
		for (const i of vs) at.push(p[i * 3], p[i * 3 + 1], p[i * 3 + 2]);
		const seen = new Set<string>();
		for (const t of own.get(b) ?? [])
			for (let e = 0; e < 3; e++) {
				const u = t[e];
				const w = t[(e + 1) % 3];
				const key = u < w ? `${u}|${w}` : `${w}|${u}`;
				if (seen.has(key)) continue;
				seen.add(key);
				const L = Math.hypot(p[w * 3] - p[u * 3], p[w * 3 + 1] - p[u * 3 + 1], p[w * 3 + 2] - p[u * 3 + 2]);
				const n = Math.ceil(L / EDGE);
				for (let k = 1; k < n; k++) for (let c = 0; c < 3; c++) at.push(p[u * 3 + c] + ((p[w * 3 + c] - p[u * 3 + c]) * k) / n);
			}
		pieces.push({ who: whoOfBone(b), bone: b, part: BONE_NAME[b], reach, at: new Float32Array(at), balls: chainBalls(p, vs, own.get(b) ?? []), caps: caps.flatMap((c, i) => (c.bone === b && c.bone2 === b ? [i] : [])) });
	}
	return { caps, pieces };
}

/** A piece's balls are about this far apart along its long axis; its triangles are cut to pieces no longer than `CUT` first. */
const BALL = 0.025;
const CUT = 0.012;
/**
 * A chain of balls that holds a piece: its triangles cut small (no edge over `CUT`), binned by their middles along
 * the piece's long axis (and any vertex on none), a ball round each bin's corners. A triangle whose corners are in a
 * ball is in it (a ball is convex), so the piece is in the balls' union, whatever its shape; cut small, no long
 * triangle swells a ball past the piece's own girth. [x, y, z, r] each, in the bone's frame.
 */
function chainBalls(p: Float64Array, vs: readonly number[], tris: readonly (readonly [number, number, number])[]): Float64Array {
	const { c, us } = axesOf(p, vs);
	const u = us[0];
	const on = (x: number, y: number, z: number) => (x - c[0]) * u[0] + (y - c[1]) * u[1] + (z - c[2]) * u[2];
	// Every small triangle's corners (three points, nine numbers) and its middle's place along the axis.
	const pts: number[] = [];
	const mids: number[] = [];
	const used = new Set<number>();
	const P = (i: number, k: number) => p[i * 3 + k];
	for (const [i, j, k] of tris) {
		used.add(i).add(j).add(k);
		const e = Math.max(Math.hypot(P(j, 0) - P(i, 0), P(j, 1) - P(i, 1), P(j, 2) - P(i, 2)), Math.hypot(P(k, 0) - P(j, 0), P(k, 1) - P(j, 1), P(k, 2) - P(j, 2)), Math.hypot(P(i, 0) - P(k, 0), P(i, 1) - P(k, 1), P(i, 2) - P(k, 2)));
		const m = Math.max(1, Math.ceil(e / CUT));
		const at = (a: number, b: number): V3 => {
			const w = 1 - a / m - b / m;
			return [P(i, 0) * w + (P(j, 0) * a) / m + (P(k, 0) * b) / m, P(i, 1) * w + (P(j, 1) * a) / m + (P(k, 1) * b) / m, P(i, 2) * w + (P(j, 2) * a) / m + (P(k, 2) * b) / m];
		};
		const put = (x: V3, y: V3, z: V3) => {
			pts.push(...x, ...y, ...z);
			mids.push(on((x[0] + y[0] + z[0]) / 3, (x[1] + y[1] + z[1]) / 3, (x[2] + y[2] + z[2]) / 3));
		};
		for (let a = 0; a < m; a++)
			for (let b = 0; a + b < m; b++) {
				put(at(a, b), at(a + 1, b), at(a, b + 1));
				if (a + b + 1 < m) put(at(a + 1, b), at(a + 1, b + 1), at(a, b + 1));
			}
	}
	for (const i of vs)
		if (!used.has(i)) {
			const v: V3 = [P(i, 0), P(i, 1), P(i, 2)];
			pts.push(...v, ...v, ...v);
			mids.push(on(...v));
		}
	let lo = Infinity;
	let hi = -Infinity;
	for (const x of mids) {
		lo = Math.min(lo, x);
		hi = Math.max(hi, x);
	}
	const n = Math.max(1, Math.min(24, Math.ceil((hi - lo) / BALL)));
	const bin = (x: number) => Math.min(n - 1, Math.floor(((x - lo) / (hi - lo || 1)) * n));
	const l = new Float64Array(n * 3).fill(Infinity);
	const h = new Float64Array(n * 3).fill(-Infinity);
	for (let t = 0; t < mids.length; t++) {
		const b = bin(mids[t]);
		for (let q = 0; q < 9; q++) {
			const k = q % 3;
			l[b * 3 + k] = Math.min(l[b * 3 + k], pts[t * 9 + q]);
			h[b * 3 + k] = Math.max(h[b * 3 + k], pts[t * 9 + q]);
		}
	}
	const r = new Float64Array(n);
	const mid = (b: number, k: number) => (l[b * 3 + k] + h[b * 3 + k]) / 2;
	for (let t = 0; t < mids.length; t++) {
		const b = bin(mids[t]);
		for (let q = 0; q < 9; q += 3) r[b] = Math.max(r[b], Math.hypot(pts[t * 9 + q] - mid(b, 0), pts[t * 9 + q + 1] - mid(b, 1), pts[t * 9 + q + 2] - mid(b, 2)));
	}
	const out: number[] = [];
	for (let b = 0; b < n; b++) if (l[b * 3] !== Infinity) out.push(mid(b, 0), mid(b, 1), mid(b, 2), r[b] + 1e-5);
	return new Float64Array(out);
}

/** The ways a piece's convex bound is measured along: `K` spread evenly over the sphere (a Fibonacci lattice). */
export const K = 96;
const DIRS = (() => {
	const d = new Float64Array(K * 3);
	const g = Math.PI * (3 - Math.sqrt(5));
	for (let k = 0; k < K; k++) {
		const y = 1 - (2 * (k + 0.5)) / K;
		const r = Math.sqrt(1 - y * y);
		d[k * 3] = Math.cos(g * k) * r;
		d[k * 3 + 1] = y;
		d[k * 3 + 2] = Math.sin(g * k) * r;
	}
	return d;
})();
/** The check's places along a piece's own edges are at most this far apart. */
const EDGE = 0.012;

/**
 * A bone's rigid piece: its convex bound (the `K`-sided solid that holds its vertices: `reach[k]` how far they go
 * along `DIRS[k]`, in the bone's frame), the places on it the check measures, and its capsules (indices into `caps`).
 * The capsules are the fast bound (closed forms, the broadphase's boxes); the piece's solid the tight one (a few
 * millimetres off a smooth part's surface), and its balls (`chainBalls`) the one a solver moves a limb by: a solver
 * keeps out of whichever is furthest out.
 */
export type Piece = { who: number; bone: number; part: string; reach: Float64Array; at: Float32Array; balls: Float64Array; caps: number[] };
export type HullFit = { caps: Cap[]; pieces: Piece[] };

let fitted: HullFit | null = null;
/**
 * Every body's capsules, fitted once from the meshes the picture draws (the robot, the fox, and the two birds where
 * they perch, if the world has been laid). Built from a mesh of their own, so a check without a screen has them.
 */
export function hullFit(): HullFit {
	if (fitted && (fitted.caps.some((c) => c.who >= WHO_HULL.birdA) || PLACES.perches.length === 0)) return fitted;
	const keep = RIG.birds;
	const mb = new Mesh();
	buildActors(mb, PLACES.perches);
	RIG.birds = keep.length ? keep : RIG.birds;
	const { vertices, indices, nv } = mb.finish();
	fitted = fitHull(vertices, indices, nv);
	return fitted;
}

// ---------------------------------------------------------------- the ground

/** The earth's highest in each `CELL`-square cell (its corners and middle: the earth bends slowly), kept as asked for. */
const CELL = 0.04;
/** The grid's reach: cells from -`SPAN` to `SPAN` on each axis (41 m square, past anything a walker reaches); beyond, worked out each time. */
const SPAN = 512;
/** Each level of maxima: level L's cell is 2^L of the first's, and holds the highest of the four below it (NaN: not yet asked for). */
const LEVELS = 4;
const earthLevels = Array.from({ length: LEVELS }, (_, L) => new Float32Array(((2 * SPAN) >> L) ** 2).fill(Number.NaN));
function earthCell(i: number, j: number, L = 0): number {
	const n = (2 * SPAN) >> L;
	const a = i + (SPAN >> L);
	const b = j + (SPAN >> L);
	const inside = a >= 0 && b >= 0 && a < n && b < n;
	if (inside) {
		const v = earthLevels[L][a * n + b];
		if (v === v) return v;
	}
	let v: number;
	if (L === 0) {
		const x = i * CELL;
		const z = j * CELL;
		v = Math.max(heightAt(x, z), heightAt(x + CELL, z), heightAt(x, z + CELL), heightAt(x + CELL, z + CELL), heightAt(x + CELL / 2, z + CELL / 2), -0.02);
	} else v = Math.max(earthCell(2 * i, 2 * j, L - 1), earthCell(2 * i + 1, 2 * j, L - 1), earthCell(2 * i, 2 * j + 1, L - 1), earthCell(2 * i + 1, 2 * j + 1, L - 1));
	if (inside) earthLevels[L][a * n + b] = v;
	return v;
}
/**
 * The lowest a ball of radius `r` over (x, z) may have its middle and touch no ground as drawn: the earth's highest
 * under it, and a slab's top where the ball reaches over one (by the ball's own curve over the slab's edge, so it
 * rises smoothly as it comes over the edge, and never jumps). What every solver keeps a part over (behave.ts).
 */
export function floorUnder(x: number, z: number, r: number): number {
	let e = -Infinity;
	// (On the level whose cells are about the ball's size, a handful of cells: each the highest of the earth under it.)
	let L = 0;
	while (L < LEVELS - 1 && CELL * 2 ** L < r) L++;
	const c = CELL * 2 ** L;
	for (let i = Math.floor((x - r) / c); i <= Math.floor((x + r) / c); i++)
		for (let j = Math.floor((z - r) / c); j <= Math.floor((z + r) / c); j++) {
			// (Only the cells the disc reaches.)
			const dx = Math.max(i * c - x, 0, x - (i + 1) * c);
			const dz = Math.max(j * c - z, 0, z - (j + 1) * c);
			if (dx * dx + dz * dz <= r * r) e = Math.max(e, earthCell(i, j, L));
		}
	const d = slabGap(x, z);
	return Math.max(e + r, d < r ? FLOOR + Math.sqrt(r * r - d * d) : -Infinity);
}

// ---------------------------------------------------------------- posed

const pieceOfBone = new Map<number, Piece>();
/**
 * A bone's balls (`chainBalls`) put where `m` has the bone, appended to `out` as [x, y, z, r] (r grown by `pad`):
 * what a solver moves a limb by, trying a bone's frame before it is drawn.
 */
export function boneBalls(bone: number, m: M4, out: number[], pad = 0): number[] {
	if (!pieceOfBone.size) for (const p of hullFit().pieces) pieceOfBone.set(p.bone, p);
	const pc = pieceOfBone.get(bone);
	if (!pc) throw new Error(`hull: no piece on bone ${bone}`);
	const sc = most(m);
	const lb = pc.balls;
	const m0 = m[0], m1 = m[1], m2 = m[2], m4 = m[4], m5 = m[5], m6 = m[6], m8 = m[8], m9 = m[9], m10 = m[10], m12 = m[12], m13 = m[13], m14 = m[14];
	for (let k = 0; k < lb.length; k += 4) {
		const lx = lb[k], ly = lb[k + 1], lz = lb[k + 2];
		out.push(m0 * lx + m4 * ly + m8 * lz + m12, m1 * lx + m5 * ly + m9 * lz + m13, m2 * lx + m6 * ly + m10 * lz + m14, lb[k + 3] * sc + pad);
	}
	return out;
}

/** Denser sphere lattice option for `boneSupport` (e.g. smooth `foxHips`: `< 1.5 mm` sagitta); default stays `K` (96) so `headMesh` stays lean in startup's walk. */
const SUP_K = 320;
const SUP_DIRS = (() => {
	const d = new Float64Array(SUP_K * 3);
	const g = Math.PI * (3 - Math.sqrt(5));
	for (let k = 0; k < SUP_K; k++) {
		const y = 1 - (2 * (k + 0.5)) / SUP_K;
		const r = Math.sqrt(1 - y * y);
		d[k * 3] = Math.cos(g * k) * r;
		d[k * 3 + 1] = y;
		d[k * 3 + 2] = Math.sin(g * k) * r;
	}
	return d;
})();

const supportOfBone = new Map<number, Float64Array>();
/**
 * The places on a bone's mesh furthest out each way (its solid's corners, in the bone's frame, as [x, y, z] runs):
 * however the bone is turned, its lowest place is one of these (`dense = true` uses `SUP_K = 320` directions for
 * smooth trunk parts like `foxHips` to within ~1.5 mm; default `K = 96` keeps `headMesh` fast).
 */
export function boneSupport(bone: number, dense = false): Float64Array {
	const key = dense ? bone + 1024 : bone;
	let s = supportOfBone.get(key);
	if (s) return s;
	if (!pieceOfBone.size) for (const p of hullFit().pieces) pieceOfBone.set(p.bone, p);
	const pc = pieceOfBone.get(bone);
	if (!pc) throw new Error(`hull: no piece on bone ${bone}`);
	const at = pc.at;
	const keep = new Set<number>();
	const count = dense ? SUP_K : K;
	const dirs = dense ? SUP_DIRS : DIRS;
	for (let k = 0; k < count; k++) {
		let best = -Infinity;
		let bi = 0;
		const dx = dirs[k * 3];
		const dy = dirs[k * 3 + 1];
		const dz = dirs[k * 3 + 2];
		for (let i = 0; i < at.length; i += 3) {
			const d = dx * at[i] + dy * at[i + 1] + dz * at[i + 2];
			if (d > best) {
				best = d;
				bi = i;
			}
		}
		keep.add(bi);
	}
	s = Float64Array.from([...keep].flatMap((i) => [at[i], at[i + 1], at[i + 2]]));
	supportOfBone.set(key, s);
	return s;
}

/**
 * An ε-cover of a bone's drawn mesh vertices: starts from `boneSupport(bone)` (every extreme convex-hull vertex) and
 * greedily adds the farthest uncovered vertex until every vertex on the mesh — including non-convex recesses such as
 * the fox's snout-to-cheek saddle — lies within `eps` metres of a sample point. Cached once per (bone, eps).
 */
export function boneCover(bone: number, eps = 0.016): Float64Array {
	const key = bone + 4096 + Math.round(eps * 1000) * 65536;
	let s = supportOfBone.get(key);
	if (s) return s;
	const base = boneSupport(bone, false);
	const pc = pieceOfBone.get(bone)!;
	const at = pc.at;
	const nv = at.length / 3;
	const minD2 = new Float64Array(nv);
	minD2.fill(Infinity);
	const out: number[] = [];
	const addPt = (x: number, y: number, z: number) => {
		out.push(x, y, z);
		for (let v = 0; v < nv; v++) {
			const dx = at[v * 3] - x;
			const dy = at[v * 3 + 1] - y;
			const dz = at[v * 3 + 2] - z;
			const d2 = dx * dx + dy * dy + dz * dz;
			if (d2 < minD2[v]) minD2[v] = d2;
		}
	};
	for (let i = 0; i < base.length; i += 3) addPt(base[i], base[i + 1], base[i + 2]);
	const eps2 = eps * eps;
	while (out.length < 768) {
		let bestV = -1;
		let bestD2 = eps2;
		for (let v = 0; v < nv; v++) {
			if (minD2[v] > bestD2) {
				bestD2 = minD2[v];
				bestV = v;
			}
		}
		if (bestV < 0) break;
		addPt(at[bestV * 3], at[bestV * 3 + 1], at[bestV * 3 + 2]);
	}
	s = Float64Array.from(out);
	supportOfBone.set(key, s);
	return s;
}

/** Where a point of a bone's frame is in the world. */
const px = (m: M4, p: V3) => m[0] * p[0] + m[4] * p[1] + m[8] * p[2] + m[12];
const py = (m: M4, p: V3) => m[1] * p[0] + m[5] * p[1] + m[9] * p[2] + m[13];
const pz = (m: M4, p: V3) => m[2] * p[0] + m[6] * p[1] + m[10] * p[2] + m[14];
/** A bone's largest scale (rigid bones: 1). */
const most = (m: M4) => Math.sqrt(Math.max(m[0] * m[0] + m[1] * m[1] + m[2] * m[2], m[4] * m[4] + m[5] * m[5] + m[6] * m[6], m[8] * m[8] + m[9] * m[9] + m[10] * m[10]));

/** The closest points of segments p0-p1 and q0-q1: the parameters s, t along each and the squared distance. */
export function segSeg(ax: number, ay: number, az: number, bx: number, by: number, bz: number, cx: number, cy: number, cz: number, dx: number, dy: number, dz: number, out: Float64Array): number {
	const ux = bx - ax, uy = by - ay, uz = bz - az;
	const vx = dx - cx, vy = dy - cy, vz = dz - cz;
	const wx = ax - cx, wy = ay - cy, wz = az - cz;
	const a = ux * ux + uy * uy + uz * uz;
	const e = vx * vx + vy * vy + vz * vz;
	const f = vx * wx + vy * wy + vz * wz;
	let s = 0;
	let t = 0;
	if (a <= 1e-12 && e <= 1e-12) {
		s = t = 0;
	} else if (a <= 1e-12) {
		t = Math.min(1, Math.max(0, f / e));
	} else {
		const c = ux * wx + uy * wy + uz * wz;
		if (e <= 1e-12) {
			s = Math.min(1, Math.max(0, -c / a));
		} else {
			const b = ux * vx + uy * vy + uz * vz;
			const den = a * e - b * b;
			s = den > 1e-12 ? Math.min(1, Math.max(0, (b * f - c * e) / den)) : 0;
			t = (b * s + f) / e;
			if (t < 0) {
				t = 0;
				s = Math.min(1, Math.max(0, -c / a));
			} else if (t > 1) {
				t = 1;
				s = Math.min(1, Math.max(0, (b - c) / a));
			}
		}
	}
	const qx = ax + ux * s - (cx + vx * t);
	const qy = ay + uy * s - (cy + vy * t);
	const qz = az + uz * s - (cz + vz * t);
	out[0] = s;
	out[1] = t;
	return qx * qx + qy * qy + qz * qz;
}

const PHI = (Math.sqrt(5) - 1) / 2;
/** How far a raised place's top goes past where a body's middle may be on it (world.ts `Surface.at`, a few cm in from its edge): its edge. */
const OVERHANG = 0.05;

/** A touch between two capsules, or a capsule and a solid or the ground: `depth` > 0 is how far one is into the other. */
export type Contact = { i: number; j: number; solid: Solid | null; depth: number; p: V3; n: V3 };

/** A node of the world's tree of boxes: a leaf holds one solid. */
type Node = { lo: V3; hi: V3; kids: [Node, Node] | null; s: Solid | null };
/** Cached world-space AABB `[lo0, lo1, lo2, hi0, hi1, hi2]` per `Solid` (module-level WeakMap: computed once per solid, invisible to `state.ts`). */
const SOLID_BOX = new WeakMap<Solid, Float64Array>();
function solidBox(s: Solid): Float64Array {
	let b = SOLID_BOX.get(s);
	if (b) return b;
	const e = s.r !== undefined ? s.r : Math.abs(Math.cos(s.yaw)) * s.hx + Math.abs(Math.sin(s.yaw)) * s.hz;
	const f = s.r !== undefined ? s.r : Math.abs(Math.sin(s.yaw)) * s.hx + Math.abs(Math.cos(s.yaw)) * s.hz;
	b = new Float64Array([s.x - e, -1e3, s.z - f, s.x + e, s.h, s.z + f]);
	SOLID_BOX.set(s, b);
	return b;
}
function boxOf(s: Solid): { lo: V3; hi: V3 } {
	const b = solidBox(s);
	return { lo: [b[0], b[1], b[2]], hi: [b[3], b[4], b[5]] };
}
// Reusable scratch buffers for `Hull` queries (single-threaded, non-reentrant; kept at module scope so `state.ts` does not serialize them).
const HULL_HITS: Solid[] = [];
const CLR_WAY = new Float64Array(4);
let lastSolidK = 0;

/** Bitmask of obstacle layers evaluated by `Hull.clearance` and `Hull.clearancePush`. */
export const CLEAR = {
	GROUND: 1 << 0,
	SOLIDS: 1 << 1,
	WORKS: 1 << 2,
	ROBOT_SELF: 1 << 3,
	FOX_SELF: 1 << 4,
	OTHER_ACTOR: 1 << 5,
} as const;

/** Caller-populated context for `Hull.clearance` / `Hull.clearancePush`. Never stored on `Sim` (`state.ts` ignores module globals). */
export type ClearCtx = {
	solids: readonly Solid[];
	hullSolids: boolean;
	works: readonly Ball[];
	robotBody: M4 | null;
	robotHead: M4 | null;
	robotOthers: readonly Ball[];
	foxSelf: readonly Ball[];
	otherWho: number;
	otherPad: number;
	otherGrow: Float64Array | null;
	otherOff: readonly boolean[] | null;
	otherMost: number;
	otherBalls: readonly Ball[];
	floorAt: ((x: number, y: number, z: number, r: number) => number | null) | null;
};

/** Reusable module-level zero-alloc clearance context. */
export const CLEAR_CTX: ClearCtx = {
	solids: [],
	hullSolids: true,
	works: [],
	robotBody: null,
	robotHead: null,
	robotOthers: [],
	foxSelf: [],
	otherWho: -1,
	otherPad: 0,
	otherGrow: null,
	otherOff: null,
	otherMost: 0,
	otherBalls: [],
	floorAt: null,
};

/** Resets all fields of a `ClearCtx` in place (zero allocation). */
export function resetClearCtx(ctx: ClearCtx = CLEAR_CTX): ClearCtx {
	ctx.solids = EMPTY_SOLIDS;
	ctx.hullSolids = true;
	ctx.works = EMPTY_BALLS;
	ctx.robotBody = null;
	ctx.robotHead = null;
	ctx.robotOthers = EMPTY_BALLS;
	ctx.foxSelf = EMPTY_BALLS;
	ctx.otherWho = -1;
	ctx.otherPad = 0;
	ctx.otherGrow = null;
	ctx.otherOff = null;
	ctx.otherMost = 0;
	ctx.otherBalls = EMPTY_BALLS;
	ctx.floorAt = null;
	return ctx;
}
const EMPTY_SOLIDS: readonly Solid[] = [];
const EMPTY_BALLS: readonly Ball[] = [];
function walkSolidsNear(nd: Node, lo0: number, lo1: number, lo2: number, hi0: number, hi1: number, hi2: number, out: Solid[]): void {
	if (lo0 > nd.hi[0] || nd.lo[0] > hi0 || lo1 > nd.hi[1] || nd.lo[1] > hi1 || lo2 > nd.hi[2] || nd.lo[2] > hi2) return;
	if (nd.s) out.push(nd.s);
	else if (nd.kids) {
		walkSolidsNear(nd.kids[0], lo0, lo1, lo2, hi0, hi1, hi2, out);
		walkSolidsNear(nd.kids[1], lo0, lo1, lo2, hi0, hi1, hi2, out);
	}
}
function walkWorldBody(nd: Node, b0: number, b1: number, b2: number, b3: number, b5: number, gap: number, out: Solid[]): void {
	if (b0 - gap > nd.hi[0] || nd.lo[0] - gap > b3 || b1 - gap > nd.hi[1] || b2 - gap > nd.hi[2] || nd.lo[2] - gap > b5) return;
	if (nd.s) out.push(nd.s);
	else if (nd.kids) {
		walkWorldBody(nd.kids[0], b0, b1, b2, b3, b5, gap, out);
		walkWorldBody(nd.kids[1], b0, b1, b2, b3, b5, gap, out);
	}
}
function buildTree(ss: readonly Solid[]): Node | null {
	if (!ss.length) return null;
	if (ss.length === 1) return { ...boxOf(ss[0]), kids: null, s: ss[0] };
	const bs = ss.map(boxOf);
	const lo: V3 = [Infinity, Infinity, Infinity];
	const hi: V3 = [-Infinity, -Infinity, -Infinity];
	for (const b of bs)
		for (let k = 0; k < 3; k++) {
			lo[k] = Math.min(lo[k], b.lo[k]);
			hi[k] = Math.max(hi[k], b.hi[k]);
		}
	// (Split at the middle of the longer of x and z.)
	const k = hi[0] - lo[0] > hi[2] - lo[2] ? 0 : 2;
	const order = ss.map((s, i) => [s, (bs[i].lo[k] + bs[i].hi[k]) / 2] as const).sort((a, b) => a[1] - b[1]);
	const h = order.length >> 1;
	const a = buildTree(order.slice(0, h).map((o) => o[0])) as Node;
	const b = buildTree(order.slice(h).map((o) => o[0])) as Node;
	return { lo, hi, kids: [a, b], s: null };
}

/**
 * The bodies posed: every capsule in the world, its box, and each body's box. `pose(bones)` puts them where a frame's
 * bones have them; then `pairs`, `world` and `ground` give every touch deeper than `-gap` (so a solver can keep a gap).
 */
export class Hull {
	readonly caps: Cap[];
	readonly pieces: Piece[];
	readonly n: number;
	/** Each piece's solid in the world, as posed: `K` planes, [nx, ny, nz, d] each (inside where n.p <= d). */
	readonly planes: Float64Array;
	/** Each piece's box (its capsules'), as posed. */
	readonly pbox: Float64Array;
	/** Each piece's bone as posed, for its places (`samples`). */
	private readonly mats: (M4 | null)[];
	/** Each piece's balls as posed, [x, y, z, r] each: piece pi's from `ballAt[pi]` to `ballAt[pi + 1]`. */
	readonly balls: Float64Array;
	readonly ballAt: Int32Array;
	/** The ends and radius of each, in the world: [ax, ay, az, bx, by, bz, r] seven numbers a capsule. */
	readonly at: Float64Array;
	/** Each capsule's box: [lo x, lo y, lo z, hi x, hi y, hi z]. */
	readonly box: Float64Array;
	/** Each body's box, and whether it is posed (a body whose bones were not given is left out). */
	readonly bodyBox: Float64Array;
	readonly on: boolean[];
	private tree: Node | null = null;
	private solids: readonly Solid[] = [];
	/** The raised places to stand (world.ts `SURFACES` past the ground): where a body over them may be (`OVERHANG` past where a body's middle may), and their tops. */
	private raised: { at: Bounds; top: number }[] = [];
	/** The raised places each ground solid holds up (the machine its deck and roof, a drum its lid). */
	private readonly holds = new Map<Solid, { at: Bounds; top: number }[]>();
	/** Where each raised place's solids stand from (its top, less its plate): they are not there under it (a rail post on the deck, not down to the ground). */
	private readonly floors = new Map<Solid, number>();
	/** The ground's solids (the rest stand on a raised place). */
	private grounded = new Set<Solid>();
	private readonly tmp = new Float64Array(2);
	constructor(fit: HullFit = hullFit()) {
		this.caps = fit.caps;
		this.pieces = fit.pieces;
		this.n = this.caps.length;
		this.planes = new Float64Array(this.pieces.length * K * 4);
		this.planed = new Uint8Array(this.pieces.length);
		this.pbox = new Float64Array(this.pieces.length * 6);
		this.mats = this.pieces.map(() => null);
		this.ballAt = new Int32Array(this.pieces.length + 1);
		this.pieces.forEach((p, i) => (this.ballAt[i + 1] = this.ballAt[i] + p.balls.length / 4));
		this.balls = new Float64Array(this.ballAt[this.pieces.length] * 4);
		this.at = new Float64Array(this.n * 7);
		this.box = new Float64Array(this.n * 6);
		this.bodyBox = new Float64Array(HULL_WHO.length * 6);
		this.on = HULL_WHO.map(() => false);
	}
	/**
	 * The world's solids (body.ts `bodySolids`: each with its height) and its raised places to stand (world.ts
	 * `SURFACES`: the drum's lid, the catwalk's deck, the firebox's roof) with what stands on each, in a tree of boxes
	 * built once. A ground solid that holds a raised place up stands as a block to its height for those on the ground (the
	 * machine's to 5 m); up where the places are, it is what is under them (`solidAt`). Over a place and above its top
	 * (less `TOP_DEPTH`, its plate) a point is in no ground solid but on the place, where what is there is the place's
	 * own solids and its top is the floor (`floorAt`). So a body up on the roof stands on it, not 1.9 m into the
	 * machine, and is held to the stack, the steam chest and the pipes up there, and to the firebox's side under the roof.
	 */
	setWorld(solids: readonly Solid[], surfaces: readonly { at: Bounds; solids: readonly Solid[] }[] = SURFACES): this {
		this.raised = surfaces.slice(1).map((p, i) => ({ at: inset(p.at, -OVERHANG), top: topAt(i + 1, (p.at.x0 + p.at.x1) / 2, (p.at.z0 + p.at.z1) / 2) }));
		this.holds.clear();
		this.grounded = new Set(solids);
		for (const g of solids) {
			const held = this.raised.filter((r, i) => solidDist(g, (surfaces[i + 1].at.x0 + surfaces[i + 1].at.x1) / 2, (surfaces[i + 1].at.z0 + surfaces[i + 1].at.z1) / 2) < 0 && g.h >= r.top - TOP_DEPTH);
			if (held.length) this.holds.set(g, held);
		}
		this.floors.clear();
		surfaces.slice(1).forEach((p, i) => {
			for (const q of p.solids) this.floors.set(q, this.raised[i].top - TOP_DEPTH);
		});
		this.solids = [...solids, ...surfaces.slice(1).flatMap((p) => p.solids)];
		this.tree = buildTree(this.solids);
		return this;
	}
	/** The level (world.ts `SURFACES`) whose top is the floor under (x, y, z): the highest raised place it is over and not under (`TOP_DEPTH`), else 0, the ground. */
	levelAt(x: number, y: number, z: number): number {
		let top = -Infinity;
		let level = 0;
		const raised = this.raised;
		for (let i = 0; i < raised.length; i++) {
			const r = raised[i];
			if (r.top > top && y > r.top - TOP_DEPTH && within(r.at, x, z, 0)) {
				top = r.top;
				level = i + 1;
			}
		}
		return level;
	}
	/** The floor under (x, y, z): the top of its level (`levelAt`), or on the ground `groundAt`'s. */
	floorAt(groundAt: (x: number, z: number) => number, x: number, y: number, z: number): number {
		const l = this.levelAt(x, y, z);
		return l ? this.raised[l - 1].top : groundAt(x, z);
	}
	/**
	 * The signed distance from a point to solid `s`. A raised place's own solid stands on its top (`floors`). A ground solid is not there over a raised place above its plate
	 * (`levelAt`: the place's own solids are). One that holds places up (`holds`) is its block as the ground's walkers
	 * meet it up to under the lowest of them; above that it is what is under the places, a block under each down from
	 * its plate (the firebox under the roof), for the block's height is a stand-in for the ways round it.
	 */
	private solidAtXYZ(s: Solid, x: number, y: number, z: number): number {
		const from = this.floors.get(s);
		if (from !== undefined) return Math.max(solidDist3XYZ(s, x, y, z), from - y);
		if (this.grounded.has(s) && this.levelAt(x, y, z)) return 1;
		const h = this.holds.get(s);
		if (h) {
			let minTop = h[0].top;
			for (let i = 1; i < h.length; i++) if (h[i].top < minTop) minTop = h[i].top;
			if (y > minTop - TOP_DEPTH) {
				let d = Infinity;
				for (let i = 0; i < h.length; i++) {
					const r = h[i];
					const dx = Math.max(r.at.x0 - x, x - r.at.x1);
					const dz = Math.max(r.at.z0 - z, z - r.at.z1);
					const dy = y - (r.top - TOP_DEPTH);
					const out = Math.hypot(Math.max(dx, 0), Math.max(dy, 0), Math.max(dz, 0));
					d = Math.min(d, out > 0 ? out : Math.max(dx, dy, dz));
				}
				return d;
			}
		}
		return solidDist3XYZ(s, x, y, z);
	}
	/** Each capsule of the bodies named (all by default) put where `bones` has its bones. */
	pose(bones: readonly M4[], who: readonly number[] = [0, 1, 2, 3]): this {
		let mask = 0;
		const bb = this.bodyBox;
		for (let wi = 0; wi < who.length; wi++) {
			const w = who[wi];
			mask |= 1 << w;
			this.on[w] = true;
			const B = w * 6;
			bb[B] = Infinity;
			bb[B + 1] = Infinity;
			bb[B + 2] = Infinity;
			bb[B + 3] = -Infinity;
			bb[B + 4] = -Infinity;
			bb[B + 5] = -Infinity;
		}
		const A = this.at;
		const box = this.box;
		for (let i = 0; i < this.n; i++) {
			const c = this.caps[i];
			if (!(mask & (1 << c.who))) continue;
			const ma = bones[c.bone];
			const mb = bones[c.bone2];
			if (!ma || !mb) continue;
			const r = c.r * Math.max(most(ma), most(mb));
			const o = i * 7;
			const ax = px(ma, c.a);
			const ay = py(ma, c.a);
			const az = pz(ma, c.a);
			const bx = px(mb, c.b);
			const by = py(mb, c.b);
			const bz = pz(mb, c.b);
			A[o] = ax;
			A[o + 1] = ay;
			A[o + 2] = az;
			A[o + 3] = bx;
			A[o + 4] = by;
			A[o + 5] = bz;
			A[o + 6] = r;
			const q = i * 6;
			const B = c.who * 6;
			const x0 = (ax < bx ? ax : bx) - r;
			const y0 = (ay < by ? ay : by) - r;
			const z0 = (az < bz ? az : bz) - r;
			const x1 = (ax > bx ? ax : bx) + r;
			const y1 = (ay > by ? ay : by) + r;
			const z1 = (az > bz ? az : bz) + r;
			box[q] = x0;
			box[q + 1] = y0;
			box[q + 2] = z0;
			box[q + 3] = x1;
			box[q + 4] = y1;
			box[q + 5] = z1;
			if (x0 < bb[B]) bb[B] = x0;
			if (y0 < bb[B + 1]) bb[B + 1] = y0;
			if (z0 < bb[B + 2]) bb[B + 2] = z0;
			if (x1 > bb[B + 3]) bb[B + 3] = x1;
			if (y1 > bb[B + 4]) bb[B + 4] = y1;
			if (z1 > bb[B + 5]) bb[B + 5] = z1;
		}
		// Each piece's solid: a plane n.q <= d of the bone's frame is (M^-T n).p <= d + (M^-T n).t in the world.
		const W = this.balls;
		const pbox = this.pbox;
		for (let pi = 0; pi < this.pieces.length; pi++) {
			const pc = this.pieces[pi];
			if (!(mask & (1 << pc.who))) continue;
			const m = bones[pc.bone];
			this.mats[pi] = m ?? null;
			// (Its planes are posed when first asked for: most pieces are near nothing most steps.)
			this.planed[pi] = 0;
			if (!m) continue;
			const sc = most(m);
			const lb = pc.balls;
			const m0 = m[0], m1 = m[1], m2 = m[2], m4 = m[4], m5 = m[5], m6 = m[6], m8 = m[8], m9 = m[9], m10 = m[10], m12 = m[12], m13 = m[13], m14 = m[14];
			for (let k = 0, o = this.ballAt[pi] * 4; k < lb.length; k += 4, o += 4) {
				const lx = lb[k], ly = lb[k + 1], lz = lb[k + 2];
				W[o] = m0 * lx + m4 * ly + m8 * lz + m12;
				W[o + 1] = m1 * lx + m5 * ly + m9 * lz + m13;
				W[o + 2] = m2 * lx + m6 * ly + m10 * lz + m14;
				W[o + 3] = lb[k + 3] * sc;
			}
			const q = pi * 6;
			let px0 = Infinity, py0 = Infinity, pz0 = Infinity;
			let px1 = -Infinity, py1 = -Infinity, pz1 = -Infinity;
			const pcaps = pc.caps;
			for (let ci_ = 0; ci_ < pcaps.length; ci_++) {
				const c6 = pcaps[ci_] * 6;
				if (box[c6] < px0) px0 = box[c6];
				if (box[c6 + 1] < py0) py0 = box[c6 + 1];
				if (box[c6 + 2] < pz0) pz0 = box[c6 + 2];
				if (box[c6 + 3] > px1) px1 = box[c6 + 3];
				if (box[c6 + 4] > py1) py1 = box[c6 + 4];
				if (box[c6 + 5] > pz1) pz1 = box[c6 + 5];
			}
			pbox[q] = px0;
			pbox[q + 1] = py0;
			pbox[q + 2] = pz0;
			pbox[q + 3] = px1;
			pbox[q + 4] = py1;
			pbox[q + 5] = pz1;
		}
		return this;
	}
	/** Whether each piece's planes are posed for its bone as it is now. */
	private readonly planed: Uint8Array;
	/** Piece pi's planes put where its bone is. */
	private plane(pi: number): void {
		this.planed[pi] = 1;
		{
			const pc = this.pieces[pi];
			const m = this.mats[pi] as M4;
			// (The inverse of the bone's 3x3: its cofactors over its determinant; M^-T is the cofactor matrix over it.)
			const a = m[0], b = m[4], c = m[8], d = m[1], e = m[5], f = m[9], g = m[2], h = m[6], i = m[10];
			const A = e * i - f * h, B = -(d * i - f * g), C = d * h - e * g;
			const D = -(b * i - c * h), E = a * i - c * g, F = -(a * h - b * g);
			const G = b * f - c * e, H = -(a * f - c * d), I = a * e - b * d;
			const det = a * A + b * B + c * C;
			const o = pi * K * 4;
			for (let k = 0; k < K; k++) {
				const x = DIRS[k * 3], y = DIRS[k * 3 + 1], z = DIRS[k * 3 + 2];
				// (M^-T n: M^-1 is the cofactors' transpose over the determinant, so M^-T is the cofactors over it.)
				const nx = (A * x + B * y + C * z) / det;
				const ny = (D * x + E * y + F * z) / det;
				const nz = (G * x + H * y + I * z) / det;
				const l = Math.sqrt(nx * nx + ny * ny + nz * nz);
				this.planes[o + k * 4] = nx / l;
				this.planes[o + k * 4 + 1] = ny / l;
				this.planes[o + k * 4 + 2] = nz / l;
				this.planes[o + k * 4 + 3] = (pc.reach[k] + nx * m[12] + ny * m[13] + nz * m[14]) / l;
			}
		}
	}
	/** Scalar fast path for `solidRoom` (writes best plane index to `lastSolidK`, zero allocation). */
	private solidRoomD(pi: number, x: number, y: number, z: number): number {
		if (!this.planed[pi]) this.plane(pi);
		const P = this.planes;
		const o = pi * K * 4;
		let d = -Infinity;
		let best = 0;
		for (let k = 0; k < K; k++) {
			const v = P[o + k * 4] * x + P[o + k * 4 + 1] * y + P[o + k * 4 + 2] * z - P[o + k * 4 + 3];
			if (v > d) {
				d = v;
				best = k;
			}
		}
		lastSolidK = best;
		return d;
	}
	/** How far a point is outside piece pi's solid (the most of its planes: exact inside, at most the true distance outside), and the plane that says so. */
	solidRoom(pi: number, x: number, y: number, z: number): { d: number; k: number } {
		const d = this.solidRoomD(pi, x, y, z);
		return { d, k: lastSolidK };
	}
	/**
	 * The least room a ball of radius `r` at (x, y, z) has from body `who`: for each of its pieces near, the further
	 * out of its capsules and its solid (both hold the mesh: the mesh is at least that far), the least over pieces.
	 * Negative: that deep in. With the way out (unit) in `out` and the piece in `out[3]`. A solver keeps its limbs'
	 * balls out by this; a touch puts a hand at room 0 (on the fur, not in it).
	 */
	room(who: number, x: number, y: number, z: number, r: number, out: Float64Array | null = null, reach = 0.06, grow: Float64Array | null = null, off: readonly boolean[] | null = null, most = 0, clear = Infinity): number {
		let least = Infinity;
		const B = who * 6;
		const g = r + reach + most;
		if (!this.on[who] || x < this.bodyBox[B] - g || x > this.bodyBox[B + 3] + g || y < this.bodyBox[B + 1] - g || y > this.bodyBox[B + 4] + g || z < this.bodyBox[B + 2] - g || z > this.bodyBox[B + 5] + g) return least;
		const A = this.at;
		for (let pi = 0; pi < this.pieces.length; pi++) {
			if (this.pieces[pi].who !== who || !this.mats[pi] || off?.[pi]) continue;
			const q = pi * 6;
			if (x < this.pbox[q] - g || x > this.pbox[q + 3] + g || y < this.pbox[q + 1] - g || y > this.pbox[q + 4] + g || z < this.pbox[q + 2] - g || z > this.pbox[q + 5] + g) continue;
			// (Each bound holds the mesh, so the mesh is at least as far as the furthest of them: cheapest first, and the
			// rest not looked at once one already puts the piece further than `clear` or than a nearer piece.)
			const gp = r + (grow ? grow[pi] : 0);
			const enough = Math.min(clear, least);
			// Its balls: the distance to the nearest's surface.
			let bd = Infinity;
			let bn0 = 0, bn1 = 1, bn2 = 0;
			const W = this.balls;
			for (let o = this.ballAt[pi] * 4; o < this.ballAt[pi + 1] * 4; o += 4) {
				const wx = x - W[o], wy = y - W[o + 1], wz = z - W[o + 2];
				const l = Math.sqrt(wx * wx + wy * wy + wz * wz);
				const d = l - W[o + 3];
				if (d < bd) {
					bd = d;
					if (l > 1e-9) {
						bn0 = wx / l;
						bn1 = wy / l;
						bn2 = wz / l;
					}
				}
			}
			if (bd - gp >= enough) continue;
			// The capsules: the distance to the nearest's axis less its radius.
			let cd = Infinity;
			let cn0 = 0, cn1 = 1, cn2 = 0;
			for (const ci of this.pieces[pi].caps) {
				const o = ci * 7;
				const ux = A[o + 3] - A[o], uy = A[o + 4] - A[o + 1], uz = A[o + 5] - A[o + 2];
				const L = ux * ux + uy * uy + uz * uz;
				const t = L > 1e-12 ? Math.min(1, Math.max(0, ((x - A[o]) * ux + (y - A[o + 1]) * uy + (z - A[o + 2]) * uz) / L)) : 0;
				const wx = x - A[o] - ux * t, wy = y - A[o + 1] - uy * t, wz = z - A[o + 2] - uz * t;
				const l = Math.sqrt(wx * wx + wy * wy + wz * wz);
				const d = l - A[o + 6];
				if (d < cd) {
					cd = d;
					if (l > 1e-9) {
						cn0 = wx / l;
						cn1 = wy / l;
						cn2 = wz / l;
					}
				}
			}
			if (cd - gp >= enough) continue;
			const sd = this.solidRoomD(pi, x, y, z);
			const o = pi * K * 4 + lastSolidK * 4;
			// (Each holds the mesh, so the mesh is at least as far as the furthest of the three.)
			const far = Math.max(cd, sd, bd);
			const d = far - r - (grow ? grow[pi] : 0);
			if (d < least) {
				least = d;
				if (out) {
					if (far === sd) {
						out[0] = this.planes[o];
						out[1] = this.planes[o + 1];
						out[2] = this.planes[o + 2];
					} else if (far === bd) {
						out[0] = bn0;
						out[1] = bn1;
						out[2] = bn2;
					} else {
						out[0] = cn0;
						out[1] = cn1;
						out[2] = cn2;
					}
					out[3] = pi;
				}
			}
		}
		return least;
	}
	/**
	 * How far the meshes of two bodies are into each other, measured on the meshes themselves: every place on each
	 * piece of one (its vertices and its edges' points, posed) against the solids of the other's pieces whose boxes
	 * its piece's box meets, both ways. The deepest, which pieces, and where.
	 */
	meshDepth(u: number, v: number): { depth: number; a: number; b: number; p: V3 } {
		let best = { depth: -Infinity, a: -1, b: -1, p: [0, 0, 0] as V3 };
		const near = (i: number, j: number) => {
			const P = this.pbox;
			const a = i * 6;
			const b = j * 6;
			return P[a] <= P[b + 3] && P[b] <= P[a + 3] && P[a + 1] <= P[b + 4] && P[b + 1] <= P[a + 4] && P[a + 2] <= P[b + 5] && P[b + 2] <= P[a + 5];
		};
		for (let i = 0; i < this.pieces.length; i++) {
			const pa = this.pieces[i];
			const m = this.mats[i];
			if ((pa.who !== u && pa.who !== v) || !m) continue;
			const other = pa.who === u ? v : u;
			for (let j = 0; j < this.pieces.length; j++) {
				if (this.pieces[j].who !== other || !this.mats[j] || !near(i, j)) continue;
				const at = pa.at;
				for (let s = 0; s < at.length; s += 3) {
					const x = m[0] * at[s] + m[4] * at[s + 1] + m[8] * at[s + 2] + m[12];
					const y = m[1] * at[s] + m[5] * at[s + 1] + m[9] * at[s + 2] + m[13];
					const z = m[2] * at[s] + m[6] * at[s + 1] + m[10] * at[s + 2] + m[14];
					const d = this.depthIn(j, x, y, z);
					if (d > best.depth) best = { depth: d, a: i, b: j, p: [x, y, z] };
				}
			}
		}
		return best;
	}
	/**
	 * How deep (x, y, z) is in piece j's mesh, at most: each of its three bounds holds the mesh, so a place is no
	 * deeper in the mesh than in the least deep of them (its k-DOP, the union of its balls, the union of its
	 * capsules; negative: outside one of them by so much). A k-DOP is convex, and a head's muzzle and cheek leave
	 * room in theirs that the balls do not. A piece not there (the squirrel away) holds nothing.
	 */
	depthIn(j: number, x: number, y: number, z: number): number {
		if (!this.mats[j]) return -Infinity;
		let d = -this.solidRoomD(j, x, y, z);
		let bd = -Infinity;
		const W = this.balls;
		for (let o = this.ballAt[j] * 4; o < this.ballAt[j + 1] * 4; o += 4) {
			const wx = x - W[o], wy = y - W[o + 1], wz = z - W[o + 2];
			bd = Math.max(bd, W[o + 3] - Math.sqrt(wx * wx + wy * wy + wz * wz));
		}
		d = Math.min(d, bd);
		let cd = -Infinity;
		const A = this.at;
		for (const ci of this.pieces[j].caps) {
			const o = ci * 7;
			const ux = A[o + 3] - A[o], uy = A[o + 4] - A[o + 1], uz = A[o + 5] - A[o + 2];
			const L = ux * ux + uy * uy + uz * uz;
			const t = L > 1e-12 ? Math.min(1, Math.max(0, ((x - A[o]) * ux + (y - A[o + 1]) * uy + (z - A[o + 2]) * uz) / L)) : 0;
			const wx = x - A[o] - ux * t, wy = y - A[o + 1] - uy * t, wz = z - A[o + 2] - uz * t;
			cd = Math.max(cd, A[o + 6] - Math.sqrt(wx * wx + wy * wy + wz * wz));
		}
		return Math.min(d, cd);
	}
	/** The deepest any place on the named bodies' meshes is under the ground (`groundAt`), for the pieces `which` names. */
	meshGround(groundAt: (x: number, z: number) => number, which: (pi: number) => boolean): { depth: number; a: number; p: V3 } {
		let best = { depth: -Infinity, a: -1, p: [0, 0, 0] as V3 };
		for (let i = 0; i < this.pieces.length; i++) {
			const m = this.mats[i];
			if (!m || !this.on[this.pieces[i].who] || !which(i)) continue;
			// (Only a piece whose box reaches down near the ground.)
			if (this.pbox[i * 6 + 1] > this.floorAt(groundAt, this.pbox[i * 6], this.pbox[i * 6 + 1], this.pbox[i * 6 + 2]) + 0.4) continue;
			const at = this.pieces[i].at;
			for (let s = 0; s < at.length; s += 3) {
				const x = m[0] * at[s] + m[4] * at[s + 1] + m[8] * at[s + 2] + m[12];
				const y = m[1] * at[s] + m[5] * at[s + 1] + m[9] * at[s + 2] + m[13];
				const z = m[2] * at[s] + m[6] * at[s + 1] + m[10] * at[s + 2] + m[14];
				const d = this.floorAt(groundAt, x, y, z) - y;
				if (d > best.depth) best = { depth: d, a: i, p: [x, y, z] };
			}
		}
		return best;
	}
	/**
	 * A perch on a bone's mesh as drawn this step: the top of its surface under a foot at (x, z) (the highest place of
	 * the mesh within `r` of it, across), or with no (x, z) the highest place on the bone: where a bird's feet stand on
	 * the robot's hand, its open palm or its aerial, on it and not in it. Null if the bone is not posed (or nothing of it
	 * is under the foot). Birds take their feet to `at` and their weight onto it (birds.ts, behave.ts).
	 */
	perch(bone: number, x?: number, z?: number, r = 0.012): { at: V3; up: V3 } | null {
		const pi = this.pieces.findIndex((p) => p.bone === bone);
		const m = pi < 0 ? null : this.mats[pi];
		if (!m || !this.on[this.pieces[pi].who]) return null;
		const at = this.pieces[pi].at;
		let best: V3 | null = null;
		for (let s = 0; s < at.length; s += 3) {
			const px = m[0] * at[s] + m[4] * at[s + 1] + m[8] * at[s + 2] + m[12];
			const py = m[1] * at[s] + m[5] * at[s + 1] + m[9] * at[s + 2] + m[13];
			const pz = m[2] * at[s] + m[6] * at[s + 1] + m[10] * at[s + 2] + m[14];
			if (x !== undefined && z !== undefined && (px - x) ** 2 + (pz - z) ** 2 > r * r) continue;
			if (!best || py > best[1]) best = [px, py, pz];
		}
		if (!best) return null;
		// (Which way is up off it there: the way out of its solid at the place, for a bird to stand square on.)
		const s = this.solidRoom(pi, best[0], best[1] + 0.001, best[2]);
		const o = pi * K * 4 + s.k * 4;
		const n: V3 = [this.planes[o], this.planes[o + 1], this.planes[o + 2]];
		return { at: best, up: n[1] > 0.3 ? n : [0, 1, 0] };
	}
	/** The deepest any place on piece pi's mesh is in solid s. */
	meshInSolid(pi: number, s: Solid): { depth: number; p: V3 } {
		const m = this.mats[pi];
		let bestDepth = -Infinity;
		let bx = 0, by = 0, bz = 0;
		if (!m) return { depth: bestDepth, p: [0, 0, 0] };
		const at = this.pieces[pi].at;
		const m0 = m[0], m1 = m[1], m2 = m[2], m4 = m[4], m5 = m[5], m6 = m[6], m8 = m[8], m9 = m[9], m10 = m[10], m12 = m[12], m13 = m[13], m14 = m[14];
		for (let k = 0; k < at.length; k += 3) {
			const ax = at[k], ay = at[k + 1], az = at[k + 2];
			const x = m0 * ax + m4 * ay + m8 * az + m12;
			const y = m1 * ax + m5 * ay + m9 * az + m13;
			const z = m2 * ax + m6 * ay + m10 * az + m14;
			const d = -this.solidAtXYZ(s, x, y, z);
			if (d > bestDepth) {
				bestDepth = d;
				bx = x;
				by = y;
				bz = z;
			}
		}
		return { depth: bestDepth, p: [bx, by, bz] };
	}
	/**
	 * Body `who` as a thing a solver keeps a part out of (body.ts `Room`): its mesh as posed last, each piece grown by
	 * `pad(bone)` metres (for how far it may have moved since), less the pieces `skip` names.
	 */
	body(who: number, pad: (bone: number) => number = () => 0, skip: (bone: number) => boolean = () => false): Room {
		const grow = new Float64Array(this.pieces.length);
		const off = this.pieces.map((p) => p.who !== who || skip(p.bone));
		this.pieces.forEach((p, i) => (grow[i] = pad(p.bone)));
		const most = Math.max(0, ...grow);
		return {
			// (A solver asks only how far in a part is: anything clear is told no more than that.)
			room: (x, y, z, r, out) => this.room(who, x, y, z, r, out, 0.06, grow, off, most, 0),
		};
	}
	/** Which piece holds capsule i (a seam's: its first bone's). */
	pieceOf(i: number): number {
		const c = this.caps[i];
		return this.pieces.findIndex((p) => p.bone === c.bone);
	}
	/** Whether two boxes (offsets into `a` and `b`) come within `gap` of each other. */
	private static near(a: Float64Array, i: number, b: Float64Array, j: number, gap: number): boolean {
		return a[i] - gap <= b[j + 3] && b[j] - gap <= a[i + 3] && a[i + 1] - gap <= b[j + 4] && b[j + 1] - gap <= a[i + 4] && a[i + 2] - gap <= b[j + 5] && b[j + 2] - gap <= a[i + 5];
	}
	/** How far capsules i and j are into each other (negative: the gap between them), with the place and the way out for i. */
	capCap(i: number, j: number): Contact {
		const A = this.at;
		const o = i * 7;
		const q = j * 7;
		const d2 = segSeg(A[o], A[o + 1], A[o + 2], A[o + 3], A[o + 4], A[o + 5], A[q], A[q + 1], A[q + 2], A[q + 3], A[q + 4], A[q + 5], this.tmp);
		const s = this.tmp[0];
		const t = this.tmp[1];
		const p: V3 = [A[o] + (A[o + 3] - A[o]) * s, A[o + 1] + (A[o + 4] - A[o + 1]) * s, A[o + 2] + (A[o + 5] - A[o + 2]) * s];
		const w: V3 = [A[q] + (A[q + 3] - A[q]) * t, A[q + 1] + (A[q + 4] - A[q + 1]) * t, A[q + 2] + (A[q + 5] - A[q + 2]) * t];
		const d = Math.sqrt(d2);
		const n: V3 = d > 1e-9 ? [(p[0] - w[0]) / d, (p[1] - w[1]) / d, (p[2] - w[2]) / d] : [0, 1, 0];
		return { i, j, solid: null, depth: A[o + 6] + A[q + 6] - d, p, n };
	}
	/** Every pair of capsules of two different bodies deeper into each other than `-gap`. */
	pairs(gap = 0, out: Contact[] = []): Contact[] {
		const W = HULL_WHO.length;
		for (let u = 0; u < W; u++)
			for (let v = u + 1; v < W; v++) {
				if (!this.on[u] || !this.on[v] || !Hull.near(this.bodyBox, u * 6, this.bodyBox, v * 6, gap)) continue;
				for (let i = 0; i < this.n; i++) {
					if (this.caps[i].who !== u || !Hull.near(this.box, i * 6, this.bodyBox, v * 6, gap)) continue;
					for (let j = 0; j < this.n; j++) {
						if (this.caps[j].who !== v || !Hull.near(this.box, i * 6, this.box, j * 6, gap)) continue;
						const c = this.capCap(i, j);
						if (c.depth > -gap) out.push(c);
					}
				}
			}
		return out;
	}
	/** How far capsule i is into solid s (negative: the gap), the deepest place along it and the way out. */
	capSolid(i: number, s: Solid): Contact {
		const A = this.at;
		const o = i * 7;
		const ax = A[o], ay = A[o + 1], az = A[o + 2];
		const dx = A[o + 3] - ax, dy = A[o + 4] - ay, dz = A[o + 5] - az;
		const f = (t: number) => this.solidAtXYZ(s, ax + dx * t, ay + dy * t, az + dz * t);
		// (The signed distance of a convex thing is convex along a line: golden section finds its least.)
		let lo = 0;
		let hi = 1;
		let x1 = hi - PHI * (hi - lo);
		let x2 = lo + PHI * (hi - lo);
		let f1 = f(x1);
		let f2 = f(x2);
		for (let it = 0; it < 22; it++) {
			if (f1 <= f2) {
				hi = x2;
				x2 = x1;
				f2 = f1;
				x1 = hi - PHI * (hi - lo);
				f1 = f(x1);
			} else {
				lo = x1;
				x1 = x2;
				f1 = f2;
				x2 = lo + PHI * (hi - lo);
				f2 = f(x2);
			}
		}
		let t = (lo + hi) / 2;
		let d = f(t);
		const e0 = f(0);
		const e1 = f(1);
		if (e0 < d) {
			t = 0;
			d = e0;
		}
		if (e1 < d) {
			t = 1;
			d = e1;
		}
		const px0 = ax + dx * t;
		const py0 = ay + dy * t;
		const pz0 = az + dz * t;
		const E = 1e-3;
		const gx = this.solidAtXYZ(s, px0 + E, py0, pz0) - this.solidAtXYZ(s, px0 - E, py0, pz0);
		const gy = this.solidAtXYZ(s, px0, py0 + E, pz0) - this.solidAtXYZ(s, px0, py0 - E, pz0);
		const gz = this.solidAtXYZ(s, px0, py0, pz0 + E) - this.solidAtXYZ(s, px0, py0, pz0 - E);
		const l = Math.hypot(gx, gy, gz) || 1;
		return { i, j: -1, solid: s, depth: A[o + 6] - d, p: [px0, py0, pz0], n: [gx / l, gy / l, gz / l] };
	}
	/** Every capsule of the posed bodies deeper into a world solid than `-gap` (the tree of boxes first, then each capsule's box). */
	world(gap = 0, out: Contact[] = [], skip?: (i: number, s: Solid) => boolean): Contact[] {
		const tree = this.tree;
		if (!tree) return out;
		const bb = this.bodyBox;
		const box = this.box;
		for (let w = 0; w < HULL_WHO.length; w++) {
			if (!this.on[w]) continue;
			HULL_HITS.length = 0;
			const B = w * 6;
			walkWorldBody(tree, bb[B], bb[B + 1], bb[B + 2], bb[B + 3], bb[B + 5], gap, HULL_HITS);
			for (let hi = 0; hi < HULL_HITS.length; hi++) {
				const s = HULL_HITS[hi];
				const b = solidBox(s);
				const blo0 = b[0] - gap, blo2 = b[2] - gap, bhi0 = b[3] + gap, bhi1 = b[4] + gap, bhi2 = b[5] + gap;
				for (let i = 0; i < this.n; i++) {
					if (this.caps[i].who !== w) continue;
					const q = i * 6;
					if (box[q] > bhi0 || blo0 > box[q + 3] || box[q + 1] > bhi1 || box[q + 2] > bhi2 || blo2 > box[q + 5]) continue;
					if (skip?.(i, s)) continue;
					const c = this.capSolid(i, s);
					if (c.depth > -gap) out.push(c);
				}
			}
		}
		return out;
	}
	/** Every capsule of the posed bodies that `which` names, deeper into the ground (`groundAt`) than `-gap`: sampled every 2 cm along it. */
	ground(groundAt: (x: number, z: number) => number, which: (i: number) => boolean, gap = 0, out: Contact[] = []): Contact[] {
		const A = this.at;
		for (let i = 0; i < this.n; i++) {
			if (!this.on[this.caps[i].who] || !which(i)) continue;
			const o = i * 7;
			const L = Math.hypot(A[o + 3] - A[o], A[o + 4] - A[o + 1], A[o + 5] - A[o + 2]);
			const k = Math.max(1, Math.ceil(L / 0.02));
			let worst = -Infinity;
			let at: V3 = [0, 0, 0];
			for (let s = 0; s <= k; s++) {
				const t = s / k;
				const x = A[o] + (A[o + 3] - A[o]) * t;
				const y = A[o + 1] + (A[o + 4] - A[o + 1]) * t;
				const z = A[o + 2] + (A[o + 5] - A[o + 2]) * t;
				const d = A[o + 6] - (y - this.floorAt(groundAt, x, y, z));
				if (d > worst) {
					worst = d;
					at = [x, y, z];
				}
			}
			if (worst > -gap) out.push({ i, j: -1, solid: null, depth: worst, p: at, n: [0, 1, 0] });
		}
		return out;
	}
	/** Capsule i's name: who and which part. */
	name(i: number): string {
		const c = this.caps[i];
		return `${HULL_WHO[c.who]} ${c.part}`;
	}
	/** The world's solids whose boxes meet the box `lo`..`hi` (the tree of boxes): all a limb that stays in that box can meet. */
	solidsNear(lo: V3, hi: V3, out: Solid[] = []): Solid[] {
		if (this.tree) walkSolidsNear(this.tree, lo[0], lo[1], lo[2], hi[0], hi[1], hi[2], out);
		return out;
	}
	/**
	 * Whether a ball of radius `r` at `p` is surely clear of each of `among` and of every raised place's plate: its box
	 * meets none of their boxes (the boxes `solidsNear` picks solids by, with the blocks under the places a solid holds
	 * up, and each plate's footprint from its top down `TOP_DEPTH`). True means `ballOut` of any ball inside it is null; false only that it may not be: a solver tests
	 * a bone's few places in one go by it, and each place by `ballOut` only where it is false.
	 */
	ballClear(p: V3, r: number, among: readonly Solid[]): boolean {
		const px0 = p[0], py0 = p[1], pz0 = p[2];
		const xHi = px0 + r, xLo = px0 - r, yHi = py0 + r, yLo = py0 - r, zHi = pz0 + r, zLo = pz0 - r;
		for (let i = 0; i < among.length; i++) {
			const s = among[i];
			const b = solidBox(s);
			if (xHi > b[0] && xLo < b[3] && yHi > b[1] && yLo < b[4] && zHi > b[2] && zLo < b[5]) return false;
			// (Above its lowest place's plate it is a block under each of its places: `solidAtXYZ`.)
			const h = this.holds.get(s);
			if (h) {
				for (let j = 0; j < h.length; j++) {
					const { at, top } = h[j];
					if (xHi > at.x0 && xLo < at.x1 && yHi > -1e3 && yLo < top && zHi > at.z0 && zLo < at.z1) return false;
				}
			}
		}
		const raised = this.raised;
		for (let i = 0; i < raised.length; i++) {
			const { at, top } = raised[i];
			if (xHi > at.x0 && xLo < at.x1 && yHi > top - TOP_DEPTH && yLo < top && zHi > at.z0 && zLo < at.z1) return false;
		}
		return true;
	}
	/**
	 * The way out of the world's solids for a ball of radius `r` at `p`, as the check measures a mesh in them
	 * (`solidAtXYZ`, the same world): each of `among` (`solidsNear`) it is within `r` of pushes it out along that
	 * solid's distance's gradient, by what it lacks, one after another from where the last left it; then each raised
	 * place's plate (`plateAtXYZ`), which a mesh under its top is measured into (`meshGround`). Null: clear of all.
	 * What a solver keeps a limb out of the world by (behave.ts `Fox.fitTail`), so that the solver and the check are
	 * one world.
	 */
	ballOut(p: V3, r: number, among: readonly Solid[]): V3 | null {
		let qx = p[0], qy = p[1], qz = p[2];
		let hit = false;
		const E = 1e-3;
		for (let i = 0; i < among.length; i++) {
			const s = among[i];
			const d = this.solidAtXYZ(s, qx, qy, qz);
			if (d >= r) continue;
			const gx = this.solidAtXYZ(s, qx + E, qy, qz) - this.solidAtXYZ(s, qx - E, qy, qz);
			const gy = this.solidAtXYZ(s, qx, qy + E, qz) - this.solidAtXYZ(s, qx, qy - E, qz);
			const gz = this.solidAtXYZ(s, qx, qy, qz + E) - this.solidAtXYZ(s, qx, qy, qz - E);
			const l = Math.hypot(gx, gy, gz);
			if (l < 1e-9) continue;
			const k = (r - d) / l;
			qx += gx * k;
			qy += gy * k;
			qz += gz * k;
			hit = true;
		}
		const raised = this.raised;
		for (let i = 0; i < raised.length; i++) {
			const d = this.plateAtXYZ(i, qx, qy, qz);
			if (d >= r) continue;
			const gx = this.plateAtXYZ(i, qx + E, qy, qz) - this.plateAtXYZ(i, qx - E, qy, qz);
			const gy = this.plateAtXYZ(i, qx, qy + E, qz) - this.plateAtXYZ(i, qx, qy - E, qz);
			const gz = this.plateAtXYZ(i, qx, qy, qz + E) - this.plateAtXYZ(i, qx, qy, qz - E);
			const l = Math.hypot(gx, gy, gz);
			if (l < 1e-9) continue;
			const k = (r - d) / l;
			qx += gx * k;
			qy += gy * k;
			qz += gz * k;
			hit = true;
		}
		return hit ? [qx - p[0], qy - p[1], qz - p[2]] : null;
	}
	/**
	 * The signed distance from a point to raised place i's plate as `levelAt` has it: its footprint out to its overhang
	 * (less what is cut out of it), from its top down `TOP_DEPTH`. Negative inside.
	 */
	private plateAtXYZ(i: number, px0: number, py0: number, pz0: number): number {
		const { at, top } = this.raised[i];
		const dx0 = Math.max(at.x0 - px0, px0 - at.x1);
		const dz0 = Math.max(at.z0 - pz0, pz0 - at.z1);
		let h = dx0 > 0 || dz0 > 0 ? Math.hypot(Math.max(dx0, 0), Math.max(dz0, 0)) : Math.max(dx0, dz0);
		const outs = at.out;
		if (outs) {
			for (let j = 0; j < outs.length; j++) {
				const o = outs[j];
				const odx = Math.max(o.x0 - px0, px0 - o.x1);
				const odz = Math.max(o.z0 - pz0, pz0 - o.z1);
				const oh = odx > 0 || odz > 0 ? Math.hypot(Math.max(odx, 0), Math.max(odz, 0)) : Math.max(odx, odz);
				if (-oh > h) h = -oh;
			}
		}
		const dy = Math.max(top - TOP_DEPTH - py0, py0 - top);
		return h > 0 || dy > 0 ? Math.hypot(Math.max(h, 0), Math.max(dy, 0)) : Math.max(h, dy);
	}
	/**
	 * Unified signed clearance for a ball of radius `r` at `(x, y, z)` against all obstacle layers selected by `mask`
	 * (`CLEAR.*`), reading obstacle state from `ctx` with zero heap allocations. Positive = clear by that many metres;
	 * negative = penetrated. When `outGrad` is provided, writes the outward unit gradient `[gx, gy, gz]` of the active
	 * minimum-clearance obstacle.
	 */
	clearance(x: number, y: number, z: number, r: number, mask: number, ctx: ClearCtx = CLEAR_CTX, outGrad: Float64Array | null = null): number {
		let least = Infinity;
		let gx = 0, gy = 1, gz = 0;
		const E = 1e-3;
		if (mask & CLEAR.GROUND) {
			const fl = ctx.floorAt ? ctx.floorAt(x, y, z, r) : this.levelAt(x, y, z) ? null : floorUnder(x, z, r);
			if (fl !== null) {
				const d = y - fl;
				if (d < least) {
					least = d;
					gx = 0;
					gy = 1;
					gz = 0;
				}
			}
		}
		if (mask & CLEAR.SOLIDS) {
			const solids = ctx.solids;
			if (ctx.hullSolids) {
				for (let i = 0; i < solids.length; i++) {
					const s = solids[i];
					const d = this.solidAtXYZ(s, x, y, z) - r;
					if (d < least) {
						least = d;
						if (outGrad) {
							const dx = this.solidAtXYZ(s, x + E, y, z) - this.solidAtXYZ(s, x - E, y, z);
							const dy = this.solidAtXYZ(s, x, y + E, z) - this.solidAtXYZ(s, x, y - E, z);
							const dz = this.solidAtXYZ(s, x, y, z + E) - this.solidAtXYZ(s, x, y, z - E);
							const l = Math.hypot(dx, dy, dz) || 1;
							gx = dx / l;
							gy = dy / l;
							gz = dz / l;
						}
					}
				}
				const raised = this.raised;
				for (let i = 0; i < raised.length; i++) {
					const d = this.plateAtXYZ(i, x, y, z) - r;
					if (d < least) {
						least = d;
						if (outGrad) {
							const dx = this.plateAtXYZ(i, x + E, y, z) - this.plateAtXYZ(i, x - E, y, z);
							const dy = this.plateAtXYZ(i, x, y + E, z) - this.plateAtXYZ(i, x, y - E, z);
							const dz = this.plateAtXYZ(i, x, y, z + E) - this.plateAtXYZ(i, x, y, z - E);
							const l = Math.hypot(dx, dy, dz) || 1;
							gx = dx / l;
							gy = dy / l;
							gz = dz / l;
						}
					}
				}
			} else {
				for (let i = 0; i < solids.length; i++) {
					const s = solids[i];
					const d = solidDist3XYZ(s, x, y, z) - r;
					if (d < least) {
						least = d;
						if (outGrad) {
							const dx = solidDist3XYZ(s, x + E, y, z) - solidDist3XYZ(s, x - E, y, z);
							const dy = solidDist3XYZ(s, x, y + E, z) - solidDist3XYZ(s, x, y - E, z);
							const dz = solidDist3XYZ(s, x, y, z + E) - solidDist3XYZ(s, x, y, z - E);
							const l = Math.hypot(dx, dy, dz) || 1;
							gx = dx / l;
							gy = dy / l;
							gz = dz / l;
						}
					}
				}
			}
		}
		if (mask & CLEAR.WORKS) {
			const works = ctx.works;
			for (let i = 0; i < works.length; i++) {
				const b = works[i];
				const dx = x - b.p[0], dy = y - b.p[1], dz = z - b.p[2];
				const l = Math.hypot(dx, dy, dz);
				const d = l - b.r - r;
				if (d < least) {
					least = d;
					if (outGrad && l > 1e-9) {
						gx = dx / l;
						gy = dy / l;
						gz = dz / l;
					}
				}
			}
		}
		if (mask & CLEAR.ROBOT_SELF) {
			const body = ctx.robotBody;
			const head = ctx.robotHead;
			let lx = x, ly = y, lz = z;
			if (body) {
				const tx = x - body[12], ty = y - body[13], tz = z - body[14];
				lx = body[0] * tx + body[1] * ty + body[2] * tz;
				ly = body[4] * tx + body[5] * ty + body[6] * tz;
				lz = body[8] * tx + body[9] * ty + body[10] * tz;
			}
			const SE = 0.002;
			const db = barrelDistXYZ(lx, ly, lz) - r;
			if (db < least) {
				least = db;
				if (outGrad) {
					const dx = barrelDistXYZ(lx + SE, ly, lz) - barrelDistXYZ(lx - SE, ly, lz);
					const dy = barrelDistXYZ(lx, ly + SE, lz) - barrelDistXYZ(lx, ly - SE, lz);
					const dz = barrelDistXYZ(lx, ly, lz + SE) - barrelDistXYZ(lx, ly, lz - SE);
					const l = Math.hypot(dx, dy, dz) || 1;
					const nx = dx / l, ny = dy / l, nz = dz / l;
					if (body) {
						gx = body[0] * nx + body[4] * ny + body[8] * nz;
						gy = body[1] * nx + body[5] * ny + body[9] * nz;
						gz = body[2] * nx + body[6] * ny + body[10] * nz;
					} else {
						gx = nx;
						gy = ny;
						gz = nz;
					}
				}
			}
			if (head) {
				const hx = lx - head[12], hy = ly - head[13], hz = lz - head[14];
				const qx = head[0] * hx + head[1] * hy + head[2] * hz;
				const qy = head[4] * hx + head[5] * hy + head[6] * hz;
				const qz = head[8] * hx + head[9] * hy + head[10] * hz;
				const dh = headDistXYZ(qx, qy, qz) - r;
				if (dh < least) {
					least = dh;
					if (outGrad) {
						const dx = headDistXYZ(qx + SE, qy, qz) - headDistXYZ(qx - SE, qy, qz);
						const dy = headDistXYZ(qx, qy + SE, qz) - headDistXYZ(qx, qy - SE, qz);
						const dz = headDistXYZ(qx, qy, qz + SE) - headDistXYZ(qx, qy, qz - SE);
						const l = Math.hypot(dx, dy, dz) || 1;
						const bx = (head[0] * dx + head[4] * dy + head[8] * dz) / l;
						const by = (head[1] * dx + head[5] * dy + head[9] * dz) / l;
						const bz = (head[2] * dx + head[6] * dy + head[10] * dz) / l;
						if (body) {
							gx = body[0] * bx + body[4] * by + body[8] * bz;
							gy = body[1] * bx + body[5] * by + body[9] * bz;
							gz = body[2] * bx + body[6] * by + body[10] * bz;
						} else {
							gx = bx;
							gy = by;
							gz = bz;
						}
					}
				}
			}
			const others = ctx.robotOthers;
			for (let i = 0; i < others.length; i++) {
				const b = others[i];
				const dx = lx - b.p[0], dy = ly - b.p[1], dz = lz - b.p[2];
				const l = Math.hypot(dx, dy, dz);
				const d = l - b.r - r;
				if (d < least) {
					least = d;
					if (outGrad && l > 1e-9) {
						const nx = dx / l, ny = dy / l, nz = dz / l;
						if (body) {
							gx = body[0] * nx + body[4] * ny + body[8] * nz;
							gy = body[1] * nx + body[5] * ny + body[9] * nz;
							gz = body[2] * nx + body[6] * ny + body[10] * nz;
						} else {
							gx = nx;
							gy = ny;
							gz = nz;
						}
					}
				}
			}
		}
		if (mask & CLEAR.FOX_SELF) {
			const self = ctx.foxSelf;
			for (let i = 0; i < self.length; i++) {
				const b = self[i];
				const dx = x - b.p[0], dy = y - b.p[1], dz = z - b.p[2];
				const l = Math.hypot(dx, dy, dz);
				const d = l - b.r - r;
				if (d < least) {
					least = d;
					if (outGrad && l > 1e-9) {
						gx = dx / l;
						gy = dy / l;
						gz = dz / l;
					}
				}
			}
		}
		if (mask & CLEAR.OTHER_ACTOR) {
			if (ctx.otherWho >= 0 && this.on[ctx.otherWho]) {
				const d = this.room(ctx.otherWho, x, y, z, r + ctx.otherPad, outGrad ? CLR_WAY : null, 0.06, ctx.otherGrow, ctx.otherOff, ctx.otherMost, least);
				if (d < least) {
					least = d;
					if (outGrad) {
						gx = CLR_WAY[0];
						gy = CLR_WAY[1];
						gz = CLR_WAY[2];
					}
				}
			}
			const balls = ctx.otherBalls;
			for (let i = 0; i < balls.length; i++) {
				const b = balls[i];
				const dx = x - b.p[0], dy = y - b.p[1], dz = z - b.p[2];
				const l = Math.hypot(dx, dy, dz);
				const d = l - b.r - r;
				if (d < least) {
					least = d;
					if (outGrad && l > 1e-9) {
						gx = dx / l;
						gy = dy / l;
						gz = dz / l;
					}
				}
			}
		}
		if (outGrad) {
			outGrad[0] = gx;
			outGrad[1] = gy;
			outGrad[2] = gz;
		}
		return least;
	}
	/**
	 * Unified multi-layer push-out vector for a ball of radius `r` at `(x, y, z)` against `mask` (`CLEAR.*`).
	 * Sequentially projects out of all violated layers (solids, ground, works, other actor, self) into `outPush`
	 * (`[dx, dy, dz]`) with zero heap allocation. Returns `true` if any layer penetrated.
	 */
	clearancePush(x: number, y: number, z: number, r: number, mask: number, ctx: ClearCtx = CLEAR_CTX, outPush: Float64Array): boolean {
		let qx = x, qy = y, qz = z;
		let hit = false;
		const E = 1e-3;
		if (mask & CLEAR.SOLIDS) {
			const solids = ctx.solids;
			if (ctx.hullSolids) {
				for (let i = 0; i < solids.length; i++) {
					const s = solids[i];
					const d = this.solidAtXYZ(s, qx, qy, qz);
					if (d >= r) continue;
					const dx = this.solidAtXYZ(s, qx + E, qy, qz) - this.solidAtXYZ(s, qx - E, qy, qz);
					const dy = this.solidAtXYZ(s, qx, qy + E, qz) - this.solidAtXYZ(s, qx, qy - E, qz);
					const dz = this.solidAtXYZ(s, qx, qy, qz + E) - this.solidAtXYZ(s, qx, qy, qz - E);
					const l = Math.hypot(dx, dy, dz);
					if (l < 1e-9) continue;
					const k = (r - d) / l;
					qx += dx * k;
					qy += dy * k;
					qz += dz * k;
					hit = true;
				}
				const raised = this.raised;
				for (let i = 0; i < raised.length; i++) {
					const d = this.plateAtXYZ(i, qx, qy, qz);
					if (d >= r) continue;
					const dx = this.plateAtXYZ(i, qx + E, qy, qz) - this.plateAtXYZ(i, qx - E, qy, qz);
					const dy = this.plateAtXYZ(i, qx, qy + E, qz) - this.plateAtXYZ(i, qx, qy - E, qz);
					const dz = this.plateAtXYZ(i, qx, qy, qz + E) - this.plateAtXYZ(i, qx, qy, qz - E);
					const l = Math.hypot(dx, dy, dz);
					if (l < 1e-9) continue;
					const k = (r - d) / l;
					qx += dx * k;
					qy += dy * k;
					qz += dz * k;
					hit = true;
				}
			} else {
				for (let i = 0; i < solids.length; i++) {
					const s = solids[i];
					const d = solidDist(s, qx, qz);
					const over = qy - s.h;
					if (d >= r || over >= r) continue;
					if (over > 0 && d > 0) {
						const d3 = Math.hypot(d, over);
						if (d3 >= r) continue;
						const dx = solidDist(s, qx + 0.01, qz) - solidDist(s, qx - 0.01, qz);
						const dz = solidDist(s, qx, qz + 0.01) - solidDist(s, qx, qz - 0.01);
						const gn = Math.hypot(dx, dz) || 1e-6;
						const f = (r - d3) / (d3 || 1e-6);
						qx += (dx / gn) * d * f;
						qz += (dz / gn) * d * f;
						qy += over * f;
					} else if (s.h + r - qy < Math.min(r - d, 0.3)) {
						qy = s.h + r;
					} else {
						const dx = solidDist(s, qx + 0.01, qz) - solidDist(s, qx - 0.01, qz);
						const dz = solidDist(s, qx, qz + 0.01) - solidDist(s, qx, qz - 0.01);
						const gn = Math.hypot(dx, dz) || 1e-6;
						qx += (dx / gn) * (r - d);
						qz += (dz / gn) * (r - d);
					}
					hit = true;
				}
			}
		}
		if (mask & CLEAR.GROUND) {
			const fl = ctx.floorAt ? ctx.floorAt(qx, qy, qz, r) : this.levelAt(qx, qy, qz) ? null : floorUnder(qx, qz, r);
			if (fl !== null && qy < fl) {
				qy = fl;
				hit = true;
			}
		}
		if (mask & CLEAR.WORKS) {
			const works = ctx.works;
			for (let i = 0; i < works.length; i++) {
				const b = works[i];
				const dx = qx - b.p[0], dy = qy - b.p[1], dz = qz - b.p[2];
				const l = Math.hypot(dx, dy, dz);
				if (l >= b.r + r) continue;
				const f = (b.r + r - l) / (l || 1e-6);
				qx += dx * f;
				qy += dy * f;
				qz += dz * f;
				hit = true;
			}
		}
		if (mask & CLEAR.OTHER_ACTOR) {
			if (ctx.otherWho >= 0 && this.on[ctx.otherWho]) {
				const d = this.room(ctx.otherWho, qx, qy, qz, r + ctx.otherPad, CLR_WAY, 0.06, ctx.otherGrow, ctx.otherOff, ctx.otherMost, 0);
				if (d < 0) {
					qx -= CLR_WAY[0] * d;
					qy -= CLR_WAY[1] * d;
					qz -= CLR_WAY[2] * d;
					hit = true;
				}
			}
			const balls = ctx.otherBalls;
			for (let i = 0; i < balls.length; i++) {
				const b = balls[i];
				const dx = qx - b.p[0], dy = qy - b.p[1], dz = qz - b.p[2];
				const l = Math.hypot(dx, dy, dz);
				if (l >= b.r + r) continue;
				const f = (b.r + r - l) / (l || 1e-6);
				qx += dx * f;
				qy += dy * f;
				qz += dz * f;
				hit = true;
			}
		}
		if (mask & CLEAR.ROBOT_SELF) {
			const body = ctx.robotBody;
			const head = ctx.robotHead;
			let lx = qx, ly = qy, lz = qz;
			if (body) {
				const tx = qx - body[12], ty = qy - body[13], tz = qz - body[14];
				lx = body[0] * tx + body[1] * ty + body[2] * tz;
				ly = body[4] * tx + body[5] * ty + body[6] * tz;
				lz = body[8] * tx + body[9] * ty + body[10] * tz;
			}
			let sx = 0, sy = 0, sz = 0;
			let selfHit = false;
			const SE = 0.002;
			const db = barrelDistXYZ(lx, ly, lz) - r;
			if (db < 0) {
				const dx = barrelDistXYZ(lx + SE, ly, lz) - barrelDistXYZ(lx - SE, ly, lz);
				const dy = barrelDistXYZ(lx, ly + SE, lz) - barrelDistXYZ(lx, ly - SE, lz);
				const dz = barrelDistXYZ(lx, ly, lz + SE) - barrelDistXYZ(lx, ly, lz - SE);
				const l = Math.hypot(dx, dy, dz) || 1;
				sx -= (db * dx) / l;
				sy -= (db * dy) / l;
				sz -= (db * dz) / l;
				selfHit = true;
			}
			if (head) {
				const hx = lx - head[12], hy = ly - head[13], hz = lz - head[14];
				const hx0 = head[0] * hx + head[1] * hy + head[2] * hz;
				const hy0 = head[4] * hx + head[5] * hy + head[6] * hz;
				const hz0 = head[8] * hx + head[9] * hy + head[10] * hz;
				const dh = headDistXYZ(hx0, hy0, hz0) - r;
				if (dh < 0) {
					const dx = headDistXYZ(hx0 + SE, hy0, hz0) - headDistXYZ(hx0 - SE, hy0, hz0);
					const dy = headDistXYZ(hx0, hy0 + SE, hz0) - headDistXYZ(hx0, hy0 - SE, hz0);
					const dz = headDistXYZ(hx0, hy0, hz0 + SE) - headDistXYZ(hx0, hy0, hz0 - SE);
					const l = Math.hypot(dx, dy, dz) || 1;
					const k = -dh / l;
					sx += (head[0] * dx + head[4] * dy + head[8] * dz) * k;
					sy += (head[1] * dx + head[5] * dy + head[9] * dz) * k;
					sz += (head[2] * dx + head[6] * dy + head[10] * dz) * k;
					selfHit = true;
				}
			}
			const others = ctx.robotOthers;
			for (let i = 0; i < others.length; i++) {
				const b = others[i];
				const dx = lx + sx - b.p[0], dy = ly + sy - b.p[1], dz = lz + sz - b.p[2];
				const l = Math.hypot(dx, dy, dz);
				if (l >= r + b.r || l < 1e-6) continue;
				const k = (r + b.r - l) / l;
				sx += dx * k;
				sy += dy * k;
				sz += dz * k;
				selfHit = true;
			}
			if (selfHit) {
				if (body) {
					qx += body[0] * sx + body[4] * sy + body[8] * sz;
					qy += body[1] * sx + body[5] * sy + body[9] * sz;
					qz += body[2] * sx + body[6] * sy + body[10] * sz;
				} else {
					qx += sx;
					qy += sy;
					qz += sz;
				}
				hit = true;
			}
		}
		if (mask & CLEAR.FOX_SELF) {
			const self = ctx.foxSelf;
			for (let i = 0; i < self.length; i++) {
				const b = self[i];
				const dx = qx - b.p[0], dy = qy - b.p[1], dz = qz - b.p[2];
				const l = Math.hypot(dx, dy, dz);
				if (l >= b.r + r) continue;
				const f = (b.r + r - l) / (l || 1e-6);
				qx += dx * f;
				qy += dy * f;
				qz += dz * f;
				hit = true;
			}
		}
		if (!hit) return false;
		outPush[0] = qx - x;
		outPush[1] = qy - y;
		outPush[2] = qz - z;
		return true;
	}
}

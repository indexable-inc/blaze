/**
 * The two walkers as bodies, for collision: each is a set of balls that follow its bones, as big as what is drawn
 * there (the fox's nose, muzzle, skull, neck, chest, belly, hips, seven places down its brush of a tail, four paws;
 * the robot's barrel, head, ears, aerial tip, elbows, forearms, hands and feet), and the world's solids are taken
 * with their heights, so a tail may pass over a low stone but not through a crate. Navigation (nav.ts) plans a
 * circle at the root; `foxFits` is the whole fox at a place and heading, which is what its goals, its turns and
 * every step it takes are held to (behave.ts), and the parts are what the check measures
 * (scripts/hero-nav-check.ts). A few dozen solids and some thirty parts: every part is tested against every solid,
 * with one bounds test first.
 */
import { type M4, type V3, xform } from './math';
import { solidDist } from './nav';
import { ABONE, FX, type FoxPoints, type RobotPoints, TAIL_LINK, TAIL_RS } from './rig';
import { DESK_YAW, FLOOR, SOLIDS, type Solid, onDesk } from './world';

export type Part = { name: string; p: V3; r: number };
/** The robot's barrel at its widest (its sash), and how high above the ground a standing fox's body reaches. */
export const BARREL_R = 0.345;
/**
 * The fox on its feet, from above: balls down its spine, each [how far ahead of its root, its radius], nose to the
 * root of its tail (taken as thick as the tail's first length laid to one side: so much it needs behind it, whichever
 * way the tail goes), head held straight. What a place and a heading must have room for.
 */
export const FOX_SPINE: readonly [ahead: number, r: number][] = [[0.66, 0.03], [0.57, 0.05], [0.43, 0.11], [0.3, 0.085], [0.165, 0.105], [0, 0.1], [-0.165, 0.105], [-0.31, 0.085]];
/** The fox's skull, muzzle and nose as balls, and the robot's elbow, forearm and hand: what `Give` keeps out of things. */
export const HEAD_RS = [0.11, 0.05, 0.028];
export const ARM_RS = [0.062, 0.057, 0.07];

/**
 * The solids as bodies meet them. The desk's footprint is one box as tall as the terminal; here it is the crate and
 * the terminal standing on it, so hands may lie on the keys and a tail may cross the crate's corner.
 */
export function bodySolids(solids: readonly Solid[] = SOLIDS): Solid[] {
	return solids.flatMap((s) => {
		if (s.name !== 'desk') return [s];
		const t = onDesk(0, 0, -0.137);
		return [
			{ ...s, name: 'desk-crate', h: FLOOR + 0.42 },
			{ name: 'terminal', x: t[0], z: t[2], hx: 0.36, hz: 0.245, yaw: DESK_YAW, h: FLOOR + 1.1 },
		];
	});
}

/** The signed distance from a point to a solid standing on the ground to its height: negative inside. */
export function solidDist3(s: Solid, p: V3): number {
	const d = solidDist(s, p[0], p[2]);
	const up = p[1] - s.h;
	return d > 0 || up > 0 ? Math.hypot(Math.max(d, 0), Math.max(up, 0)) : Math.max(d, up);
}

/**
 * The least room any ball of a standing fox's spine has at a place and heading: negative when it is in something.
 * `walls`: the solids that are walls to it (taller than its belly is off the ground). `balls` are taken at the
 * height of its back.
 */
/** The part of that line its feet are under (chest to hips): what keeps off the footprints of low things, which its head and tail pass over. */
export const FOX_FEET = FOX_SPINE.filter(([d]) => Math.abs(d) <= 0.2);
/** Its trunk, neck to rump: what the robot's barrel is kept from whichever way its head is turned. */
export const FOX_TRUNK = FOX_SPINE.filter(([d]) => d <= 0.3);
export function foxRoom(x: number, z: number, h: number, walls: readonly Solid[], posts: readonly Post[], balls: readonly Ball[], spine: readonly (readonly [number, number])[] = FOX_SPINE): number {
	let room = Infinity;
	const c = Math.cos(h);
	const s = Math.sin(h);
	for (const [d, r] of spine) {
		const px = x + c * d;
		const pz = z - s * d;
		for (const k of walls) room = Math.min(room, solidDist(k, px, pz) - r);
		for (const q of posts) room = Math.min(room, Math.hypot(px - q.x, pz - q.z) - q.r - r);
		for (const b of balls) room = Math.min(room, Math.hypot(px - b.p[0], Math.max(0, Math.abs(0.42 - b.p[1]) - 0.12), pz - b.p[2]) - b.r - r);
	}
	return room;
}

export function foxParts(bones: M4[], pts: FoxPoints): Part[] {
	const o = (b: number, l: V3 = [0, 0, 0]) => xform(bones[b], l);
	const [l1, l2, l3] = FX.tail;
	// (The tail is drawn fluffed up or sleeked down: as thick as its bones make it.)
	const fluff = Math.hypot(bones[ABONE.foxTail1][4], bones[ABONE.foxTail1][5], bones[ABONE.foxTail1][6]);
	const mid = (a: V3, b: V3, k: number): V3 => [a[0] + (b[0] - a[0]) * k, a[1] + (b[1] - a[1]) * k, a[2] + (b[2] - a[2]) * k];
	return [
		{ name: 'head', p: pts.head, r: 0.11 },
		{ name: 'muzzle', p: mid(pts.head, pts.nose, 0.6), r: 0.05 },
		{ name: 'nose', p: pts.nose, r: 0.028 },
		{ name: 'neck', p: o(ABONE.foxNeck, [FX.neck / 2, 0, 0]), r: 0.08 },
		{ name: 'chest', p: o(ABONE.foxChest), r: 0.105 },
		{ name: 'belly', p: o(ABONE.foxBelly), r: 0.1 },
		{ name: 'hips', p: o(ABONE.foxHips), r: 0.105 },
		{ name: 'tail 1', p: o(ABONE.foxTail1, [-(l1 - TAIL_LINK) / 2, 0, 0]), r: TAIL_RS[0] * fluff },
		{ name: 'tail 2', p: o(ABONE.foxTailA), r: TAIL_RS[1] * fluff },
		{ name: 'tail 3', p: o(ABONE.foxTail2, [-(l2 - 2 * TAIL_LINK) / 2, 0, 0]), r: TAIL_RS[2] * fluff },
		{ name: 'tail 4', p: o(ABONE.foxTailB), r: TAIL_RS[3] * fluff },
		{ name: 'tail 5', p: o(ABONE.foxTail3, [-(l3 - TAIL_LINK) / 2, 0, 0]), r: TAIL_RS[4] * fluff },
		{ name: 'tail 6', p: o(ABONE.foxTail3, [-(l3 - TAIL_LINK) * 0.75, 0, 0]), r: TAIL_RS[5] * fluff },
		{ name: 'tail tip', p: pts.tailTip, r: TAIL_RS[6] },
		...pts.soles.map((p, i): Part => ({ name: `paw ${i}`, p: [p[0], p[1] + 0.03, p[2]], r: 0.03 })),
	];
}

export function robotParts(bones: M4[], pts: RobotPoints): Part[] {
	const o = (b: number, l: V3 = [0, 0, 0]) => xform(bones[b], l);
	const mid = (a: V3, b: V3): V3 => [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2, (a[2] + b[2]) / 2];
	const elbows = [o(ABONE.robotForeL), o(ABONE.robotForeR)];
	return [
		{ name: 'barrel', p: o(ABONE.robotBody, [0, 0.22, 0]), r: BARREL_R - 0.005 },
		{ name: 'barrel top', p: o(ABONE.robotBody, [0, 0.36, 0]), r: BARREL_R - 0.005 },
		{ name: 'head', p: pts.head, r: BARREL_R },
		{ name: 'ear L', p: o(ABONE.robotHead, [0, 0.22, -0.37]), r: 0.07 },
		{ name: 'ear R', p: o(ABONE.robotHead, [0, 0.22, 0.37]), r: 0.07 },
		{ name: 'aerial', p: pts.top, r: 0.02 },
		{ name: 'elbow L', p: elbows[0], r: 0.062 },
		{ name: 'elbow R', p: elbows[1], r: 0.062 },
		{ name: 'forearm L', p: mid(elbows[0], pts.handL), r: 0.057 },
		{ name: 'forearm R', p: mid(elbows[1], pts.handR), r: 0.057 },
		{ name: 'hand L', p: pts.handL, r: 0.07 },
		{ name: 'hand R', p: pts.handR, r: 0.07 },
		...pts.soles.map((p, i): Part => ({ name: `foot ${i}`, p: [p[0], p[1] + 0.075, p[2]], r: 0.075 })),
	];
}

/** A ball something must stay out of, and a post (a round thing standing on the ground to `top`: the robot's barrel). */
export type Ball = { p: V3; r: number };
export type Post = { x: number; z: number; r: number; top: number };
/** What a part must stay out of: solids with their heights, balls, posts, and the ground (a height the part's middle stays above; null for none). */
export type Around = { solids: readonly Solid[]; balls: readonly Ball[]; posts: readonly Post[] };

/**
 * How far a ball of radius `R` at `p` must move to be out of everything round it: null if it is out already. Out of a
 * solid it goes the nearer way, sideways through the nearest face or up over the top (so a tail drapes over a low
 * box and a hand lifts off a desk before it draws back); the pushes add up in the order given.
 */
export function pushOut(p: V3, R: number, a: Around, floor: number | null): V3 | null {
	let dx = 0;
	let dy = 0;
	let dz = 0;
	let hit = false;
	if (floor !== null && p[1] < floor) {
		dy = floor - p[1];
		hit = true;
	}
	const grad = (s: Solid, x: number, z: number): [number, number] => {
		const gx = solidDist(s, x + 0.01, z) - solidDist(s, x - 0.01, z);
		const gz = solidDist(s, x, z + 0.01) - solidDist(s, x, z - 0.01);
		const n = Math.hypot(gx, gz) || 1e-6;
		return [gx / n, gz / n];
	};
	for (const s of a.solids) {
		const x = p[0] + dx;
		const z = p[2] + dz;
		const d = solidDist(s, x, z);
		const over = p[1] + dy - s.h;
		if (d >= R || over >= R) continue;
		if (over > 0 && d > 0) {
			// By its top edge: straight out from the edge.
			const d3 = Math.hypot(d, over);
			if (d3 >= R) continue;
			const n = grad(s, x, z);
			const f = (R - d3) / (d3 || 1e-6);
			dx += n[0] * d * f;
			dz += n[1] * d * f;
			dy += over * f;
		} else if (s.h + R - (p[1] + dy) < Math.min(R - d, 0.3)) dy += s.h + R - (p[1] + dy);
		else {
			const n = grad(s, x, z);
			dx += n[0] * (R - d);
			dz += n[1] * (R - d);
		}
		hit = true;
	}
	for (const c of a.posts) {
		if (p[1] + dy - R >= c.top) continue;
		const x = p[0] + dx - c.x;
		const z = p[2] + dz - c.z;
		const d = Math.hypot(x, z);
		if (d >= c.r + R) continue;
		const f = (c.r + R - d) / (d || 1e-6);
		dx += x * f;
		dz += z * f;
		hit = true;
	}
	for (const c of a.balls) {
		const x = p[0] + dx - c.p[0];
		const y = p[1] + dy - c.p[1];
		const z = p[2] + dz - c.p[2];
		const d = Math.hypot(x, y, z);
		if (d >= c.r + R) continue;
		const f = (c.r + R - d) / (d || 1e-6);
		dx += x * f;
		dy += y * f;
		dz += z * f;
		hit = true;
	}
	return hit ? [dx, dy, dz] : null;
}

/**
 * A few joints that give way: a tail, a neck, an arm. Its angles are the unknowns, so its lengths hold by
 * construction. Each step it starts from the angles it had, goes some of the way to the ones the pose asks for,
 * and then every point of it that is in something is put out by the change of angles that does it with the least
 * bending (a damped least-squares step on the rig's own points, a few times over). What it ends on is tested
 * once more, on those same points, and it goes no further in a step than a limb can: so it cannot whip, and it ends
 * inside something only when no pose within its reach is clear, which is then the least deep it can find.
 */
export class Give {
	/** The solved angles while it is giving way (null: as posed), and where they put its points. */
	ang: number[] | null = null;
	pts: V3[] | null = null;
	/** Set to hear how each step was solved (scripts/hero-nav-check.ts `--trace`). */
	log: ((line: string) => void) | null = null;
	/** `stiff`: how unwilling each angle is to change (the damping on it). `reach`: the furthest any point may go in a step, metres. */
	constructor(
		private readonly stiff: readonly number[],
		private readonly reach = 0.08,
	) {}
	/** Steps it has stayed as it lay for want of a free pose within reach. */
	private held = 0;
	/** How far in something it was left by its last step (0: clear): squeezed, with nowhere to go. And for how many steps running. */
	deep = 0;
	private tight = 0;
	/** Another way to hold itself that it has taken to, squeezed, and how long it keeps to it yet. */
	private other: number[] | null = null;
	private otherFor = 0;
	private kept = false;
	/** Told to hold itself another way for so many steps, wherever its root goes meanwhile (a tail put up before a turn it would be swept into things by). */
	take(alt: readonly number[], steps: number): void {
		this.other = alt.slice();
		this.otherFor = steps;
		this.kept = true;
	}
	drop(): void {
		this.ang = null;
		this.pts = null;
		this.held = 0;
		this.deep = 0;
		this.tight = 0;
		this.other = null;
	}
	/**
	 * A step. `posed`: the angles the pose asks for. `lo`, `hi`: the joints' limits. `at`: the points for a set of
	 * angles. `out`: how far point `j` at `p` must move to be clear (null: clear), with `slack` metres to spare.
	 * `crowd`: whether anything is near enough to matter (with nothing near it goes back to the pose and lets go).
	 * `shift`: how far its root went this step, which its points may go besides. `alts`: other ways to hold itself,
	 * to take to when it is squeezed where it lies and bending further does not free it (a tail held up).
	 * Returns the angles, or null for the pose's own.
	 */
	fit(posed: readonly number[], lo: readonly number[], hi: readonly number[], at: (a: number[]) => V3[], out: (p: V3, j: number, slack: number) => V3 | null, crowd: boolean, shift = 0, alts: readonly (readonly number[])[] = []): number[] | null {
		if (!crowd && !this.ang) return null;
		const n = posed.length;
		const low = lo.map((v, i) => Math.min(v, posed[i]));
		const high = hi.map((v, i) => Math.max(v, posed[i]));
		// (From where it was: back within its joints' limits by a little a step, if it was bent past them.)
		const start = this.ang ? this.ang.map((v, i) => Math.min(Math.max(high[i], v - 0.15), Math.max(Math.min(low[i], v + 0.15), v))) : posed.slice();
		let th = start.slice();
		let off = 0;
		if (this.other) {
			this.otherFor -= 1 + (this.kept ? 0 : shift * 1250);
			if (this.otherFor <= 0 || !crowd) this.other = null;
		}
		const goal = this.other ?? posed;
		for (let i = 0; i < n; i++) {
			off = Math.max(off, Math.abs(posed[i] - th[i]));
			th[i] += Math.min(0.12, Math.max(-0.12, (goal[i] - th[i]) * 0.3));
		}
		if (!crowd && off < 0.04) {
			this.drop();
			return null;
		}
		const m = at(th).length;
		// Out of whatever its points are in, by the angles' step that moves them so (damped least squares), a few times over.
		const relax = (from: number[], passes: number, wide = 0): [number[], V3[]] => {
			let th = from;
			let pts = at(th);
			for (let it = 0; it < passes; it++) {
				const push = pts.map((q, j) => out(q, j, 0.008));
				this.log?.(`    pass ${it}: angles ${th.map((v) => v.toFixed(2)).join(' ')}; to move (mm) ${push.map((d) => (d ? d.map((v) => (v * 1000).toFixed(0)).join(',') : '-')).join(' | ')}`);
				if (!push.some((d) => d)) break;
				// What each angle does to each point that must move.
				const J: number[][] = [];
				for (let i = 0; i < n; i++) {
					const a = th.slice();
					a[i] += 0.02;
					const moved = at(a);
					const col: number[] = [];
					for (let j = 0; j < m; j++) if (push[j]) for (let c = 0; c < 3; c++) col.push((moved[j][c] - pts[j][c]) / 0.02);
					J.push(col);
				}
				const want: number[] = [];
				for (const d of push) if (d) want.push(d[0], d[1], d[2]);
				const A = this.stiff.map((v, i) => this.stiff.map((_, k) => (i === k ? v : 0)));
				const rhs = this.stiff.map(() => 0);
				for (let i = 0; i < n; i++) {
					for (let k = i; k < n; k++) {
						let sum = 0;
						for (let r = 0; r < want.length; r++) sum += J[i][r] * J[k][r];
						A[i][k] += sum;
						if (k !== i) A[k][i] += sum;
					}
					for (let r = 0; r < want.length; r++) rhs[i] += J[i][r] * want[r];
				}
				// (A handful of unknowns: plain elimination.)
				for (let i = 0; i < n; i++) {
					for (let k = i + 1; k < n; k++) {
						const f = A[k][i] / A[i][i];
						for (let c = i; c < n; c++) A[k][c] -= f * A[i][c];
						rhs[k] -= f * rhs[i];
					}
				}
				const x = rhs.map(() => 0);
				for (let i = n - 1; i >= 0; i--) {
					let v = rhs[i];
					for (let c = i + 1; c < n; c++) v -= A[i][c] * x[c];
					x[i] = v / A[i][i];
				}
				const most = Math.max(...x.map(Math.abs));
				const k = most > 0.3 ? 0.3 / most : 1;
				th = th.map((v, i) => Math.min(high[i] + wide, Math.max(low[i] - wide, v + x[i] * k)));
				pts = at(th);
			}
			return [th, pts];
		};
		let pts: V3[];
		[th, pts] = relax(th, 6);
		// From where it was to the solved pose, as far as it can go in a step without a whip and without ending in
		// anything.
		{
			// (Its first step is counted from the pose it was in: it does not jump to its solved place.)
			const old = this.pts ?? at(start);
			const allowed = this.reach + shift;
			const grade = (cp: V3[]): [moved: number, deep: number] => {
				let moved = 0;
				let deep = 0;
				for (let j = 0; j < m; j++) {
					moved = Math.max(moved, Math.hypot(cp[j][0] - old[j][0], cp[j][1] - old[j][1], cp[j][2] - old[j][2]));
					const d = out(cp[j], j, 0.003);
					if (d) deep = Math.max(deep, Math.hypot(d[0], d[1], d[2]));
				}
				return [moved, deep];
			};
			const full = th;
			const [fullMoved, fullDeep] = grade(pts);
			this.log?.(`    all the way: ${(fullDeep * 1000).toFixed(0)} mm in, moves ${(fullMoved * 1000).toFixed(0)} of ${(allowed * 1000).toFixed(0)} mm`);
			if (fullMoved > allowed || fullDeep > 0) {
				// Part of the way, then: and where part of the way is in something (the straight line between two free
				// poses cuts the corner they lie either side of), out of it from there, so it slides round.
				let done = false;
				let least = fullMoved > allowed ? Infinity : fullDeep;
				this.deep = least;
				let through: [number[], V3[]] | null = null;
				// (As far as its reach lets it, and shorter.)
				const far = fullMoved > allowed ? (allowed / fullMoved) * 0.95 : 0.6;
				for (const f of [Math.min(0.6, far), Math.min(0.3, far * 0.6), Math.min(0.12, far * 0.3)]) {
					let c = start.map((v, i) => v + (full[i] - v) * f);
					let cp = at(c);
					let [moved, deep] = grade(cp);
					if (moved > allowed) continue;
					through ??= [c, cp];
					if (deep > 0) {
						[c, cp] = relax(c, 3);
						[moved, deep] = grade(cp);
					}
					this.log?.(`    ${f.toFixed(2)} of the way: ${(deep * 1000).toFixed(0)} mm in, moves ${(moved * 1000).toFixed(0)} of ${(allowed * 1000).toFixed(0)} mm`);
					if (moved > allowed * 1.2) continue;
					if (deep < least) {
						least = deep;
						this.deep = deep;
						th = c;
						pts = cp;
					}
					if (deep === 0) {
						done = true;
						break;
					}
				}
				if (!done) {
					const sp = at(start);
					const [, deep] = grade(sp);
					if (deep === 0 && alts.length === 0 && (fullDeep > 0 || this.held < 12 || !through)) {
						// Nothing nearer the pose is free: it stays as it lies (a tail held against a corner).
						this.held++;
						this.deep = 0;
						th = start;
						pts = sp;
					} else if (alts.length > 0 && deep === 0) {
						// Held a fifth of a second with a free pose in sight beyond its reach, and another way to hold
						// itself to go by: it makes for that (up and over what is between), never through.
						this.held++;
						this.deep = 0;
						th = start;
						pts = sp;
						// (Or, with no free pose in sight at all, wedged where the pose it is asked for cannot be reached:
						// after half a second.)
						if (this.held >= (fullDeep > 0 ? 30 : 12) && !this.other) {
							this.other = alts[0].slice();
							this.otherFor = 90;
							this.kept = false;
							this.held = 0;
						}
					} else if (alts.length === 0 && fullDeep === 0 && through && (deep > 0 || this.held >= 12)) {
						// In something, or held a fifth of a second with a free pose in sight beyond its reach: toward that
						// pose as fast as a limb may go, through what is between. The way out is what matters.
						[th, pts] = through;
						this.held = 0;
						this.deep = Math.max(deep, 0.003);
					} else if (deep <= least) {
						this.deep = deep;
						th = start;
						pts = sp;
					}
					this.log?.(`    as it lay: ${(deep * 1000).toFixed(0)} mm in; held ${this.held}`);
				} else this.held = 0;
			} else {
				this.held = 0;
				this.deep = 0;
			}
		}
		if (this.deep > 0.0015) {
			// Still in something, with every bend its joints allow tried: the joints give further than they like to
			// (a tail folds sharp against a wall, as a real one does, before it goes into the wall), by the least that
			// frees it. It is out of the fold again as soon as there is room.
			let [c, cp] = relax(th, 10, 0.9);
			// (No further in the step than a limb goes, as ever: the rest of the way out the next step.)
			const old = this.pts ?? pts;
			let moved = 0;
			for (let j = 0; j < m; j++) moved = Math.max(moved, Math.hypot(cp[j][0] - old[j][0], cp[j][1] - old[j][1], cp[j][2] - old[j][2]));
			if (moved > this.reach + shift) {
				const f = (this.reach + shift) / moved;
				c = th.map((v, i) => v + (c[i] - v) * f);
				cp = at(c);
			}
			let deep = 0;
			for (let j = 0; j < m; j++) {
				const d = out(cp[j], j, 0.003);
				if (d) deep = Math.max(deep, Math.hypot(d[0], d[1], d[2]));
			}
			this.log?.(`    past its joints' limits: ${(deep * 1000).toFixed(0)} mm in`);
			if (deep < this.deep) {
				th = c;
				pts = cp;
				// (Still counted as squeezed: the body waits for it, and another way to hold itself is looked for.)
				this.deep = Math.max(deep, 0.0021);
			}
		}
		this.tight = this.deep > 0.002 ? this.tight + 1 : 0;
		if (this.tight >= 6 && !this.other) {
			// Squeezed for a tenth of a second, and no bending from where it lies gets it out: it makes for another way
			// to hold itself, the first of those offered that is free, and keeps to it till its root has moved on a
			// hand's breadth (or a couple of seconds have gone, to see whether there is room again).
			for (const alt of alts) {
				const [, cp] = relax(alt.map((v, i) => Math.min(high[i], Math.max(low[i], v))), 6);
				let clear = true;
				for (let j = 0; j < m && clear; j++) clear = !out(cp[j], j, 0.003);
				this.log?.(`    another way to hold itself: ${clear ? 'free' : 'not free'}`);
				if (!clear) continue;
				this.other = alt.slice();
				this.otherFor = 150;
				this.kept = false;
				this.tight = 0;
				break;
			}
		}
		this.ang = th;
		this.pts = pts;
		return th;
	}
}

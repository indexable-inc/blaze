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
import { Math } from './dmath';
import { type M4, type V3, xform } from './math';
import { solidDist } from './nav';
import { ABONE, FX, type FoxPoints, RB, type Reach, type RobotPoints, TAIL_LINK, TAIL_RS, elbowAt } from './rig';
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
 * The stove as drawn (world.ts, the camp stove and the kettle on it), round its middle, as solids stacked from the
 * ground: [radius, top above the floor, how far out along +x its middle is]. The stove: its legs' feet, the legs and
 * the burner's bowl. The kettle sat on it: its body in slices up to its lid's top, each as wide as the lathe drawn
 * is at its widest in it; its spout. (Each holds what is drawn there. Left out: the bail and the lid's knob, the
 * grips a hand takes the kettle and its lid by.)
 */
const STOVE_DRAWN: readonly [r: number, h: number, x: number][] = [
	[0.215, 0.04, 0],
	[0.18, 0.33, 0],
];
const KETTLE_DRAWN: readonly [r: number, h: number, x: number][] = [
	[0.17, 0.365, 0],
	[0.184, 0.44, 0],
	[0.179, 0.474, 0],
	[0.174, 0.497, 0],
	[0.156, 0.519, 0],
	[0.139, 0.546, 0],
	[0.113, 0.569, 0],
	[0.11, 0.576, 0],
	[0.082, 0.587, 0],
	[0.047, 0.589, 0],
	[0.065, 0.61, 0.185],
];

/**
 * The solids as they are drawn, for what checks the bodies as drawn (scripts/hero-collide-check.ts): as `bodySolids`,
 * but the stove as drawn (`STOVE_DRAWN`, where the walkers keep off a ring round it and its kettle: an arm reaching over
 * the kettle's lid is over it, not 10 cm into that ring), and the kettle on it as drawn while it is there
 * (`KETTLE_DRAWN`; carried off, behave.ts `Robot.kettle`, it is in the robot's hand, not on the stove).
 */
export function drawnSolids(kettleOnStove: boolean, solids: readonly Solid[] = SOLIDS): Solid[] {
	const stove = kettleOnStove ? [...STOVE_DRAWN, ...KETTLE_DRAWN] : STOVE_DRAWN;
	return bodySolids(solids).flatMap((s) => (s.name === 'stove' ? stove.map(([r, h, x]): Solid => ({ name: 'stove', x: s.x + x, z: s.z, hx: r, hz: r, yaw: 0, r, h: FLOOR + h })) : [s]));
}

/**
 * The solids as bodies meet them. The desk's footprint is one box as tall as the terminal; here it is the crate and
 * the terminal standing on it, so hands may lie on the keys and a tail may cross the crate's corner. The terminal is
 * two boxes, as world.ts `monitor` draws it: its face and shell full width and height, and the tube's back, narrower
 * and lower as it tapers (one box for both stood 10 cm out past the back's top corners: a bowed head's aerial met
 * the air there).
 */
export function bodySolids(solids: readonly Solid[] = SOLIDS): Solid[] {
	return solids.flatMap((s) => {
		if (s.name !== 'desk') return [s];
		const face = onDesk(0, 0, -0.028);
		const back = onDesk(0, 0, -0.273);
		return [
			{ ...s, name: 'desk-crate', h: FLOOR + 0.42 },
			{ name: 'terminal', x: face[0], z: face[2], hx: 0.36, hz: 0.136, yaw: DESK_YAW, h: FLOOR + 1.1 },
			{ name: 'terminal', x: back[0], z: back[2], hx: 0.3, hz: 0.109, yaw: DESK_YAW, h: FLOOR + 1.03 },
		];
	});
}

/** The signed distance from a point (x, y, z) to a solid standing on the ground to its height: negative inside. */
export function solidDist3XYZ(s: Solid, x: number, y: number, z: number): number {
	const d = solidDist(s, x, z);
	const up = y - s.h;
	return d > 0 || up > 0 ? Math.hypot(Math.max(d, 0), Math.max(up, 0)) : Math.max(d, up);
}

/** The signed distance from a point to a solid standing on the ground to its height: negative inside. */
export function solidDist3(s: Solid, p: V3): number {
	return solidDist3XYZ(s, p[0], p[1], p[2]);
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
/**
 * A body a part must stay out of, as its mesh is (hull.ts `Hull.body`): the least room a ball of radius `r` at
 * (x, y, z) has from it (negative: that deep in), with the way out (a unit vector) written to `out`.
 */
export type Room = { room(x: number, y: number, z: number, r: number, out: Float64Array): number };
/** What a part must stay out of: solids with their heights, balls, posts, bodies, and the ground (a height the part's middle stays above; null for none). */
export type Around = { solids: readonly Solid[]; balls: readonly Ball[]; posts: readonly Post[]; bodies?: readonly Room[] };
const WAY = new Float64Array(4);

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
	const solids = a.solids;
	for (let i = 0; i < solids.length; i++) {
		const s = solids[i];
		const x = p[0] + dx;
		const z = p[2] + dz;
		const d = solidDist(s, x, z);
		const over = p[1] + dy - s.h;
		if (d >= R || over >= R) continue;
		if (over > 0 && d > 0) {
			// By its top edge: straight out from the edge.
			const d3 = Math.hypot(d, over);
			if (d3 >= R) continue;
			const gx = solidDist(s, x + 0.01, z) - solidDist(s, x - 0.01, z);
			const gz = solidDist(s, x, z + 0.01) - solidDist(s, x, z - 0.01);
			const gn = Math.hypot(gx, gz) || 1e-6;
			const f = (R - d3) / (d3 || 1e-6);
			dx += (gx / gn) * d * f;
			dz += (gz / gn) * d * f;
			dy += over * f;
		} else if (s.h + R - (p[1] + dy) < Math.min(R - d, 0.3)) dy += s.h + R - (p[1] + dy);
		else {
			const gx = solidDist(s, x + 0.01, z) - solidDist(s, x - 0.01, z);
			const gz = solidDist(s, x, z + 0.01) - solidDist(s, x, z - 0.01);
			const gn = Math.hypot(gx, gz) || 1e-6;
			dx += (gx / gn) * (R - d);
			dz += (gz / gn) * (R - d);
		}
		hit = true;
	}
	const posts = a.posts;
	for (let i = 0; i < posts.length; i++) {
		const c = posts[i];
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
	const balls = a.balls;
	for (let i = 0; i < balls.length; i++) {
		const c = balls[i];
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
	const bodies = a.bodies;
	if (bodies) {
		for (let i = 0; i < bodies.length; i++) {
			const d = bodies[i].room(p[0] + dx, p[1] + dy, p[2] + dz, R, WAY);
			if (d >= 0) continue;
			dx -= WAY[0] * d;
			dy -= WAY[1] * d;
			dz -= WAY[2] * d;
			hit = true;
		}
	}
	return hit ? [dx, dy, dz] : null;
}

// Reusable scratch buffers for `Give.fit` (single-threaded, non-reentrant; kept at module scope so `state.ts` does not serialize them).
const SCR_LOW = new Float64Array(8);
const SCR_HIGH = new Float64Array(8);
const SCR_START = new Float64Array(8);
const SCR_FULL = new Float64Array(8);
const SCR_A = new Float64Array(64);
const SCR_RHS = new Float64Array(8);
const SCR_X = new Float64Array(8);
const SCR_FRACS = new Float64Array(3);
const SCR_TH: number[] = [];
const SCR_CAND: number[] = [];
const SCR_PROBE: number[] = [];
const SCR_THROUGH: number[] = [];
const SCR_ALT: number[] = [];
const SCR_PUSH: (V3 | null)[] = [];
let SCR_WANT = new Float64Array(256);
let SCR_J = new Float64Array(256 * 8);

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
	/** The last step's rig, the angles its pose asked for, and whether it gave way (else it was drawn as posed). */
	private lastAt: ((a: number[]) => V3[]) | null = null;
	private lastPosed: number[] = [];
	private gave = false;
	/**
	 * Where the pose alone would have put its points in the last step (null: not asked yet). Against `drawnPts`, what
	 * the giving way did to the pose, which scripts/hero-collide-check.ts holds to no pop and no shake of its own.
	 */
	posedPts(): V3[] | null {
		return this.lastAt ? this.lastAt(this.lastPosed.slice()) : null;
	}
	/** Where its points were drawn in the last step: where it put them, or as posed. */
	drawnPts(): V3[] | null {
		return this.gave ? this.pts : this.posedPts();
	}
	/**
	 * `stiff`: how unwilling each angle is to change (the damping on it). `reach`: the furthest any point may go in a
	 * step, metres. `settles`: a rig that follows no target in the world and lies on what it gives way to (a tail):
	 * it takes a solved pose only if that is nearer the pose asked for than where it lay, or where it lay is no longer
	 * free.
	 */
	constructor(
		private readonly stiff: readonly number[],
		private readonly reach = 0.08,
		private readonly settles = false,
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
	/** Told to hold itself another way for so many steps, wherever its root goes meanwhile (a tail put up before a turn it would be swept into things by; an arm led back round the robot's barrel, behave.ts `Robot.giveWay`). */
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
	 * to take to when it is squeezed where it lies and bending further does not free it (a tail held up). `toward`: a
	 * step's way from its angles toward the pose's, for a rig whose angles turn about one line somewhere (an arm:
	 * behave.ts `ARM_TOWARD`); else each angle goes a share of its way, a little at most. (Handed in each step, as `at`
	 * and `out` are, and not kept: a function in a field is state the opening's record cannot hold, state.ts.)
	 * Returns the angles, or null for the pose's own.
	 */
	fit(posed: readonly number[], lo: readonly number[], hi: readonly number[], at: (a: number[]) => V3[], out: (p: V3, j: number, slack: number) => V3 | null, crowd: boolean, shift = 0, alts: readonly (readonly number[])[] = [], toward: ((from: readonly number[], to: readonly number[]) => number[]) | null = null): number[] | null {
		const n = posed.length;
		this.lastAt = at;
		this.lastPosed.length = n;
		for (let i = 0; i < n; i++) this.lastPosed[i] = posed[i];
		this.gave = false;
		if (!crowd && !this.ang) return null;
		for (let i = 0; i < n; i++) {
			SCR_LOW[i] = Math.min(lo[i], posed[i]);
			SCR_HIGH[i] = Math.max(hi[i], posed[i]);
		}
		// (`SCR_START` stays at `this.ang` so `as it lay` and fractional steps always start from where the limb really was;
		// `SCR_TH` steps back toward the joints' limits by up to 0.15 rad, subject to `allowed`.)
		SCR_TH.length = n;
		if (this.ang) {
			for (let i = 0; i < n; i++) {
				const v = this.ang[i];
				SCR_START[i] = v;
				SCR_TH[i] = Math.min(Math.max(SCR_HIGH[i], v - 0.15), Math.max(Math.min(SCR_LOW[i], v + 0.15), v));
			}
		} else {
			for (let i = 0; i < n; i++) {
				SCR_START[i] = posed[i];
				SCR_TH[i] = posed[i];
			}
		}
		let off = 0;
		if (this.other) {
			this.otherFor -= 1 + (this.kept ? 0 : shift * 1250);
			if (this.otherFor <= 0 || !crowd) this.other = null;
		}
		const goal = this.other ?? posed;
		for (let i = 0; i < n; i++) off = Math.max(off, Math.abs(posed[i] - SCR_TH[i]));
		if (!this.other && !crowd && off < (toward ? 0.04 : 0.004)) {
			this.drop();
			return null;
		}
		if (toward) {
			const tw = toward(SCR_TH, goal);
			for (let i = 0; i < n; i++) SCR_TH[i] = tw[i];
		} else {
			for (let i = 0; i < n; i++) {
				const d = (goal[i] - SCR_TH[i]) * 0.3;
				SCR_TH[i] += d > 0.15 ? 0.15 : d < -0.15 ? -0.15 : d;
			}
		}
		let pts = at(SCR_TH);
		const m = pts.length;
		SCR_PROBE.length = n;
		const stiff = this.stiff;
		// Out of whatever its points are in, by the angles' step that moves them so (damped least squares), a few times over.
		// Mutates `dst` in place and returns the points at the solved `dst`.
		const relax = (dst: number[], passes: number, wide = 0, startPts: V3[] | null = null): V3[] => {
			let curPts = startPts ?? at(dst);
			SCR_PUSH.length = m;
			for (let it = 0; it < passes; it++) {
				let wantLen = 0;
				for (let j = 0; j < m; j++) {
					const d = out(curPts[j], j, 0.008);
					SCR_PUSH[j] = d;
					if (d) wantLen += 3;
				}
				if (this.log) {
					this.log(`    pass ${it}: angles ${dst.map((v) => v.toFixed(2)).join(' ')}; to move (mm) ${SCR_PUSH.slice(0, m).map((d) => (d ? d.map((v) => (v * 1000).toFixed(0)).join(',') : '-')).join(' | ')}`);
				}
				if (wantLen === 0) break;
				if (wantLen > SCR_WANT.length) SCR_WANT = new Float64Array(wantLen * 2);
				if (n * wantLen > SCR_J.length) SCR_J = new Float64Array(n * wantLen * 2);
				// What each angle does to each point that must move.
				for (let i = 0; i < n; i++) {
					for (let k = 0; k < n; k++) SCR_PROBE[k] = dst[k];
					SCR_PROBE[i] += 0.02;
					const moved = at(SCR_PROBE);
					let r = i * wantLen;
					for (let j = 0; j < m; j++) {
						if (!SCR_PUSH[j]) continue;
						const mj = moved[j];
						const pj = curPts[j];
						SCR_J[r++] = (mj[0] - pj[0]) / 0.02;
						SCR_J[r++] = (mj[1] - pj[1]) / 0.02;
						SCR_J[r++] = (mj[2] - pj[2]) / 0.02;
					}
				}
				let wi = 0;
				for (let j = 0; j < m; j++) {
					const d = SCR_PUSH[j];
					if (!d) continue;
					SCR_WANT[wi++] = d[0];
					SCR_WANT[wi++] = d[1];
					SCR_WANT[wi++] = d[2];
				}
				for (let i = 0; i < n; i++) {
					const row = i * n;
					for (let k = 0; k < n; k++) SCR_A[row + k] = i === k ? stiff[i] : 0;
					SCR_RHS[i] = 0;
				}
				for (let i = 0; i < n; i++) {
					const ji = i * wantLen;
					for (let k = i; k < n; k++) {
						const jk = k * wantLen;
						let sum = 0;
						for (let r = 0; r < wantLen; r++) sum += SCR_J[ji + r] * SCR_J[jk + r];
						SCR_A[i * n + k] += sum;
						if (k !== i) SCR_A[k * n + i] += sum;
					}
					let rsum = 0;
					for (let r = 0; r < wantLen; r++) rsum += SCR_J[ji + r] * SCR_WANT[r];
					SCR_RHS[i] += rsum;
				}
				// (A handful of unknowns: plain elimination.)
				for (let i = 0; i < n; i++) {
					const aii = SCR_A[i * n + i];
					for (let k = i + 1; k < n; k++) {
						const f = SCR_A[k * n + i] / aii;
						const kn = k * n;
						const in_ = i * n;
						for (let c = i; c < n; c++) SCR_A[kn + c] -= f * SCR_A[in_ + c];
						SCR_RHS[k] -= f * SCR_RHS[i];
					}
				}
				let most = 0;
				for (let i = n - 1; i >= 0; i--) {
					let v = SCR_RHS[i];
					const in_ = i * n;
					for (let c = i + 1; c < n; c++) v -= SCR_A[in_ + c] * SCR_X[c];
					const xi = v / SCR_A[in_ + i];
					SCR_X[i] = xi;
					const ax = Math.abs(xi);
					if (ax > most) most = ax;
				}
				const k = most > 0.3 ? 0.3 / most : 1;
				for (let i = 0; i < n; i++) {
					const hiLim = Math.max(SCR_HIGH[i], SCR_START[i]) + wide;
					const loLim = Math.min(SCR_LOW[i], SCR_START[i]) - wide;
					dst[i] = Math.min(hiLim, Math.max(loLim, dst[i] + SCR_X[i] * k));
				}
				curPts = at(dst);
			}
			return curPts;
		};
		pts = relax(SCR_TH, 6, 0, pts);
		// From where it was to the solved pose, as far as it can go in a step without a whip and without ending in
		// anything.
		{
			// (Its first step is counted from the pose it was in: it does not jump to its solved place.)
			let old: V3[];
			if (this.pts) old = this.pts;
			else {
				SCR_CAND.length = n;
				for (let i = 0; i < n; i++) SCR_CAND[i] = SCR_START[i];
				old = at(SCR_CAND);
			}
			const allowed = this.reach + shift;
			let gMoved = 0;
			let gDeep = 0;
			const grade = (cp: V3[]) => {
				let moved = 0;
				let deep = 0;
				for (let j = 0; j < m; j++) {
					const cj = cp[j];
					const oj = old[j];
					const dm = Math.hypot(cj[0] - oj[0], cj[1] - oj[1], cj[2] - oj[2]);
					if (dm > moved) moved = dm;
					const d = out(cj, j, 0.003);
					if (d) {
						const dd = Math.hypot(d[0], d[1], d[2]);
						if (dd > deep) deep = dd;
					}
				}
				gMoved = moved;
				gDeep = deep;
			};
			for (let i = 0; i < n; i++) SCR_FULL[i] = SCR_TH[i];
			grade(pts);
			const fullMoved = gMoved;
			const fullDeep = gDeep;
			this.log?.(`    all the way: ${(fullDeep * 1000).toFixed(0)} mm in, moves ${(fullMoved * 1000).toFixed(0)} of ${(allowed * 1000).toFixed(0)} mm`);
			if (fullMoved > allowed || fullDeep > 0) {
				// Part of the way, then: and where part of the way is in something (the straight line between two free
				// poses cuts the corner they lie either side of), out of it from there, so it slides round.
				let done = false;
				let least = fullMoved > allowed ? Infinity : fullDeep;
				this.deep = least;
				let hasThrough = false;
				let throughPts: V3[] | null = null;
				// (As far as its reach lets it, and shorter: keep `far` continuous at the `allowed` boundary and step down gently.)
				const far = fullMoved > allowed ? (allowed / fullMoved) * 0.9 : 0.6;
				SCR_FRACS[0] = far;
				SCR_FRACS[1] = far * 0.78;
				SCR_FRACS[2] = far * 0.25;
				SCR_CAND.length = n;
				for (let fi = 0; fi < 3; fi++) {
					const f = SCR_FRACS[fi];
					for (let i = 0; i < n; i++) SCR_CAND[i] = SCR_START[i] + (SCR_FULL[i] - SCR_START[i]) * f;
					let cp = at(SCR_CAND);
					grade(cp);
					if (gMoved > allowed) continue;
					if (!hasThrough) {
						hasThrough = true;
						SCR_THROUGH.length = n;
						for (let i = 0; i < n; i++) SCR_THROUGH[i] = SCR_CAND[i];
						throughPts = cp;
					}
					if (gDeep > 0) {
						cp = relax(SCR_CAND, 3, 0, cp);
						grade(cp);
					}
					this.log?.(`    ${f.toFixed(2)} of the way: ${(gDeep * 1000).toFixed(0)} mm in, moves ${(gMoved * 1000).toFixed(0)} of ${(allowed * 1000).toFixed(0)} mm`);
					if (gMoved > allowed * 1.2) continue;
					if (gDeep < least) {
						least = gDeep;
						this.deep = gDeep;
						for (let i = 0; i < n; i++) SCR_TH[i] = SCR_CAND[i];
						pts = cp;
					}
					if (gDeep === 0) {
						done = true;
						break;
					}
				}
				if (!done) {
					SCR_CAND.length = n;
					for (let i = 0; i < n; i++) SCR_CAND[i] = SCR_START[i];
					const sp = at(SCR_CAND);
					grade(sp);
					const deep = gDeep;
					if (deep === 0 && alts.length === 0 && (fullDeep > 0 || this.held < 12 || !hasThrough)) {
						// Nothing nearer the pose is free: it stays as it lies (a tail held against a corner).
						this.held++;
						this.deep = 0;
						for (let i = 0; i < n; i++) SCR_TH[i] = SCR_START[i];
						pts = sp;
					} else if (alts.length > 0 && deep === 0) {
						// Held a fifth of a second with a free pose in sight beyond its reach, and another way to hold
						// itself to go by: it makes for that (up and over what is between), never through.
						this.held++;
						this.deep = 0;
						for (let i = 0; i < n; i++) SCR_TH[i] = SCR_START[i];
						pts = sp;
						// (Or, with no free pose in sight at all, wedged where the pose it is asked for cannot be reached:
						// after half a second.)
						if (this.held >= (fullDeep > 0 ? 30 : 12) && !this.other) {
							this.other = alts[0].slice();
							this.otherFor = 90;
							this.kept = false;
							this.held = 0;
						}
					} else if (alts.length === 0 && fullDeep === 0 && hasThrough && (deep > 0 || this.held >= 12)) {
						// In something, or held a fifth of a second with a free pose in sight beyond its reach: toward that
						// pose as fast as a limb may go, through what is between. The way out is what matters.
						for (let i = 0; i < n; i++) SCR_TH[i] = SCR_THROUGH[i];
						pts = throughPts!;
						this.held = 0;
						this.deep = Math.max(deep, 0.003);
					} else if (deep <= least) {
						this.deep = deep;
						for (let i = 0; i < n; i++) SCR_TH[i] = SCR_START[i];
						pts = sp;
					}
					this.log?.(`    as it lay: ${(deep * 1000).toFixed(0)} mm in; held ${this.held}`);
				} else this.held = 0;
			} else {
				this.held = 0;
				this.deep = 0;
				// (Settling, `settles`: no nearer the pose than where it lay, with that as free as the solve (8 mm clear, if
				// the solve is), it stays as it lies. Gone a part of the way back toward the pose each step and put out
				// again elsewhere, by whichever of its points were in, a tail curled by its own head went round three places
				// twenty times a second.)
				if (this.settles && this.ang && !this.other && shift < 0.003) {
					let gapFull = 0;
					let gapStart = 0;
					for (let i = 0; i < n; i++) {
						const df = SCR_FULL[i] - goal[i];
						const ds = SCR_START[i] - goal[i];
						gapFull += df * df;
						gapStart += ds * ds;
					}
					if (gapFull >= gapStart) {
						SCR_CAND.length = n;
						for (let i = 0; i < n; i++) SCR_CAND[i] = SCR_START[i];
						const sp = at(SCR_CAND);
						let clear3 = true;
						for (let j = 0; j < m; j++) {
							if (out(sp[j], j, 0.003)) {
								clear3 = false;
								break;
							}
						}
						if (clear3) {
							// 2.5 mm hysteresis deadband below `relax`'s 8 mm target prevents period-2 hold/release chatter.
							let clear5Start = true;
							for (let j = 0; j < m; j++) {
								if (out(sp[j], j, 0.0055)) {
									clear5Start = false;
									break;
								}
							}
							let clear8Pts = true;
							if (!clear5Start) {
								for (let j = 0; j < m; j++) {
									if (out(pts[j], j, 0.008)) {
										clear8Pts = false;
										break;
									}
								}
							}
							if (clear5Start || !clear8Pts) {
								for (let i = 0; i < n; i++) SCR_TH[i] = SCR_START[i];
								pts = sp;
							}
						}
					}
				}
			}
		}
		if (this.deep > 0.0015) {
			// Still in something, with every bend its joints allow tried: the joints give further than they like to
			// (a tail folds sharp against a wall, as a real one does, before it goes into the wall), by the least that
			// frees it. It is out of the fold again as soon as there is room.
			SCR_CAND.length = n;
			for (let i = 0; i < n; i++) SCR_CAND[i] = SCR_TH[i];
			let cp = relax(SCR_CAND, 10, 0.9);
			// (No further in the step than a limb goes, as ever: the rest of the way out the next step.)
			const old = this.pts ?? pts;
			let moved = 0;
			for (let j = 0; j < m; j++) {
				const cj = cp[j];
				const oj = old[j];
				const dm = Math.hypot(cj[0] - oj[0], cj[1] - oj[1], cj[2] - oj[2]);
				if (dm > moved) moved = dm;
			}
			if (moved > this.reach + shift) {
				const f = (this.reach + shift) / moved;
				for (let i = 0; i < n; i++) SCR_CAND[i] = SCR_START[i] + (SCR_CAND[i] - SCR_START[i]) * f;
				cp = at(SCR_CAND);
			}
			let deep = 0;
			for (let j = 0; j < m; j++) {
				const d = out(cp[j], j, 0.003);
				if (d) {
					const dd = Math.hypot(d[0], d[1], d[2]);
					if (dd > deep) deep = dd;
				}
			}
			this.log?.(`    past its joints' limits: ${(deep * 1000).toFixed(0)} mm in`);
			if (deep < this.deep) {
				for (let i = 0; i < n; i++) SCR_TH[i] = SCR_CAND[i];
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
			SCR_ALT.length = n;
			for (let ai = 0; ai < alts.length; ai++) {
				const alt = alts[ai];
				for (let i = 0; i < n; i++) SCR_ALT[i] = Math.min(SCR_HIGH[i], Math.max(SCR_LOW[i], alt[i]));
				const cp = relax(SCR_ALT, 6);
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
		let outAng = this.ang;
		if (!outAng || outAng.length !== n) {
			outAng = new Array<number>(n);
			this.ang = outAng;
		}
		for (let i = 0; i < n; i++) outAng[i] = SCR_TH[i];
		this.pts = pts;
		this.gave = true;
		return outAng;
	}
}

// ---------------------------------------------------------------- the robot against itself

/**
 * The robot's own solid parts, as drawn (actors.ts), each in its bone's frame: what its arms must stay out of.
 * The barrel and its neck are a lathe (with the sash and the ring of rivets), the dial stands out of its chest, the
 * head is its dome with the glass band, the ears are short pegs on the head's sides, the aerial a wire with a ball.
 */
const BARREL_PROFILE = closed([[0.2, 0], [0.3, 0.06], [0.343, 0.2], [0.35, 0.22], [0.348, 0.3], [0.338, 0.32], [0.341, 0.404], [0.341, 0.436], [0.31, 0.5], [0.2, 0.6], [0.13, 0.62], [0.1, 0.66], [0.1, 0.7]]);
const EAR_PROFILE = closed([[0.09, 0.3], [0.09, 0.4], [0.05, 0.43]]);
/** The head's dome about its middle (the head bone's [0, 0.22, 0]): half its length, height and width, the glass band taken in. */
export const HEAD_AT: V3 = [0, 0.22, 0];
export const HEAD_HALF: V3 = [0.34, 0.3, 0.366];

/** The signed distance from the point (`rho` from the axis, `y` along it) to a lathe's profile closed on its axis: negative inside. */
function latheDist(poly: Float64Array, rho: number, y: number): number {
	const m = poly.length / 2;
	let best = Infinity;
	let inside = false;
	for (let i = 0; i < m; i++) {
		const k = i + 1 < m ? i + 1 : 0;
		const ax = poly[2 * i];
		const ay = poly[2 * i + 1];
		const ex = poly[2 * k] - ax;
		const ey = poly[2 * k + 1] - ay;
		const wx = rho - ax;
		const wy = y - ay;
		const t = Math.min(1, Math.max(0, (wx * ex + wy * ey) / (ex * ex + ey * ey || 1)));
		best = Math.min(best, Math.hypot(wx - ex * t, wy - ey * t));
		if (ay > y !== poly[2 * k + 1] > y && rho < ax + ((y - ay) / (poly[2 * k + 1] - ay)) * ex) inside = !inside;
	}
	return inside ? -best : best;
}
/** A lathe's profile closed into its polygon, flat (x, y pairs): the profile, then down the axis from its last height to its first. Made once: `latheDist` runs inside the robot's arm solve, thousands of times a second of story. */
function closed(profile: readonly (readonly [number, number])[]): Float64Array {
	const pts = [...profile, [0, profile[profile.length - 1][1]], [0, profile[0][1]]];
	return Float64Array.from(pts.flat());
}
/** A point of the world in a bone's own frame (the bone turns and moves, and does not scale). */
export function toLocal(m: M4, p: V3): V3 {
	const x = p[0] - m[12];
	const y = p[1] - m[13];
	const z = p[2] - m[14];
	return [m[0] * x + m[1] * y + m[2] * z, m[4] * x + m[5] * y + m[6] * z, m[8] * x + m[9] * y + m[10] * z];
}
/** How far a point (x, y, z) in the body's frame is from the barrel (its neck and the dial on its chest too): negative inside. */
function barrelDistXYZ(x: number, y: number, z: number): number {
	const lathe = latheDist(BARREL_PROFILE, Math.hypot(x, z), y);
	// (The dial: a short drum standing out of the chest.)
	const dial = Math.hypot(x - 0.3, y - 0.42, z) - 0.062;
	return Math.min(lathe, dial);
}
/** How far a point in the body's frame is from the barrel (its neck and the dial on its chest too): negative inside. */
export function barrelDist(q: V3): number {
	return barrelDistXYZ(q[0], q[1], q[2]);
}
/** How far a point (x, y, z) in the head's frame is from the head's dome and its ears. */
function headDistXYZ(qx: number, qy: number, qz: number): number {
	const x = qx - HEAD_AT[0];
	const y = qy - HEAD_AT[1];
	const z = qz - HEAD_AT[2];
	const k0 = Math.hypot(x / HEAD_HALF[0], y / HEAD_HALF[1], z / HEAD_HALF[2]);
	const k1 = Math.hypot(x / HEAD_HALF[0] ** 2, y / HEAD_HALF[1] ** 2, z / HEAD_HALF[2] ** 2);
	const dome = k1 > 0 ? (k0 * (k0 - 1)) / k1 : -HEAD_HALF[1];
	const ear = latheDist(EAR_PROFILE, Math.hypot(x, y), Math.abs(z));
	return Math.min(dome, ear);
}
/** How far a point in the head's frame is from the head's dome and its ears. */
export function headDist(q: V3): number {
	return headDistXYZ(q[0], q[1], q[2]);
}
/** How far a point in the aerial's frame is from its wire and the ball on it. */
export function aerialDist(q: V3, len: number): number {
	const t = Math.min(len, Math.max(-0.03, q[1]));
	return Math.min(Math.hypot(q[0], q[1] - t, q[2]) - 0.012, Math.hypot(q[0], q[1] - len - 0.02, q[2]) - 0.045);
}

/**
 * An arm as balls down its length, in its two bones' frames: [which bone (0 upper, 1 forearm), how far down it, the
 * ball's radius, what it is called]. Close enough together that nothing as round as the head or the barrel gets
 * between two of them by more than a millimetre. (The first hand's breadth of the upper arm is the shoulder joint,
 * which sits in the barrel's side. The hand's mesh sits 8 mm off the forearm's line, toward the way it folds: its two
 * balls are on the line and 8 mm the bigger, so that the solve, which knows the arm by its places alone, and the
 * check, which has its bones, measure one arm.)
 */
export const ARM_BALLS: readonly (readonly [bone: number, down: number, r: number, name: string])[] = [
	[0, 0.1, 0.061, 'upper arm'],
	[0, 0.15, 0.06, 'upper arm'],
	[1, 0, 0.064, 'elbow'],
	[1, 0.06, 0.056, 'forearm'],
	[1, 0.12, 0.055, 'forearm'],
	[1, 0.19, 0.078, 'hand'],
	[1, 0.24, 0.076, 'hand'],
];
export type SelfRoom = { part: string; against: string; room: number };
/**
 * The robot against itself, from its bones: for each part of each arm (upper arm, elbow, forearm, hand) and each
 * thing it could be in (its head, an ear counted with it; its aerial; its barrel; its other arm), the least room
 * between them: negative when one is in the other.
 */
export function robotSelf(bones: M4[], aerialLen: number): SelfRoom[] {
	const out: SelfRoom[] = [];
	const arms = [[ABONE.robotArmL, ABONE.robotForeL], [ABONE.robotArmR, ABONE.robotForeR]].map((b) => ARM_BALLS.map(([bone, down, r, name]) => ({ p: xform(bones[b[bone]], [0, -down, 0]), r, name })));
	const least = new Map<string, SelfRoom>();
	const note = (part: string, against: string, room: number) => {
		const key = `${part}|${against}`;
		const was = least.get(key);
		if (!was) least.set(key, { part, against, room });
		else if (room < was.room) was.room = room;
	};
	arms.forEach((balls, i) => {
		const side = i ? 'R' : 'L';
		for (const b of balls) {
			note(`${b.name} ${side}`, 'barrel', barrelDist(toLocal(bones[ABONE.robotBody], b.p)) - b.r);
			note(`${b.name} ${side}`, 'head', headDist(toLocal(bones[ABONE.robotHead], b.p)) - b.r);
			note(`${b.name} ${side}`, 'aerial', aerialDist(toLocal(bones[ABONE.robotAerial], b.p), aerialLen) - b.r);
			if (i === 0) for (const o of arms[1]) note(`${b.name} L`, `${o.name} R`, Math.hypot(b.p[0] - o.p[0], b.p[1] - o.p[1], b.p[2] - o.p[2]) - b.r - o.r);
		}
	});
	for (const v of least.values()) out.push(v);
	return out;
}

/**
 * How much of a hand the eye sees past the robot's own barrel and head (its ears with it): of five points over the
 * hand's face toward the eye (its middle and four a little in from its edge), the share from which a line to the eye
 * (`toEye`, a unit vector: the picture's camera is fixed) gets out without going into either. 1 all of it, 0 none.
 * `side`: -1 left, 1 right; `bones` as rig.ts `robotBones` leaves them.
 */
export function handShown(bones: M4[], side: number, toEye: V3): number {
	const fore = bones[side < 0 ? ABONE.robotForeL : ABONE.robotForeR];
	const body = bones[ABONE.robotBody];
	const head = bones[ABONE.robotHead];
	const c = xform(fore, [0.008, -0.215, 0]);
	// (Two directions across the line of sight.)
	const ax: V3 = Math.abs(toEye[1]) < 0.9 ? [toEye[2], 0, -toEye[0]] : [1, 0, 0];
	const al = Math.hypot(ax[0], ax[1], ax[2]);
	const u: V3 = [ax[0] / al, ax[1] / al, ax[2] / al];
	const v: V3 = [toEye[1] * u[2] - toEye[2] * u[1], toEye[2] * u[0] - toEye[0] * u[2], toEye[0] * u[1] - toEye[1] * u[0]];
	const r = 0.045;
	let seen = 0;
	for (const [a, b] of [[0, 0], [1, 0], [-1, 0], [0, 1], [0, -1]]) {
		let p: V3 = [c[0] + (u[0] * a + v[0] * b) * r, c[1] + (u[1] * a + v[1] * b) * r, c[2] + (u[2] * a + v[2] * b) * r];
		let open = true;
		// (Marched toward the eye by as far as the nearest of the two lets it go each time.)
		for (let gone = 0, n = 0; gone < 1.8 && n < 90; n++) {
			const d = Math.min(barrelDist(toLocal(body, p)), headDist(toLocal(head, p)));
			if (d < 0) {
				open = false;
				break;
			}
			const s = Math.max(0.9 * d, 0.004);
			p = [p[0] + toEye[0] * s, p[1] + toEye[1] * s, p[2] + toEye[2] * s];
			gone += s;
		}
		if (open) seen++;
	}
	return seen / 5;
}

/** The room an arm is given from the robot's own parts when it is put clear of them. */
export const SELF_GAP = 0.008;
const SCR_SELF = new Float64Array(3);
function selfPushXYZ(px: number, py: number, pz: number, R: number, head: M4, others: readonly Ball[]): boolean {
	let x = 0;
	let y = 0;
	let z = 0;
	let hit = false;
	const E = 0.002;
	const d = barrelDistXYZ(px, py, pz) - R;
	if (d < 0) {
		const gx = barrelDistXYZ(px + E, py, pz) - barrelDistXYZ(px - E, py, pz);
		const gy = barrelDistXYZ(px, py + E, pz) - barrelDistXYZ(px, py - E, pz);
		const gz = barrelDistXYZ(px, py, pz + E) - barrelDistXYZ(px, py, pz - E);
		const l = Math.hypot(gx, gy, gz) || 1;
		x -= (d * gx) / l;
		y -= (d * gy) / l;
		z -= (d * gz) / l;
		hit = true;
	}
	const tx = px - head[12];
	const ty = py - head[13];
	const tz = pz - head[14];
	const qx = head[0] * tx + head[1] * ty + head[2] * tz;
	const qy = head[4] * tx + head[5] * ty + head[6] * tz;
	const qz = head[8] * tx + head[9] * ty + head[10] * tz;
	const dh = headDistXYZ(qx, qy, qz) - R;
	if (dh < 0) {
		const gx = headDistXYZ(qx + E, qy, qz) - headDistXYZ(qx - E, qy, qz);
		const gy = headDistXYZ(qx, qy + E, qz) - headDistXYZ(qx, qy - E, qz);
		const gz = headDistXYZ(qx, qy, qz + E) - headDistXYZ(qx, qy, qz - E);
		const l = Math.hypot(gx, gy, gz) || 1;
		// (The way out, turned from the head's frame to the body's.)
		const k = -dh / l;
		x += (head[0] * gx + head[4] * gy + head[8] * gz) * k;
		y += (head[1] * gx + head[5] * gy + head[9] * gz) * k;
		z += (head[2] * gx + head[6] * gy + head[10] * gz) * k;
		hit = true;
	}
	for (let i = 0; i < others.length; i++) {
		const b = others[i];
		const ox = px + x - b.p[0];
		const oy = py + y - b.p[1];
		const oz = pz + z - b.p[2];
		const l = Math.hypot(ox, oy, oz);
		if (l >= R + b.r || l < 1e-6) continue;
		const k = (R + b.r - l) / l;
		x += ox * k;
		y += oy * k;
		z += oz * k;
		hit = true;
	}
	if (!hit) return false;
	SCR_SELF[0] = x;
	SCR_SELF[1] = y;
	SCR_SELF[2] = z;
	return true;
}
/** How far a ball of radius `R` at `p` (the body's frame) must move to be out of the barrel, the head (`head`: its bone in the body's frame) and `others` (balls, as the other arm's): null if it is out. */
export function selfPush(p: V3, R: number, head: M4, others: readonly Ball[]): V3 | null {
	return selfPushXYZ(p[0], p[1], p[2], R, head, others) ? [SCR_SELF[0], SCR_SELF[1], SCR_SELF[2]] : null;
}
/**
 * An arm put clear of the robot's own body, by construction: the hand place and the elbow asked for (`want`, that
 * side's, in the body's frame) are solved as a two-bone arm, and wherever a ball of it would be in the barrel, the
 * head or the other arm, the hand and the elbow's side are moved out by so much and it is solved again. What comes
 * back is an arm of the right lengths with `SELF_GAP` round every part of it (or as near as a few rounds get), and
 * how far its hand was moved to make it so (0: the pose asked for was clear as it stood).
 */
/** The least room an arm placed so (in the body's frame) has from the robot's barrel, head and `others` (the other arm): negative inside. */
export function armRoom(side: number, r: Reach, head: M4, others: readonly Ball[]): number {
	const sx = RB.shoulder[0];
	const sy = RB.shoulder[1];
	const sz = side * RB.shoulder[2];
	let least = Infinity;
	for (let bi = 0; bi < ARM_BALLS.length; bi++) {
		const [bone, down, rad] = ARM_BALLS[bi];
		const t = down / (bone ? RB.fore : RB.upper);
		const ax = bone ? r.elbow[0] : sx;
		const ay = bone ? r.elbow[1] : sy;
		const az = bone ? r.elbow[2] : sz;
		const bx = bone ? r.hand[0] : r.elbow[0];
		const by = bone ? r.hand[1] : r.elbow[1];
		const bz = bone ? r.hand[2] : r.elbow[2];
		const px = ax + (bx - ax) * t;
		const py = ay + (by - ay) * t;
		const pz = az + (bz - az) * t;
		const tx = px - head[12];
		const ty = py - head[13];
		const tz = pz - head[14];
		const qx = head[0] * tx + head[1] * ty + head[2] * tz;
		const qy = head[4] * tx + head[5] * ty + head[6] * tz;
		const qz = head[8] * tx + head[9] * ty + head[10] * tz;
		least = Math.min(least, barrelDistXYZ(px, py, pz) - rad, headDistXYZ(qx, qy, qz) - rad);
		for (let oi = 0; oi < others.length; oi++) {
			const o = others[oi];
			least = Math.min(least, Math.hypot(px - o.p[0], py - o.p[1], pz - o.p[2]) - rad - o.r);
		}
	}
	return least;
}
export function armClear(side: number, want: Reach, head: M4, others: readonly Ball[], swivel = true): { reach: Reach; moved: number } {
	const sx = RB.shoulder[0];
	const sy = RB.shoulder[1];
	const sz = side * RB.shoulder[2];
	let hand: V3 = [want.hand[0], want.hand[1], want.hand[2]];
	let pole: V3 = [want.elbow[0] - sx, want.elbow[1] - sy, want.elbow[2] - sz];
	let r = elbowAt(side, hand, pole);
	for (let it = 0; it < 8; it++) {
		let hx = 0;
		let hy = 0;
		let hz = 0;
		let ex = 0;
		let ey = 0;
		let ez = 0;
		let nh = 0;
		let ne = 0;
		for (let bi = 0; bi < ARM_BALLS.length; bi++) {
			const [bone, down, rad] = ARM_BALLS[bi];
			const t = down / (bone ? RB.fore : RB.upper);
			const ax = bone ? r.elbow[0] : sx;
			const ay = bone ? r.elbow[1] : sy;
			const az = bone ? r.elbow[2] : sz;
			const bx = bone ? r.hand[0] : r.elbow[0];
			const by = bone ? r.hand[1] : r.elbow[1];
			const bz = bone ? r.hand[2] : r.elbow[2];
			if (!selfPushXYZ(ax + (bx - ax) * t, ay + (by - ay) * t, az + (bz - az) * t, rad + SELF_GAP, head, others)) continue;
			// (A ball of the forearm is moved by the hand and by the elbow, as it lies between them; one of the upper
			// arm by the elbow, and a little by the hand, for where the elbow alone cannot get it out.)
			const toHand = bone ? Math.min(1, t * 1.3) : 0.25;
			const toElbow = bone ? 1 - t : 1;
			if (toHand > 0.01) {
				hx += SCR_SELF[0] * toHand;
				hy += SCR_SELF[1] * toHand;
				hz += SCR_SELF[2] * toHand;
				nh++;
			}
			if (toElbow > 0.01) {
				ex += SCR_SELF[0] * toElbow;
				ey += SCR_SELF[1] * toElbow;
				ez += SCR_SELF[2] * toElbow;
				ne++;
			}
		}
		if (!nh && !ne) break;
		const kh = nh ? 1.2 / nh : 0;
		const ke = ne ? 1.2 / ne : 0;
		hand = [r.hand[0] + hx * kh, r.hand[1] + hy * kh, r.hand[2] + hz * kh];
		pole = [r.elbow[0] + ex * ke * 2 - sx, r.elbow[1] + ey * ke * 2 - sy, r.elbow[2] + ez * ke * 2 - sz];
		r = elbowAt(side, hand, pole);
	}
	if (swivel && armRoom(side, r, head, others) < 0) r = armSwivel(side, r, head, others);
	return { reach: r, moved: Math.hypot(r.hand[0] - want.hand[0], r.hand[1] - want.hand[1], r.hand[2] - want.hand[2]) };
}
/**
 * An arm the pushes leave in itself (a hand before its chest at its shoulders' height, the body bowed: its parts push
 * the elbow and the hand opposite ways, and neither gets out) is put clear another way: the hand kept, the elbow turned
 * round the line from shoulder to hand, the least way that frees it (`SWIVEL`, either way, nearest first: the arm
 * moves on from where it was, not over to some other pose). Where no turn frees it, the hand is
 * carried out to its own side by as little as lets one (at most `SWIVEL_OUT`).
 */
function armSwivel(side: number, r: Reach, head: M4, others: readonly Ball[]): Reach {
	const s: V3 = [RB.shoulder[0], RB.shoulder[1], side * RB.shoulder[2]];
	const turned = (hand: V3, by: number): Reach => {
		const el = elbowAt(side, hand, [r.elbow[0] - s[0], r.elbow[1] - s[1], r.elbow[2] - s[2]]);
		// (Rodrigues: the elbow's offset from the shoulder, turned `by` about the unit line to the hand.)
		let nx = el.hand[0] - s[0];
		let ny = el.hand[1] - s[1];
		let nz = el.hand[2] - s[2];
		const l = Math.hypot(nx, ny, nz) || 1;
		nx /= l;
		ny /= l;
		nz /= l;
		const vx = el.elbow[0] - s[0];
		const vy = el.elbow[1] - s[1];
		const vz = el.elbow[2] - s[2];
		const c = Math.cos(by);
		const sn = Math.sin(by);
		const d = (nx * vx + ny * vy + nz * vz) * (1 - c);
		return {
			hand: el.hand,
			elbow: [s[0] + vx * c + (ny * vz - nz * vy) * sn + nx * d, s[1] + vy * c + (nz * vx - nx * vz) * sn + ny * d, s[2] + vz * c + (nx * vy - ny * vx) * sn + nz * d],
		};
	};
	// (The least turn that frees it with the hand carried `out`, or null.)
	const freed = (out: number): Reach | null => {
		const hand: V3 = [r.hand[0], r.hand[1], r.hand[2] + side * out];
		for (const by of SWIVEL) {
			const t = turned(hand, by);
			if (armRoom(side, t, head, others) >= 0) return t;
		}
		return null;
	};
	const here = freed(0);
	if (here) return here;
	// (Carried out by as little as frees it, to a millimetre: found by halving, so that as the hand's want moves the
	// carry does smoothly, not by steps.)
	let lo = 0;
	let hi = SWIVEL_OUT;
	let got = freed(hi);
	if (!got) return r;
	while (hi - lo > 0.001) {
		const mid = (lo + hi) / 2;
		const t = freed(mid);
		if (t) {
			hi = mid;
			got = t;
		} else lo = mid;
	}
	return got;
}
/** How far out to its side `armSwivel` may carry a hand (metres). */
const SWIVEL_OUT = 0.3;
/** The turns `armSwivel` tries an elbow at, nearest first (radians). */
const SWIVEL: readonly number[] = [0, 0.1, -0.1, 0.2, -0.2, 0.3, -0.3, 0.45, -0.45, 0.6, -0.6, 0.8, -0.8, 1.0, -1.0, 1.3, -1.3, 1.6, -1.6];

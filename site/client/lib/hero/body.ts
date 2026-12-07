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
import { ABONE, FX, type FoxPoints, RB, type Reach, type RobotPoints, type SwivelCircle, TAIL_LINK, TAIL_RS, buildSwivelCircle, elbowAt, swivelAngleOf, swivelElbow, wrapAngle } from './rig';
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
const SCR_AIM = new Float64Array(8);
const SCR_TARGET = new Float64Array(8);
const SCR_ANCHOR = new Float64Array(8);
const SCR_PUSH_BASE = new Float64Array(8);
const SCR_PUSH_DST = new Float64Array(8);
const SCR_A = new Float64Array(64);
const SCR_RHS = new Float64Array(8);
const SCR_X = new Float64Array(8);
const SCR_TH: number[] = [];
const SCR_POSED: number[] = [];
const SCR_CAND: number[] = [];
const SCR_PROBE: number[] = [];
const SCR_ALT: number[] = [];
let SCR_POSED_XYZ = new Float64Array(256 * 3);
let SCR_C_IDX = new Int32Array(256);
let SCR_C_NX = new Float64Array(256);
let SCR_C_NY = new Float64Array(256);
let SCR_C_NZ = new Float64Array(256);
let SCR_C_RR = new Float64Array(256);
let SCR_C_RP = new Float64Array(256);
let SCR_J = new Float64Array(256 * 8);

/** $C^1$ quadratic cushion band: hard clearance `CUSHION_M0` (3 mm) and outer cushion onset `CUSHION_M1` (12 mm). */
const CUSHION_M0 = 0.003;
const CUSHION_M1 = 0.012;
const CUSHION_W = CUSHION_M1 - CUSHION_M0;
/** Pose-restoring spring ratio relative to each joint's `stiff` inside the Gauss-Newton equilibrium solve. */
const POSE_SPRING = 0.12;
/** Maximum workspace offset acceleration per step (8.5 mm < `POP` 12 mm) while clear of obstacles. */
const ACCEL_MAX = 0.0085;
/** Penetration threshold (measured against 2 mm skin) above which safety relaxation yields upward toward the clear solve. */
const SAFE_PEN = 0.0015;

/**
 * A few joints that give way: a tail, a neck, an arm. Its angles are the unknowns, so its lengths hold by
 * construction. Each step solves a single $C^1$ energy balancing a quadratic obstacle cushion `[3 mm, 18 mm]` against
 * a pose-restoring spring (giving a unique smooth equilibrium with zero hold/release chatter), then advances from an
 * offset-velocity-continuous anchor under a hard workspace offset-acceleration cap (`8.5 mm < POP`), relaxing upward
 * only when actual penetration exceeds `1.5 mm`.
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
	/** Previous joint give-way offset (`ang - posed`) and its per-step velocity (fixed length `stiff.length`). */
	private readonly prevOffJ: Float64Array;
	private readonly vel: Float64Array;
	/** Previous two workspace offsets `drawn - posed` (`off1` = t-1, `off2` = t-2, length `3*m`, reused in place). */
	private off1: Float64Array | null = null;
	private off2: Float64Array | null = null;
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
	 * step, metres.
	 */
	constructor(
		private readonly stiff: readonly number[],
		private readonly reach = 0.08,
	) {
		this.prevOffJ = new Float64Array(stiff.length);
		this.vel = new Float64Array(stiff.length);
	}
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
		this.deep = 0;
		this.tight = 0;
		this.other = null;
		this.prevOffJ.fill(0);
		this.vel.fill(0);
		this.off1 = null;
		this.off2 = null;
	}
	/**
	 * A step. `posed`: the angles the pose asks for. `lo`, `hi`: the joints' limits. `at`: the points for a set of
	 * angles. `out`: how far point `j` at `p` must move to be clear (null: clear), with `slack` metres to spare.
	 * `crowd`: whether anything is near enough to matter (with nothing near it goes back to the pose and lets go).
	 * `shift`: how far its root went this step, which its points may go besides. `alts`: other ways to hold itself,
	 * to take to when it is squeezed where it lies and bending further does not free it (a tail held up). `toward`: a
	 * step's way from its angles toward the pose's, for a rig whose angles turn about one line somewhere (an arm:
	 * robot.ts `ARM_TOWARD`); else the pose spring pulls straight to `goal`.
	 * Returns the angles, or null for the pose's own.
	 */
	fit(posed: readonly number[], lo: readonly number[], hi: readonly number[], at: (a: number[]) => V3[], out: (p: V3, j: number, slack: number) => V3 | null, crowd: boolean, shift = 0, alts: readonly (readonly number[])[] = [], toward: ((from: readonly number[], to: readonly number[]) => number[]) | null = null): number[] | null {
		const n = posed.length;
		this.lastAt = at;
		this.lastPosed.length = n;
		for (let i = 0; i < n; i++) this.lastPosed[i] = posed[i];
		this.gave = false;
		if (!crowd && !this.ang) {
			if (toward) {
				SCR_POSED.length = n;
				for (let i = 0; i < n; i++) SCR_POSED[i] = posed[i];
				this.pts = at(SCR_POSED);
			} else {
				this.pts = null;
			}
			this.prevOffJ.fill(0);
			this.vel.fill(0);
			this.off1 = null;
			this.off2 = null;
			return null;
		}
		SCR_POSED.length = n;
		for (let i = 0; i < n; i++) SCR_POSED[i] = posed[i];
		const posedPts = at(SCR_POSED);
		const m = posedPts.length;
		if (m * 3 > SCR_POSED_XYZ.length) SCR_POSED_XYZ = new Float64Array(m * 6);
		for (let j = 0; j < m; j++) {
			const pj = posedPts[j];
			const o = j * 3;
			SCR_POSED_XYZ[o] = pj[0];
			SCR_POSED_XYZ[o + 1] = pj[1];
			SCR_POSED_XYZ[o + 2] = pj[2];
		}
		if (this.other) {
			this.otherFor -= 1 + (this.kept ? 0 : shift * 1250);
			if (this.otherFor <= 0 || !crowd) this.other = null;
		}
		// Fast path / smooth release: check whether every posed point clears 7 mm (< SELF_GAP = 8 mm) so poses already
		// cleared by `armClear` never false-activate `Give`, while `relax` still uses the full 12 mm C¹ cushion once active.
		let posedClear = !this.other;
		if (posedClear) {
			for (let j = 0; j < m; j++) {
				if (out(posedPts[j], j, 0.007)) {
					posedClear = false;
					break;
				}
			}
		}
		if (!this.ang && posedClear) {
			this.pts = posedPts;
			this.deep = 0;
			this.tight = 0;
			this.prevOffJ.fill(0);
			this.vel.fill(0);
			this.off1 = null;
			this.off2 = null;
			return null;
		}
		for (let i = 0; i < n; i++) {
			SCR_LOW[i] = Math.min(lo[i], posed[i]);
			SCR_HIGH[i] = Math.max(hi[i], posed[i]);
		}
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
		const goal = this.other ?? posed;
		// Release smoothly to null once posed is clear (even if `crowd` is true, e.g. typing at the desk)
		// and previous give-way joint offset, velocity, and workspace offset have all genuinely vanished.
		// Using `this.prevOffJ` rather than `posed - SCR_START` keeps release invariant to fast posed swings
		// and Euler gimbal-branch flips (`armNear`) when the limb already has zero give-way offset.
		if (posedClear && !this.other) {
			let maxOff = 0;
			let maxVel = 0;
			for (let i = 0; i < n; i++) {
				const d = Math.abs(this.prevOffJ[i]);
				if (d > maxOff) maxOff = d;
				const v = Math.abs(this.vel[i]);
				if (v > maxVel) maxVel = v;
			}
			let maxWOff = 0;
			if (this.off1 && this.off1.length === m * 3) {
				for (let j = 0; j < m; j++) {
					const o = j * 3;
					const w = Math.hypot(this.off1[o], this.off1[o + 1], this.off1[o + 2]);
					if (w > maxWOff) maxWOff = w;
				}
			}
			if (maxOff < 0.003 && maxVel < 0.003 && maxWOff < 0.002) {
				this.drop();
				this.pts = posedPts;
				return null;
			}
		}
		if (toward) {
			let mo = 0;
			for (let i = 0; i < n; i++) {
				const d = Math.abs(goal[i] - SCR_START[i]);
				if (d > mo) mo = d;
			}
			// Only need Cartesian `armToward` when far from `goal` (gimbal-lock zone); within 0.5 rad (or 0.9 rad when
			// `posedClear`) direct `goal` eliminates steady-state lag during fast swings (`powerUp`, `toFox`, `startle`).
			if (mo < (posedClear && !this.other ? 0.9 : 0.5)) {
				for (let i = 0; i < n; i++) SCR_AIM[i] = goal[i];
			} else {
				SCR_CAND.length = n;
				for (let i = 0; i < n; i++) SCR_CAND[i] = SCR_START[i];
				const tw = toward(SCR_CAND, goal);
				for (let i = 0; i < n; i++) SCR_AIM[i] = tw[i];
			}
		} else {
			for (let i = 0; i < n; i++) SCR_AIM[i] = goal[i];
		}
		// Start `relax` from `SCR_START` (clamped gently toward limits), NEVER pre-shoving into obstacles or crossing gimbal lock:
		// the pose spring inside `relax` pulls smoothly toward `SCR_AIM` wherever clear and holds a unique fixed point at equilibrium.
		for (let i = 0; i < n; i++) {
			const v = posedClear && !this.other && !toward ? posed[i] + this.prevOffJ[i] : SCR_START[i];
			SCR_TH[i] = Math.min(Math.max(SCR_HIGH[i], v - 0.15), Math.max(Math.min(SCR_LOW[i], v + 0.15), v));
		}
		SCR_PROBE.length = n;
		const stiff = this.stiff;
		// Minimize E(θ) = ½ Σ r(u_j(θ))² + ½ Σ s_i (θ_i - aim_i)² via Gauss-Newton, where r(u) is the C¹ quadratic
		// cushion on [CUSHION_M0, CUSHION_M1] with smooth steepening inside CUSHION_M0. Mutates `dst` in place.
		const relax = (dst: number[], passes: number, wide = 0, useSpring = true, startPts: V3[] | null = null): { pts: V3[]; pen: number } => {
			const scan = (pts: V3[]): { nc: number; contactE: number; pen: number } => {
				let nc = 0;
				let contactE = 0;
				let pen = 0;
				for (let j = 0; j < m; j++) {
					const d = out(pts[j], j, CUSHION_M1);
					if (!d) continue;
					const u = Math.hypot(d[0], d[1], d[2]);
					if (u <= 1e-7) continue;
					if (u > CUSHION_W) {
						const p0 = u - CUSHION_W;
						if (p0 > pen) pen = p0;
					}
					if (nc >= SCR_C_IDX.length) {
						const cap = SCR_C_IDX.length * 2;
						SCR_C_IDX = new Int32Array(cap);
						SCR_C_NX = new Float64Array(cap);
						SCR_C_NY = new Float64Array(cap);
						SCR_C_NZ = new Float64Array(cap);
						SCR_C_RR = new Float64Array(cap);
						SCR_C_RP = new Float64Array(cap);
					}
					const invU = 1 / u;
					let r: number;
					let rp: number;
					if (u <= CUSHION_W) {
						rp = u / CUSHION_W;
						r = 0.5 * u * rp;
					} else {
						// Linear continuation past CUSHION_M0: C¹ continuous at u = W (r = W/2, r' = 1),
						// and Gauss-Newton step r/r' = u - W/2 pushes the full penetration out in one pass.
						rp = 1;
						r = u - 0.5 * CUSHION_W;
					}
					SCR_C_IDX[nc] = j;
					SCR_C_NX[nc] = d[0] * invU;
					SCR_C_NY[nc] = d[1] * invU;
					SCR_C_NZ[nc] = d[2] * invU;
					SCR_C_RR[nc] = r * rp;
					SCR_C_RP[nc] = rp;
					contactE += r * r;
					nc++;
				}
				return { nc, contactE, pen };
			};
			let curPts = startPts ?? at(dst);
			let scanned = scan(curPts);
			for (let it = 0; it < passes; it++) {
				const nc = scanned.nc;
				if (this.log) {
					this.log(`    pass ${it}: angles ${dst.map((v) => v.toFixed(2)).join(' ')}; contacts ${nc}`);
				}
				if (nc === 0) {
					if (!useSpring) break;
					// When the posed target itself is clear, pull cleanly to `SCR_AIM` (bounded by `ACCEL_MAX` below)
					// so limbs release with zero steady-state tracking lag; otherwise step gently with the pose spring.
					const alpha = posedClear && !this.other ? 0.6 : toward ? 0.45 : POSE_SPRING / (1 + POSE_SPRING);
					let moved = false;
					for (let i = 0; i < n; i++) {
						const hiLim = Math.max(SCR_HIGH[i], SCR_START[i]) + wide;
						const loLim = Math.min(SCR_LOW[i], SCR_START[i]) - wide;
						const diff = (SCR_AIM[i] - dst[i]) * alpha;
						const step = diff > 0.25 ? 0.25 : diff < -0.25 ? -0.25 : diff;
						const nv = Math.min(hiLim, Math.max(loLim, dst[i] + step));
						if (Math.abs(nv - dst[i]) > 1e-4) moved = true;
						dst[i] = nv;
					}
					if (!moved) break;
					curPts = at(dst);
					scanned = scan(curPts);
					continue;
				}
				if (n * nc > SCR_J.length) SCR_J = new Float64Array(n * nc * 2);
				for (let i = 0; i < n; i++) {
					for (let k = 0; k < n; k++) SCR_PROBE[k] = dst[k];
					SCR_PROBE[i] += 0.02;
					const moved = at(SCR_PROBE);
					const base = i * nc;
					for (let c = 0; c < nc; c++) {
						const j = SCR_C_IDX[c];
						const mj = moved[j];
						const pj = curPts[j];
						SCR_J[base + c] =
							(SCR_C_NX[c] * (mj[0] - pj[0]) + SCR_C_NY[c] * (mj[1] - pj[1]) + SCR_C_NZ[c] * (mj[2] - pj[2])) / 0.02;
					}
				}
				for (let i = 0; i < n; i++) {
					const row = i * n;
					const sPose = useSpring ? POSE_SPRING * stiff[i] : 0;
					// LM damping must be small relative to `sPose` so unconstrained DOFs follow `SCR_AIM` cleanly
					// without an artificial drag brake when a single soft cushion contact is active.
					const lm = useSpring ? 0.12 * sPose : stiff[i];
					for (let k = 0; k < n; k++) SCR_A[row + k] = i === k ? lm + sPose : 0;
					SCR_RHS[i] = useSpring ? -sPose * (dst[i] - SCR_AIM[i]) : 0;
				}
				for (let i = 0; i < n; i++) {
					const ji = i * nc;
					for (let k = i; k < n; k++) {
						const jk = k * nc;
						let sum = 0;
						for (let c = 0; c < nc; c++) {
							const rp = SCR_C_RP[c];
							sum += rp * rp * SCR_J[ji + c] * SCR_J[jk + c];
						}
						SCR_A[i * n + k] += sum;
						if (k !== i) SCR_A[k * n + i] += sum;
					}
					let rsum = 0;
					for (let c = 0; c < nc; c++) rsum += SCR_J[ji + c] * SCR_C_RR[c];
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
				const maxStep = useSpring ? 0.24 : 0.1;
				const k0 = most > maxStep ? maxStep / most : 1;
				// Compute current energy E(θ) = ½ Σ r² + ½ Σ sPose (θ - aim)² so backtracking prevents active-set oscillation.
				let curE = scanned.contactE;
				if (useSpring) {
					for (let i = 0; i < n; i++) {
						const dd = dst[i] - SCR_AIM[i];
						curE += POSE_SPRING * stiff[i] * dd * dd;
					}
				}
				// Save current angles in `SCR_PROBE` while trying full step (then half-step on overshoot), reusing the scanned contacts for the next pass.
				for (let i = 0; i < n; i++) SCR_PROBE[i] = dst[i];
				let stepScale = k0;
				let nextPts = curPts;
				let nextScanned = scanned;
				for (let bt = 0; bt < 2; bt++) {
					for (let i = 0; i < n; i++) {
						const hiLim = Math.max(SCR_HIGH[i], SCR_START[i]) + wide;
						const loLim = Math.min(SCR_LOW[i], SCR_START[i]) - wide;
						dst[i] = Math.min(hiLim, Math.max(loLim, SCR_PROBE[i] + SCR_X[i] * stepScale));
					}
					nextPts = at(dst);
					nextScanned = scan(nextPts);
					if (bt === 1) break;
					let nextE = nextScanned.contactE;
					if (useSpring) {
						for (let i = 0; i < n; i++) {
							const dd = dst[i] - SCR_AIM[i];
							nextE += POSE_SPRING * stiff[i] * dd * dd;
						}
					}
					if (nextE <= curE + 1e-9) break;
					stepScale *= 0.45;
				}
				curPts = nextPts;
				scanned = nextScanned;
				if (most * stepScale < 1e-4) break;
			}
			return { pts: curPts, pen: scanned.pen };
		};
		// Helper: worst penetration measured against 2 mm skin (pen > 0.0015 means clearance < 0.5 mm) and 3 mm clearance.
		const penOf = (cp: V3[], slack: number): number => {
			let deep = 0;
			for (let j = 0; j < m; j++) {
				const d = out(cp[j], j, slack);
				if (d) {
					const dd = Math.hypot(d[0], d[1], d[2]);
					if (dd > deep) deep = dd;
				}
			}
			return deep;
		};
		// 1. Solve the C¹ cushion + pose-spring equilibrium (and fold past joint limits if clearance drops below 3 mm).
		let targetPts = relax(SCR_TH, 6, 0, true).pts;
		let targetPen = penOf(targetPts, CUSHION_M0);
		let folded = false;
		if (targetPen > SAFE_PEN) {
			SCR_CAND.length = n;
			for (let i = 0; i < n; i++) SCR_CAND[i] = SCR_TH[i];
			const fp = relax(SCR_CAND, 10, 0.9, true, targetPts).pts;
			const fPen = penOf(fp, CUSHION_M0);
			this.log?.(`    past its joints' limits: ${(fPen * 1000).toFixed(1)} mm in`);
			if (fPen + 0.001 < targetPen) {
				for (let i = 0; i < n; i++) SCR_TH[i] = SCR_CAND[i];
				targetPts = fp;
				targetPen = fPen;
				folded = true;
			}
		}
		for (let i = 0; i < n; i++) SCR_TARGET[i] = SCR_TH[i];
		// 2. Acceleration-bounded step from the offset-velocity-continuous anchor.
		//    By the triangle inequality, |Δ²(drawn)| - |Δ²(posed)| <= |Δ²(drawn - posed)| <= ACCEL_MAX < POP (12 mm).
		//    Both `moved = |Δe|` and `acc = |Δ²e|` live in the give-way offset frame `e = drawn - posed`, so fast posed
		//    motion (tail wags, hand sweeps) never hits a false braking cliff when grazing a soft contact.
		const allowed = this.reach + shift;
		const hasOff1 = this.off1 !== null && this.off1.length === m * 3;
		const hasOff2 = this.off2 !== null && this.off2.length === m * 3;
		const o1 = hasOff1 ? this.off1! : null;
		const o2 = hasOff2 ? this.off2! : null;
		const metric = (cp: V3[]): { acc: number; moved: number } => {
			let acc = 0;
			let moved = 0;
			for (let j = 0; j < m; j++) {
				const cj = cp[j];
				const k = j * 3;
				const dx = cj[0] - SCR_POSED_XYZ[k];
				const dy = cj[1] - SCR_POSED_XYZ[k + 1];
				const dz = cj[2] - SCR_POSED_XYZ[k + 2];
				const o1x = o1 ? o1[k] : 0;
				const o1y = o1 ? o1[k + 1] : 0;
				const o1z = o1 ? o1[k + 2] : 0;
				const dm = Math.hypot(dx - o1x, dy - o1y, dz - o1z);
				if (dm > moved) moved = dm;
				const px = 2 * o1x - (o2 ? o2[k] : 0);
				const py = 2 * o1y - (o2 ? o2[k + 1] : 0);
				const pz = 2 * o1z - (o2 ? o2[k + 2] : 0);
				const da = Math.hypot(dx - px, dy - py, dz - pz);
				if (da > acc) acc = da;
			}
			return { acc, moved };
		};
		let pts = targetPts;
		const tMet = metric(targetPts);
		this.log?.(`    target: pen ${(targetPen * 1000).toFixed(1)} mm, acc ${(tMet.acc * 1000).toFixed(1)} mm, moved ${(tMet.moved * 1000).toFixed(1)}/${(allowed * 1000).toFixed(0)} mm`);
		const reachLimit = allowed;
		if (tMet.acc > ACCEL_MAX || tMet.moved > reachLimit) {
			// Critically damped offset-frame anchor: moves WITH `posed` while keeping previous give-way offset + damped
			// offset momentum strictly TOWARD `eTarget` (never fighting posed key-taps and never overshooting equilibrium).
			SCR_CAND.length = n;
			const wideLim = folded ? 0.9 : 0;
			if (this.ang) {
				let branchJump = false;
				if (toward) {
					for (let i = 0; i < n; i++) {
						if (Math.abs(SCR_AIM[i] - posed[i]) > 0.8) {
							branchJump = true;
							break;
						}
					}
				}
				if (branchJump) {
					for (let i = 0; i < n; i++) SCR_ANCHOR[i] = SCR_START[i];
				} else {
					for (let i = 0; i < n; i++) {
						const ePrev = this.prevOffJ[i];
						const eTarget = SCR_TARGET[i] - posed[i];
						const de = eTarget - ePrev;
						const v = this.vel[i];
						// β = 0.85 gives natural terminal velocity a_max/(1-β) ≈ 56 mm/frame when accelerating toward `de`,
						// and smooth 0.5x braking (never an instant-stop cliff) if `de` reverses mid-swing.
						const extrap = v * de > 0 ? (Math.abs(v) * 0.85 < Math.abs(de) ? v * 0.85 : de) : v * 0.5;
						const hiLim = Math.max(SCR_HIGH[i], SCR_START[i]) + wideLim;
						const loLim = Math.min(SCR_LOW[i], SCR_START[i]) - wideLim;
						SCR_ANCHOR[i] = Math.min(hiLim, Math.max(loLim, posed[i] + ePrev + extrap));
						SCR_CAND[i] = SCR_ANCHOR[i];
					}
					const predPts = at(SCR_CAND);
					const predMet = metric(predPts);
					const predPen = penOf(predPts, CUSHION_M0);
					for (let i = 0; i < n; i++) SCR_CAND[i] = SCR_START[i];
					const startPts = at(SCR_CAND);
					const startMet = metric(startPts);
					let startPen = -1;
					const getStartPen = () => (startPen < 0 ? (startPen = penOf(startPts, CUSHION_M0)) : startPen);
					// Never let velocity extrapolation shove the anchor into the cushion (`> SAFE_PEN`) worse than `SCR_START`:
					// first try `posed + ePrev` (no extrapolation), accepted as long as it stays out of the solid (`<= CUSHION_M0`).
					if (startMet.acc < predMet.acc || predMet.moved > allowed || (predPen > SAFE_PEN && predPen > getStartPen() + 0.0005)) {
						for (let i = 0; i < n; i++) {
							const hiLim = Math.max(SCR_HIGH[i], SCR_START[i]) + wideLim;
							const loLim = Math.min(SCR_LOW[i], SCR_START[i]) - wideLim;
							SCR_CAND[i] = Math.min(hiLim, Math.max(loLim, posed[i] + this.prevOffJ[i]));
						}
						const basePts = at(SCR_CAND);
						const baseMet = metric(basePts);
						const basePen = penOf(basePts, CUSHION_M0);
						if (baseMet.acc <= startMet.acc && baseMet.moved <= allowed && (basePen <= CUSHION_M0 + 0.002 || basePen <= getStartPen() + 0.0005)) {
							for (let i = 0; i < n; i++) SCR_ANCHOR[i] = SCR_CAND[i];
						} else {
							for (let i = 0; i < n; i++) SCR_ANCHOR[i] = SCR_START[i];
						}
					}
				}
			} else {
				for (let i = 0; i < n; i++) SCR_ANCHOR[i] = posed[i];
			}
			const sMax = tMet.moved > reachLimit ? Math.min(1, (reachLimit / tMet.moved) * 0.98) : 1;
			let s = Math.min(sMax, tMet.acc > ACCEL_MAX ? (ACCEL_MAX / tMet.acc) * 0.95 : 1);
			s = Math.max(0, Math.min(1, s));
			const evalAt = (frac: number): V3[] => {
				for (let i = 0; i < n; i++) SCR_CAND[i] = SCR_ANCHOR[i] + (SCR_TARGET[i] - SCR_ANCHOR[i]) * frac;
				return at(SCR_CAND);
			};
			let cp = evalAt(s);
			let cm = metric(cp);
			// Refine `s` once (either tighten if over cap, or widen up to `sMax` if well below cap so catch-up doesn't crawl).
			if ((cm.acc > ACCEL_MAX || cm.moved > reachLimit) && s > 0.02) {
				const shrink = Math.min(
					cm.acc > ACCEL_MAX ? (ACCEL_MAX / cm.acc) * 0.92 : 1,
					cm.moved > reachLimit ? (reachLimit / cm.moved) * 0.92 : 1,
				);
				s *= Math.max(0, Math.min(1, shrink));
				cp = evalAt(s);
				cm = metric(cp);
			} else {
				for (let grow = 0; grow < 3 && cm.acc < ACCEL_MAX * 0.72 && s < sMax - 0.02 && tMet.acc > cm.acc + 1e-4; grow++) {
					const sTry = Math.min(sMax, s + ((ACCEL_MAX * 0.9 - cm.acc) / (tMet.acc - cm.acc)) * (1 - s));
					if (sTry <= s + 0.01) break;
					const tp = evalAt(sTry);
					const tm = metric(tp);
					if (tm.acc <= ACCEL_MAX && tm.moved <= reachLimit) {
						s = sTry;
						cp = tp;
						cm = tm;
					} else {
						for (let i = 0; i < n; i++) SCR_CAND[i] = SCR_ANCHOR[i] + (SCR_TARGET[i] - SCR_ANCHOR[i]) * s;
						break;
					}
				}
			}
			// Safety relaxation: ONLY when clearance drops below 1.5 mm (`penOf(cp, CUSHION_M0) > SAFE_PEN`).
			// 1) Push locally out of penetration at `s`, then bisect `b ∈ [0, 1]` between `s` and `pushed` to find the
			//    SMALLEST `b` achieving `pen <= tol`.
			// 2) Only if still penetrating and `target` is meaningfully safer (> 1 mm better), bisect `s` upward for the
			//    SMALLEST `mid` achieving `pen <= tol` (staying within `allowed * 1.2` unless deeply penetrating > 1 mm
			//    inside the actual solid, i.e. `cPen > CUSHION_M0 + 0.001`).
			let cPen = penOf(cp, CUSHION_M0);
			if (cPen > SAFE_PEN) {
				// Scale allowed safety displacement smoothly with actual solid penetration (`cPen - CUSHION_M0`):
				// enough to escape deep penetrations (e.g. 48 mm) while never teleporting 140–200 mm to clear a 5 mm graze.
				const deepPen = cPen > CUSHION_M0 + 0.004;
				const tol = cPen > CUSHION_M0 + 0.008 ? CUSHION_M0 : SAFE_PEN;
				const moveCap = deepPen ? allowed + Math.max(0, cPen - CUSHION_M0 - 0.002) * 1.25 : allowed;
				for (let i = 0; i < n; i++) {
					const base = SCR_ANCHOR[i] + (SCR_TARGET[i] - SCR_ANCHOR[i]) * s;
					SCR_PUSH_BASE[i] = base;
					SCR_CAND[i] = base;
					SCR_TH[i] = base;
				}
				const pushed = relax(SCR_CAND, 6, wideLim, false, cp).pts;
				const pPen = penOf(pushed, CUSHION_M0);
				if (pPen < cPen) {
					for (let i = 0; i < n; i++) SCR_PUSH_DST[i] = SCR_CAND[i];
					let bestPts = cp;
					let bestPen = cPen;
					const pMet = metric(pushed);
					const pValid = pMet.moved <= moveCap && pMet.acc <= moveCap;
					if (pValid) {
						bestPts = pushed;
						bestPen = pPen;
						for (let i = 0; i < n; i++) SCR_TH[i] = SCR_PUSH_DST[i];
					}
					if (pPen <= tol || !pValid) {
						let loB = 0;
						let hiB = 1;
						for (let step = 0; step < 5; step++) {
							const mid = (loB + hiB) * 0.5;
							for (let i = 0; i < n; i++) SCR_CAND[i] = SCR_PUSH_BASE[i] + (SCR_PUSH_DST[i] - SCR_PUSH_BASE[i]) * mid;
							const mp = at(SCR_CAND);
							const mPen = penOf(mp, CUSHION_M0);
							const mMet = metric(mp);
							const mValid = mMet.moved <= moveCap && mMet.acc <= moveCap;
							if (mValid) {
								if (mPen <= tol || (bestPen > tol && mPen < bestPen)) {
									bestPts = mp;
									bestPen = mPen;
									for (let i = 0; i < n; i++) SCR_TH[i] = SCR_CAND[i];
								}
								if (mPen <= tol) hiB = mid;
								else loB = mid;
							} else {
								hiB = mid;
							}
						}
					}
					cp = bestPts;
					cPen = bestPen;
				}
				for (let i = 0; i < n; i++) SCR_CAND[i] = SCR_TH[i];
				const tWorst = Math.max(tMet.moved, tMet.acc);
				const upperS = tWorst > moveCap ? Math.min(1, (moveCap / tWorst) * 0.98) : 1;
				// Only jump along `[s, upperS]` toward a distant `targetPts` when actually entering the solid (`cPen > CUSHION_M0`),
				// and bisect just to clear the solid (`jumpTol >= CUSHION_M0`), never trading a 35 mm pop for extra cushion.
				if (cPen > CUSHION_M0 && targetPen + 0.001 < cPen && upperS > s + 0.01) {
					const jumpTol = CUSHION_M0;
					let bestS = s;
					let bestPts = cp;
					let bestPen = cPen;
					if (upperS >= 0.999 && tMet.moved <= moveCap && tMet.acc <= moveCap && targetPen < bestPen) {
						bestS = 1;
						bestPts = targetPts;
						bestPen = targetPen;
						for (let i = 0; i < n; i++) SCR_TH[i] = SCR_TARGET[i];
					}
					let loS = s;
					let hiS = upperS;
					for (let step = 0; step < 5; step++) {
						const mid = loS + (hiS - loS) * 0.5;
						let mp = evalAt(mid);
						let mPen = penOf(mp, CUSHION_M0);
						if (mPen > jumpTol && targetPen > jumpTol) {
							mp = relax(SCR_CAND, 3, wideLim, false, mp).pts;
							mPen = penOf(mp, CUSHION_M0);
						}
						const mMet = metric(mp);
						const valid = mMet.moved <= moveCap && mMet.acc <= moveCap;
						if (valid) {
							const safer = mPen <= jumpTol ? bestPen > jumpTol || mid < bestS : bestPen > jumpTol && mPen < bestPen;
							if (safer) {
								bestS = mid;
								bestPts = mp;
								bestPen = mPen;
								for (let i = 0; i < n; i++) SCR_TH[i] = SCR_CAND[i];
							}
						}
						if (valid && mPen <= jumpTol) hiS = mid;
						else loS = mid;
					}
					if (bestPen < cPen || (bestPen <= jumpTol && bestS < 1)) {
						s = bestS;
						cp = bestPts;
						cPen = bestPen;
					}
					for (let i = 0; i < n; i++) SCR_CAND[i] = SCR_TH[i];
				}
			}
			for (let i = 0; i < n; i++) SCR_TH[i] = SCR_CAND[i];
			pts = cp;
			// Never return a bounded step that is strictly dominated by `targetPts` on all of (pen, acc, moved).
			const cpMet = metric(pts);
			if (tMet.moved <= Math.max(reachLimit, cpMet.moved) && targetPen <= cPen + 0.0005 && cpMet.acc > tMet.acc) {
				for (let i = 0; i < n; i++) SCR_TH[i] = SCR_TARGET[i];
				pts = targetPts;
				cPen = targetPen;
			}
			this.log?.(`    bounded s=${s.toFixed(2)}: pen ${(cPen * 1000).toFixed(1)} mm, acc ${(metric(pts).acc * 1000).toFixed(1)} mm`);
		}
		const deep3 = penOf(pts, CUSHION_M0);
		this.deep = folded ? Math.max(deep3, 0.0021) : deep3;
		this.tight = this.deep > 0.002 ? this.tight + 1 : 0;
		if (this.tight >= 6 && !this.other) {
			// Squeezed for a tenth of a second, and no bending from where it lies gets it out: it makes for another way
			// to hold itself, the first of those offered that is free, and keeps to it till its root has moved on a
			// hand's breadth (or a couple of seconds have gone, to see whether there is room again).
			SCR_ALT.length = n;
			for (let ai = 0; ai < alts.length; ai++) {
				const alt = alts[ai];
				for (let i = 0; i < n; i++) SCR_ALT[i] = Math.min(SCR_HIGH[i], Math.max(SCR_LOW[i], alt[i]));
				const cp = relax(SCR_ALT, 6, 0, false).pts;
				let clear = true;
				for (let j = 0; j < m && clear; j++) clear = !out(cp[j], j, CUSHION_M0);
				this.log?.(`    another way to hold itself: ${clear ? 'free' : 'not free'}`);
				if (!clear) continue;
				this.other = alt.slice();
				this.otherFor = 150;
				this.kept = false;
				this.tight = 0;
				break;
			}
		}
		// Update fixed-size velocity and workspace offset history (zero per-step allocation once allocated).
		const hadAng = this.ang !== null;
		let outAng = this.ang;
		if (!outAng || outAng.length !== n) {
			outAng = new Array<number>(n);
			this.ang = outAng;
		}
		for (let i = 0; i < n; i++) {
			const eCur = SCR_TH[i] - posed[i];
			const v = hadAng ? eCur - this.prevOffJ[i] : eCur;
			this.vel[i] = v > 0.25 ? 0.25 : v < -0.25 ? -0.25 : v;
			this.prevOffJ[i] = eCur;
			outAng[i] = SCR_TH[i];
		}
		const n3 = m * 3;
		let nextOff1 = this.off2;
		if (!nextOff1 || nextOff1.length !== n3) nextOff1 = new Float64Array(n3);
		if (this.off1 && this.off1.length === n3) {
			this.off2 = this.off1;
		} else {
			this.off2 = new Float64Array(n3);
		}
		for (let j = 0; j < m; j++) {
			const pj = pts[j];
			const k = j * 3;
			nextOff1[k] = pj[0] - SCR_POSED_XYZ[k];
			nextOff1[k + 1] = pj[1] - SCR_POSED_XYZ[k + 1];
			nextOff1[k + 2] = pj[2] - SCR_POSED_XYZ[k + 2];
		}
		this.off1 = nextOff1;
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
export function barrelDistXYZ(x: number, y: number, z: number): number {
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
export function headDistXYZ(qx: number, qy: number, qz: number): number {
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
const SWIVEL_CIRC: SwivelCircle = { sx: 0, sy: 0, sz: 0, hx: 0, hy: 0, hz: 0, cx: 0, cy: 0, cz: 0, ux: 0, uy: 1, uz: 0, vx: 1, vy: 0, vz: 0, r: 0 };
const SWIVEL_ELBOW = new Float64Array(3);
const SWIVEL_PHI_G = (Math.sqrt(5) - 1) / 2;

/** Minimum signed clearance of an arm `(shoulder -> elbow -> hand)` in the robot's body frame against barrel, head, and `others`. */
function armClearanceXYZ(sx: number, sy: number, sz: number, ex: number, ey: number, ez: number, hx: number, hy: number, hz: number, head: M4, others: readonly Ball[]): number {
	let least = Infinity;
	for (let bi = 0; bi < ARM_BALLS.length; bi++) {
		const [bone, down, rad] = ARM_BALLS[bi];
		const t = down / (bone ? RB.fore : RB.upper);
		const ax = bone ? ex : sx;
		const ay = bone ? ey : sy;
		const az = bone ? ez : sz;
		const bx = bone ? hx : ex;
		const by = bone ? hy : ey;
		const bz = bone ? hz : ez;
		const px = ax + (bx - ax) * t;
		const py = ay + (by - ay) * t;
		const pz = az + (bz - az) * t;
		const tx = px - head[12];
		const ty = py - head[13];
		const tz = pz - head[14];
		const qx = head[0] * tx + head[1] * ty + head[2] * tz;
		const qy = head[4] * tx + head[5] * ty + head[6] * tz;
		const qz = head[8] * tx + head[9] * ty + head[10] * tz;
		const d = Math.min(barrelDistXYZ(px, py, pz) - rad, headDistXYZ(qx, qy, qz) - rad);
		if (d < least) least = d;
		for (let oi = 0; oi < others.length; oi++) {
			const o = others[oi];
			const od = Math.hypot(px - o.p[0], py - o.p[1], pz - o.p[2]) - rad - o.r;
			if (od < least) least = od;
		}
	}
	return least;
}

/**
 * 1D analytical elbow-swivel IK solver (zero allocation): finds the optimal swivel angle `phi` on the exact 2-bone
 * elbow circle `E(phi) = C + R * (cos phi u + sin phi v)` minimizing:
 *   `w_pen * max(0, margin - c(phi))^2 + w_pref * wrap(phi)^2 + w_prev * wrap(phi - phiPrev)^2`
 * via a 16-angle coarse sweep (+ `0` and `phiPrev`), 6-step golden-section refinement, and slew-rate bound on `phiPrev`.
 * Writes the solved elbow into `outElbow[0..2]` and returns its signed clearance `c(phi*)`.
 */
export function solveSwivel(
	c: SwivelCircle,
	phiPrev: number | null,
	clearanceAt: (ex: number, ey: number, ez: number, hx: number, hy: number, hz: number) => number,
	outElbow: Float64Array,
	margin = SELF_GAP,
	maxSlew = 0.45,
): { phi: number; clearance: number } {
	const wPen = 60000;
	const wPref = 0.25;
	// Tiny continuity tie-breaker only: never drag a completely clear requested pole (`phi = 0`) away from the pose.
	const wPrev = phiPrev !== null ? 0.02 : 0;
	const evalPhi = (phi: number): number => {
		swivelElbow(c, phi, SWIVEL_ELBOW);
		const cl = clearanceAt(SWIVEL_ELBOW[0], SWIVEL_ELBOW[1], SWIVEL_ELBOW[2], c.hx, c.hy, c.hz);
		const pen = margin > cl ? margin - cl : 0;
		const dp = wrapAngle(phi);
		const dv = phiPrev !== null ? wrapAngle(phi - phiPrev) : 0;
		return wPen * pen * pen + wPref * dp * dp + wPrev * dv * dv;
	};
	// Fast path: if preferred pole (phi = 0) already clears `margin`, take it directly (respecting `maxSlew` if far).
	swivelElbow(c, 0, outElbow);
	const cl0 = clearanceAt(outElbow[0], outElbow[1], outElbow[2], c.hx, c.hy, c.hz);
	if (cl0 >= margin && (phiPrev === null || maxSlew <= 0 || Math.abs(wrapAngle(phiPrev)) <= maxSlew)) {
		return { phi: 0, clearance: cl0 };
	}
	// 16-angle coarse sweep + preferred (0) and previous (phiPrev) angles.
	let bestPhi = 0;
	let bestCost = evalPhi(0);
	if (phiPrev !== null) {
		const cp = evalPhi(phiPrev);
		if (cp < bestCost) {
			bestCost = cp;
			bestPhi = phiPrev;
		}
	}
	const step = Math.PI / 8;
	for (let k = 0; k < 16; k++) {
		const phi = -Math.PI + k * step;
		const cost = evalPhi(phi);
		if (cost < bestCost) {
			bestCost = cost;
			bestPhi = phi;
		}
	}
	// 6-step golden-section refinement around the coarse optimum.
	let lo = bestPhi - step;
	let hi = bestPhi + step;
	let x1 = hi - SWIVEL_PHI_G * (hi - lo);
	let x2 = lo + SWIVEL_PHI_G * (hi - lo);
	let f1 = evalPhi(x1);
	let f2 = evalPhi(x2);
	for (let it = 0; it < 6; it++) {
		if (f1 <= f2) {
			hi = x2;
			x2 = x1;
			f2 = f1;
			x1 = hi - SWIVEL_PHI_G * (hi - lo);
			f1 = evalPhi(x1);
		} else {
			lo = x1;
			x1 = x2;
			f1 = f2;
			x2 = lo + SWIVEL_PHI_G * (hi - lo);
			f2 = evalPhi(x2);
		}
	}
	let phi = wrapAngle(f1 <= f2 ? x1 : x2);
	// Slew-rate bound relative to `phiPrev` unless the unclamped angle strictly rescues penetration.
	if (phiPrev !== null && maxSlew > 0) {
		const d = wrapAngle(phi - phiPrev);
		if (Math.abs(d) > maxSlew) {
			const clamped = wrapAngle(phiPrev + Math.sign(d) * maxSlew);
			swivelElbow(c, clamped, SWIVEL_ELBOW);
			const clClamped = clearanceAt(SWIVEL_ELBOW[0], SWIVEL_ELBOW[1], SWIVEL_ELBOW[2], c.hx, c.hy, c.hz);
			swivelElbow(c, phi, SWIVEL_ELBOW);
			const clRaw = clearanceAt(SWIVEL_ELBOW[0], SWIVEL_ELBOW[1], SWIVEL_ELBOW[2], c.hx, c.hy, c.hz);
			if (clClamped >= margin || clClamped >= clRaw - 0.002) phi = clamped;
		}
	}
	swivelElbow(c, phi, outElbow);
	const cl = clearanceAt(outElbow[0], outElbow[1], outElbow[2], c.hx, c.hy, c.hz);
	return { phi, clearance: cl };
}

/** The least room an arm placed so (in the body's frame) has from the robot's barrel, head and `others` (the other arm): negative inside. */
export function armRoom(side: number, r: Reach, head: M4, others: readonly Ball[]): number {
	return armClearanceXYZ(RB.shoulder[0], RB.shoulder[1], side * RB.shoulder[2], r.elbow[0], r.elbow[1], r.elbow[2], r.hand[0], r.hand[1], r.hand[2], head, others);
}

/**
 * An arm put clear of the robot's own body by construction via 1D analytical elbow-swivel IK (`solveSwivel`).
 * First solves the exact elbow swivel for the requested hand without moving the hand at all; only if the hand itself
 * penetrates the barrel, head, or other arm does it push the hand out smoothly and re-solve the elbow swivel.
 */
export function armClear(side: number, want: Reach, head: M4, others: readonly Ball[], swivel = true, prevElbow: V3 | null = null): { reach: Reach; moved: number } {
	const sx = RB.shoulder[0];
	const sy = RB.shoulder[1];
	const sz = side * RB.shoulder[2];
	const px = want.elbow[0] - sx;
	const py = want.elbow[1] - sy;
	const pz = want.elbow[2] - sz;
	const evalClear = (ex: number, ey: number, ez: number, hx: number, hy: number, hz: number) => armClearanceXYZ(sx, sy, sz, ex, ey, ez, hx, hy, hz, head, others);
	const solveForHand = (hx: number, hy: number, hz: number, ppx: number, ppy: number, ppz: number, allowSwivel: boolean): { reach: Reach; clearance: number } => {
		const circ = buildSwivelCircle(sx, sy, sz, hx, hy, hz, RB.upper, RB.fore, ppx, ppy, ppz, side, SWIVEL_CIRC);
		if (!allowSwivel) {
			swivelElbow(circ, 0, SWIVEL_ELBOW);
			return {
				reach: { hand: [circ.hx, circ.hy, circ.hz], elbow: [SWIVEL_ELBOW[0], SWIVEL_ELBOW[1], SWIVEL_ELBOW[2]] },
				clearance: evalClear(SWIVEL_ELBOW[0], SWIVEL_ELBOW[1], SWIVEL_ELBOW[2], circ.hx, circ.hy, circ.hz),
			};
		}
		const phiPrev = prevElbow ? swivelAngleOf(circ, prevElbow[0], prevElbow[1], prevElbow[2]) : null;
		const sol = solveSwivel(circ, phiPrev, evalClear, SWIVEL_ELBOW, SELF_GAP, prevElbow ? 0.55 : 0);
		return {
			reach: { hand: [circ.hx, circ.hy, circ.hz], elbow: [SWIVEL_ELBOW[0], SWIVEL_ELBOW[1], SWIVEL_ELBOW[2]] },
			clearance: sol.clearance,
		};
	};
	// 1. Try exact requested hand with analytical 1D elbow swivel first (0 hand displacement when elbow swivel alone clears!).
	let best = solveForHand(want.hand[0], want.hand[1], want.hand[2], px, py, pz, swivel);
	let r = best.reach;
	if (best.clearance >= SELF_GAP) {
		return { reach: r, moved: Math.hypot(r.hand[0] - want.hand[0], r.hand[1] - want.hand[1], r.hand[2] - want.hand[2]) };
	}
	// 2. If the hand or forearm still lacks clearance, push hand + elbow out iteratively and re-solve on the swivel circle.
	let hand: V3 = [r.hand[0], r.hand[1], r.hand[2]];
	let pole: V3 = [r.elbow[0] - sx, r.elbow[1] - sy, r.elbow[2] - sz];
	for (let it = 0; it < 8; it++) {
		let hx = 0, hy = 0, hz = 0, ex = 0, ey = 0, ez = 0;
		let nh = 0, ne = 0;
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
			const toHand = bone ? Math.min(1, t * 1.3) : swivel ? 0 : 0.25;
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
		best = solveForHand(hand[0], hand[1], hand[2], pole[0], pole[1], pole[2], swivel);
		r = best.reach;
		if (best.clearance >= SELF_GAP) break;
	}
	// 3. Last resort if hand is trapped inside barrel/head: continuous outward carry along `side` solved by analytical swivel.
	if (swivel && best.clearance < 0) {
		const freed = (out: number) => solveForHand(r.hand[0], r.hand[1], r.hand[2] + side * out, px, py, pz, true);
		let lo = 0;
		let hi = 0.3;
		let got = freed(hi);
		if (got.clearance >= 0) {
			while (hi - lo > 0.001) {
				const mid = (lo + hi) / 2;
				const cand = freed(mid);
				if (cand.clearance >= 0) {
					hi = mid;
					got = cand;
				} else lo = mid;
			}
			r = got.reach;
		}
	}
	return { reach: r, moved: Math.hypot(r.hand[0] - want.hand[0], r.hand[1] - want.hand[1], r.hand[2] - want.hand[2]) };
}

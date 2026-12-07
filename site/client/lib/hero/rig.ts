/**
 * The skeletons of the robot and the fox of "First fire": how big each part is (`RB`, `FX`: actors.ts builds the
 * meshes from the same numbers), which bone each part rides (`ABONE`), and the two functions that turn a pose (a
 * handful of numbers and the feet's places, from behave.ts) into the bone matrices the renderer wants.
 *
 * Every part is built at the origin in its own frame (forward +x, up +y, right +z; a limb hangs down -y from its
 * joint; the fox's tail and neck run along -x and +x), so a part's bone matrix is simply where that frame is in the
 * world. Skinning is rigid: one bone a vertex.
 *
 * No DOM and no GPU here: scripts/hero-nav-check.ts reads the soles' places from these functions to see that a
 * planted foot stays where it was planted.
 */
import { Math } from './dmath';
import { hang, leg2, type Foot } from './gait';
import { type M4, type V3, chain, clamp, lerp, lerp3, mul, rotX, rotY, rotZ, scale, smooth, translate, xform } from './math';

/** Bone ids of the two characters. 0, 12..25 belong to the world (world.ts `BONE`); 48 is the engine's limit. */
export const ABONE = {
	robotBody: 1, robotHead: 2, robotArmL: 3, robotArmR: 4, robotKey: 5,
	foxHips: 6, foxHead: 7, foxTail1: 8, foxTail3: 9, foxEarL: 10, foxEarR: 11,
	robotFootL: 26, robotFootR: 27, robotForeL: 28, robotForeR: 29, robotAerial: 30, robotEyes: 31,
	foxChest: 32, foxBelly: 33, foxNeck: 34, foxJaw: 35, foxEyes: 36, foxTail2: 37,
	foxLFu: 38, foxLFl: 39, foxRFu: 40, foxRFl: 41, foxLHu: 42, foxLHl: 43, foxRHu: 44, foxRHl: 45,
	foxTailA: 46, foxTailB: 47,
} as const;

// ---------------------------------------------------------------- the robot

export const RB = {
	/** The body circle a walker's path keeps clear of things. */
	radius: 0.36,
	/** The barrel's foot above the ground, standing; and powered down, resting on its feet. */
	seat: 0.17,
	seatDown: 0.045,
	/** The feet's resting places: [forward, right] of the middle. */
	feet: [[0.0, -0.15], [0.0, 0.15]] as [number, number][],
	neck: 0.66,
	/** (Out on a short peg: an arm hanging from it is clear of the barrel's widest, the sash, by a finger.) */
	shoulder: [0.03, 0.47, 0.4] as V3,
	upper: 0.2,
	fore: 0.24,
	eyes: [0.343, 0.24, 0] as V3,
	aerial: [-0.02, 0.5, -0.05] as V3,
	aerialLen: 0.34,
	key: [-0.34, 0.34, 0] as V3,
} as const;

export type Arm = { pitch: number; spread: number; bend: number; twist: number };
export type RobotPose = {
	x: number;
	z: number;
	h: number;
	/** The ground under each foot. */
	ground: [number, number];
	feet: Foot[];
	/** The body's shift to its right, its bounce, and how far it has sunk onto its feet (0 standing, 1 down). */
	sway: number;
	bob: number;
	squat: number;
	lean: number;
	roll: number;
	twist: number;
	headYaw: number;
	headPitch: number;
	headRoll: number;
	armL: Arm;
	armR: Arm;
	/** 0 open to 1 shut. */
	blink: number;
	/** The aerial's lag: tipped back, and to the right. */
	aerial: [number, number];
	key: number;
};
export type RobotPoints = { soles: V3[]; head: V3; handR: V3; handL: V3; top: V3 };

/**
 * An arm as places in the body's frame: where its hand is and where its elbow is. Poses are written for the right
 * arm (`Reach`); the left arm's are their mirror image (z turned over). What an act asks for and what is blended
 * and sprung is this, never the joints' angles: so a hand goes from one place to the next by the short way, the
 * elbow folding as it must, and the body's own parts can be kept out of its way (body.ts `armClear`).
 */
export type Reach = { hand: V3; elbow: V3 };
/** A right arm's places for its joints' angles. */
export function armPlaces(arm: Arm): Reach {
	const a = robotArm(IDENT, 1, arm);
	return { hand: a.hand, elbow: [a.fore[12], a.fore[13], a.fore[14]] };
}
const IDENT = translate(0, 0, 0);
/** Where an elbow points when nothing says otherwise: out from the body, a little back and down. (For the right arm.) */
export const POLE: V3 = [-0.35, -0.45, 1];
/** Analytical 2-bone elbow circle `E(phi) = C + r * (cos(phi) * u + sin(phi) * v)` with `u` aligned to the preferred pole (`phi = 0`). */
export type SwivelCircle = {
	sx: number; sy: number; sz: number;
	hx: number; hy: number; hz: number;
	cx: number; cy: number; cz: number;
	ux: number; uy: number; uz: number;
	vx: number; vy: number; vz: number;
	r: number;
};
/** Wraps angle `a` into `(-pi, pi]`. */
export const wrapAngle = (a: number): number => Math.atan2(Math.sin(a), Math.cos(a));
/**
 * Builds the exact 2-bone elbow circle from root `(sx, sy, sz)` to target `(tx, ty, tz)` with segment lengths `l1`, `l2`
 * and preferred pole `(px, py, pz)` (`u` points along the pole perpendicular to the chord so `phi = 0` is the preferred pole).
 * Clamps the target along the chord to `[|l1 - l2| + 0.02, l1 + l2 - 0.002]`, writing all fields into `out` (zero allocation).
 */
export function buildSwivelCircle(
	sx: number, sy: number, sz: number,
	tx: number, ty: number, tz: number,
	l1: number, l2: number,
	px: number, py: number, pz: number,
	fallbackSide: number,
	out: SwivelCircle,
	minSpan = 0.02,
	maxMargin = 0.002,
): SwivelCircle {
	let nx = tx - sx, ny = ty - sy, nz = tz - sz;
	const far = Math.hypot(nx, ny, nz) || 1e-6;
	nx /= far;
	ny /= far;
	nz /= far;
	const d = clamp(far, Math.abs(l1 - l2) + minSpan, l1 + l2 - maxMargin);
	const a = (l1 * l1 - l2 * l2 + d * d) / (2 * d);
	const r = Math.sqrt(Math.max(0, l1 * l1 - a * a));
	const along = px * nx + py * ny + pz * nz;
	let ux = px - along * nx, uy = py - along * ny, uz = pz - along * nz;
	let ul = Math.hypot(ux, uy, uz);
	if (ul < 1e-5) {
		// Pole collinear with chord: fall back to lateral/up perpendicular vector.
		ux = -nz * nx * fallbackSide;
		uy = -nz * ny * fallbackSide;
		uz = fallbackSide - nz * nz * fallbackSide;
		ul = Math.hypot(ux, uy, uz);
		if (ul < 1e-5) {
			ux = 1 - nx * nx;
			uy = -nx * ny;
			uz = -nx * nz;
			ul = Math.hypot(ux, uy, uz) || 1;
		}
	}
	ux /= ul;
	uy /= ul;
	uz /= ul;
	// v = n x u (unit vector completing right-handed circle basis)
	const vx = ny * uz - nz * uy;
	const vy = nz * ux - nx * uz;
	const vz = nx * uy - ny * ux;
	out.sx = sx; out.sy = sy; out.sz = sz;
	out.hx = sx + nx * d; out.hy = sy + ny * d; out.hz = sz + nz * d;
	out.cx = sx + nx * a; out.cy = sy + ny * a; out.cz = sz + nz * a;
	out.ux = ux; out.uy = uy; out.uz = uz;
	out.vx = vx; out.vy = vy; out.vz = vz;
	out.r = r;
	return out;
}
/** Evaluates elbow position `E(phi) = C + r * (cos(phi) * u + sin(phi) * v)` into `out[0..2]` (zero allocation). */
export function swivelElbow(c: SwivelCircle, phi: number, out: Float64Array): void {
	const cs = Math.cos(phi);
	const sn = Math.sin(phi);
	out[0] = c.cx + c.r * (cs * c.ux + sn * c.vx);
	out[1] = c.cy + c.r * (cs * c.uy + sn * c.vy);
	out[2] = c.cz + c.r * (cs * c.uz + sn * c.vz);
}
/** Projects an existing elbow position `(ex, ey, ez)` onto circle `c`'s swivel angle `phi in (-pi, pi]`. */
export function swivelAngleOf(c: SwivelCircle, ex: number, ey: number, ez: number): number {
	const dx = ex - c.cx, dy = ey - c.cy, dz = ez - c.cz;
	return Math.atan2(dx * c.vx + dy * c.vy + dz * c.vz, dx * c.ux + dy * c.uy + dz * c.uz);
}
const FOX_SWIVEL: SwivelCircle = { sx: 0, sy: 0, sz: 0, hx: 0, hy: 0, hz: 0, cx: 0, cy: 0, cz: 0, ux: 0, uy: 1, uz: 0, vx: 1, vy: 0, vz: 0, r: 0 };
const FOX_ELBOW_SCR = new Float64Array(3);
/**
 * The two-bone solve: the elbow for a hand place, on the circle the arm's two lengths leave it, on the side of the
 * line from shoulder to hand that `pole` points to. A hand further off than the arm is long is brought in along that
 * line (and one nearer than the two lengths can fold to is put out). `side`: -1 left, 1 right; all in the body's frame.
 */
export function elbowAt(side: number, hand: V3, pole: V3): Reach {
	const s: V3 = [RB.shoulder[0], RB.shoulder[1], side * RB.shoulder[2]];
	let nx = hand[0] - s[0];
	let ny = hand[1] - s[1];
	let nz = hand[2] - s[2];
	const far = Math.hypot(nx, ny, nz) || 1e-6;
	nx /= far;
	ny /= far;
	nz /= far;
	const d = clamp(far, Math.abs(RB.upper - RB.fore) + 0.02, RB.upper + RB.fore - 0.002);
	const a = (RB.upper * RB.upper - RB.fore * RB.fore + d * d) / (2 * d);
	const h = Math.sqrt(Math.max(0, RB.upper * RB.upper - a * a));
	// (The pole, less its part along the line.)
	const along = pole[0] * nx + pole[1] * ny + pole[2] * nz;
	let px = pole[0] - along * nx;
	let py = pole[1] - along * ny;
	let pz = pole[2] - along * nz;
	let pl = Math.hypot(px, py, pz);
	if (pl < 1e-5) {
		// (A pole along the arm says nothing: out to the side, then.)
		px = -nz * nx;
		py = -nz * ny;
		pz = side - nz * nz * side;
		pl = Math.hypot(px, py, pz) || 1;
	}
	return {
		hand: [s[0] + nx * d, s[1] + ny * d, s[2] + nz * d],
		elbow: [s[0] + nx * a + (px / pl) * h, s[1] + ny * a + (py / pl) * h, s[2] + nz * a + (pz / pl) * h],
	};
}
/**
 * The joints' angles that put that side's elbow and hand at those places (which must be the arm's lengths apart:
 * `elbowAt` gives such). Any one pose can be written with more than one set of angles: `like` picks the set nearest
 * it, so angles that are followed from step to step do not jump.
 */
export function armAngles(side: number, r: Reach, like: Arm): Arm {
	const s: V3 = [RB.shoulder[0], RB.shoulder[1], side * RB.shoulder[2]];
	const ux = (r.elbow[0] - s[0]) / RB.upper;
	const uy = (r.elbow[1] - s[1]) / RB.upper;
	const uz = (r.elbow[2] - s[2]) / RB.upper;
	const fx = (r.hand[0] - r.elbow[0]) / RB.fore;
	const fy = (r.hand[1] - r.elbow[1]) / RB.fore;
	const fz = (r.hand[2] - r.elbow[2]) / RB.fore;
	const c = clamp(fx * ux + fy * uy + fz * uz, -1, 1);
	const bend = Math.acos(c);
	// The upper arm's frame: its -y runs down the arm, its x is the way the forearm folds.
	let xx = fx - c * ux;
	let xy = fy - c * uy;
	let xz = fz - c * uz;
	let xl = Math.hypot(xx, xy, xz);
	if (xl < 1e-4) {
		// (A straight arm folds no way in particular: as the angles it is to be like would have it.)
		const was = robotArm(IDENT, side, like).upper;
		const k = was[0] * ux + was[1] * uy + was[2] * uz;
		xx = was[0] - k * ux;
		xy = was[1] - k * uy;
		xz = was[2] - k * uz;
		xl = Math.hypot(xx, xy, xz);
		if (xl < 1e-4) {
			xx = 1 - ux * ux;
			xy = -ux * uy;
			xz = -ux * uz;
			xl = Math.hypot(xx, xy, xz) || 1;
		}
	}
	xx /= xl;
	xy /= xl;
	xz /= xl;
	// z = x cross y, with y = -u.
	const zx = xy * -uz - xz * -uy;
	const zy = xz * -ux - xx * -uz;
	const zz = xx * -uy - xy * -ux;
	const beta = Math.asin(clamp(-zy, -1, 1));
	const flat = Math.abs(zy) > 0.9999999;
	const gamma = flat ? like.pitch : Math.atan2(xy, -uy);
	// (Flat, the spread a quarter turn: the twist and the pitch turn about one line, and only their sum (spread
	// forward) or their difference (back) is fixed; the pitch is kept as it was.)
	const alpha = flat ? Math.atan2(-xz, xx) + (zy < 0 ? gamma : -gamma) : Math.atan2(zx, zz);
	const near = (v: number, to: number) => to + Math.atan2(Math.sin(v - to), Math.cos(v - to));
	// One way of the two that write every pose (the other: pitch on by a half turn, spread the half turn less, twist on
	// by a half turn), always: the spread within a quarter turn either way, the pitch within a half turn of a little
	// forward of hanging. Followed from step to step by nearness alone the angles wander over to the other way and
	// round the clock through every arm straight up, and anything that eases an arm by its angles (behave.ts `Give`)
	// then swings it the long way round through the barrel.
	const pitch = near(gamma, like.pitch);
	return { pitch: pitch - 2 * Math.PI * Math.round((pitch - 0.8) / (2 * Math.PI)), spread: -side * beta, bend, twist: near(-side * alpha, like.twist) };
}

/** One arm on a body: its two bones and where its hand is. `side`: -1 left, 1 right. (behave.ts solves an arm out of things with this.) */
export function robotArm(body: M4, side: number, arm: Arm): { upper: M4; fore: M4; hand: V3 } {
	const upper = chain(body, translate(RB.shoulder[0], RB.shoulder[1], side * RB.shoulder[2]), rotY(-side * arm.twist), rotX(-side * arm.spread), rotZ(arm.pitch));
	const fore = chain(upper, translate(0, -RB.upper, 0), rotZ(arm.bend));
	return { upper, fore, hand: xform(fore, [0, -RB.fore, 0]) };
}
/** The body's frame for a pose (the barrel's foot, turned, leant and rolled). */
export function robotBody(p: RobotPose): M4 {
	const gy = (p.ground[0] + p.ground[1]) / 2;
	const seat = lerp(RB.seat, RB.seatDown, p.squat) + p.bob;
	return chain(translate(p.x + Math.sin(p.h) * p.sway, gy + seat, p.z + Math.cos(p.h) * p.sway), rotY(p.h + p.twist), rotZ(-p.lean), rotX(p.roll));
}

/** Its head on that body. */
export function robotHead(p: RobotPose, body: M4): M4 {
	return chain(body, translate(0, RB.neck, 0), rotY(p.headYaw), rotZ(p.headPitch), rotX(p.headRoll));
}

export function robotBones(p: RobotPose, out: M4[]): RobotPoints {
	const body = robotBody(p);
	out[ABONE.robotBody] = body;
	const head = robotHead(p, body);
	out[ABONE.robotHead] = head;
	out[ABONE.robotEyes] = chain(head, translate(RB.eyes[0], RB.eyes[1], RB.eyes[2]), scale(1, Math.max(0.06, 1 - 0.94 * p.blink), 1));
	out[ABONE.robotAerial] = chain(head, translate(RB.aerial[0], RB.aerial[1], RB.aerial[2]), rotZ(p.aerial[0]), rotX(p.aerial[1]));
	out[ABONE.robotKey] = chain(body, translate(RB.key[0], RB.key[1], RB.key[2]), rotX(p.key));
	const hands: V3[] = [];
	for (const [arm, side, up, fore] of [[p.armL, -1, ABONE.robotArmL, ABONE.robotForeL], [p.armR, 1, ABONE.robotArmR, ABONE.robotForeR]] as const) {
		const a = robotArm(body, side, arm);
		out[up] = a.upper;
		out[fore] = a.fore;
		hands.push(a.hand);
	}
	const soles: V3[] = [];
	p.feet.forEach((f, i) => {
		const y = p.ground[i] + f.y;
		out[i === 0 ? ABONE.robotFootL : ABONE.robotFootR] = chain(translate(f.x, y, f.z), rotY(f.yaw));
		soles.push([f.x, y, f.z]);
	});
	return { soles, head: xform(head, [0, 0.24, 0]), handL: hands[0], handR: hands[1], top: xform(head, [0, 0.6, 0]) };
}

// ---------------------------------------------------------------- the fox

/**
 * The tail's angles that put its tip on `target`: an arch (up, and over) from `base`, for a fox whose hips head `hH`.
 * `up` and `yaw` are `FoxPose.tailUp` and `tailYaw`. A target out of reach gets a straight tail pointed at it.
 */
/** Half the length of the short link round each of the tail's two joints. */
export const TAIL_LINK = 0.055;
/**
 * How thick the tail is along each of its pieces (0 at the piece's root end to 1): a brush, thickest in the middle
 * and drawn to a point. actors.ts builds the mesh from these and body.ts takes the tail's size for collision from
 * them, so what is tested is what is drawn.
 */
export const TAIL_THICK = {
	one: (t: number) => 0.05 + 0.045 * t,
	linkA: (t: number) => 0.095 + 0.005 * t,
	two: (t: number) => 0.1 + 0.012 * Math.sin(t * Math.PI),
	linkB: (_t: number) => 0.1,
	three: (t: number) => 0.1 * Math.pow(1 - t, 0.7) + 0.014,
};
/**
 * The brush's cross-section (actors.ts) against `TAIL_THICK`: its height (up and down the tail's own frame, the way it
 * lies on the ground) and its width.
 */
export const TAIL_SECTION = { height: 1.14, width: 1.04 };
/**
 * The radius of a ball at each of `tailPoints`' seven places that stays inside the drawn tail (on the last length,
 * which tapers, a ball as wide as the tail there would stick out past its point: those are the balls that fit).
 */
export const TAIL_RS = [TAIL_THICK.one(0.5), TAIL_THICK.linkA(0), TAIL_THICK.two(0.5), TAIL_THICK.linkB(0), 0.065, 0.043, 0.014];
/** Seven points down the tail (the middles of its three lengths, its two joints, three quarters of the way down the last length, its tip) for a tail base, the hips' heading and the tail's angles: the chain `foxBones` builds. */
export function tailPoints(tb: V3, hH: number, yaw: readonly number[], up: readonly number[]): V3[] {
	const [l1, l2, l3] = FX.tail;
	const [t1, ta, t2, tc, t3] = tailFrames(tb, hH, yaw, up);
	return [xform(t1, [-(l1 - TAIL_LINK) / 2, 0, 0]), xform(ta, [0, 0, 0]), xform(t2, [-(l2 - 2 * TAIL_LINK) / 2, 0, 0]), xform(tc, [0, 0, 0]), xform(t3, [-(l3 - TAIL_LINK) / 2, 0, 0]), xform(t3, [-(l3 - TAIL_LINK) * 0.75, 0, 0]), xform(t3, [-(l3 - TAIL_LINK), 0, 0])];
}
/**
 * The tail's five frames (its three lengths and the two links between them: `foxTail1`, `foxTailA`, `foxTail2`,
 * `foxTailB`, `foxTail3`, before the fluff's scale) for a tail base, the hips' heading and the tail's angles. Three
 * lengths, and a short link round each of the two joints that takes half the bend at either end: a curve, not two
 * corners. (`tailTo` solves for this same chain; behave.ts moves the tail by these frames.)
 */
export function tailFrames(tb: V3, hH: number, yaw: readonly number[], up: readonly number[]): [M4, M4, M4, M4, M4] {
	const [l1, l2] = FX.tail;
	const half = (i: number) => chain(rotY(yaw[i] / 2), rotZ(-up[i] / 2));
	const t1 = chain(translate(tb[0], tb[1], tb[2]), rotY(hH + yaw[0]), rotZ(-up[0]));
	const ta = chain(t1, translate(-(l1 - TAIL_LINK), 0, 0), half(1));
	const t2 = chain(ta, translate(-2 * TAIL_LINK, 0, 0), half(1));
	const tc = chain(t2, translate(-(l2 - 2 * TAIL_LINK), 0, 0), half(2));
	const t3 = chain(tc, translate(-2 * TAIL_LINK, 0, 0), half(2));
	return [t1, ta, t2, tc, t3];
}
export function tailTo(base: V3, hH: number, target: V3): { up: [number, number, number]; yaw: [number, number, number] } {
	const dx = target[0] - base[0];
	const dz = target[2] - base[2];
	const d = Math.hypot(dx, dz);
	const e = target[1] - base[1];
	const [l1, l2, l3] = FX.tail;
	const want = Math.min(Math.hypot(d, e), (l1 + l2 + l3) * 0.999);
	// The chord of an arch whose two joints each bend down by `c`, and the angle it makes with the first length.
	const k = TAIL_LINK;
	const chord = (c: number): [number, number] => {
		const x = l1 - k + 2 * k * Math.cos(c / 2) + (l2 - 2 * k) * Math.cos(c) + 2 * k * Math.cos(1.5 * c) + (l3 - k) * Math.cos(2 * c);
		const y = -2 * k * Math.sin(c / 2) - (l2 - 2 * k) * Math.sin(c) - 2 * k * Math.sin(1.5 * c) - (l3 - k) * Math.sin(2 * c);
		return [Math.hypot(x, y), Math.atan2(y, x)];
	};
	let lo = 0;
	let hi = 1.5;
	for (let i = 0; i < 24; i++) {
		const c = (lo + hi) / 2;
		if (chord(c)[0] > want) lo = c;
		else hi = c;
	}
	const c = (lo + hi) / 2;
	let yaw = Math.atan2(dz, -dx) - hH;
	yaw = Math.atan2(Math.sin(yaw), Math.cos(yaw));
	return { up: [Math.atan2(e, d) - chord(c)[1], -c, -c], yaw: [yaw, 0, 0] };
}

export const FX = {
	radius: 0.28,
	/** Chest to hips along the spine. */
	spine: 0.34,
	stand: 0.29,
	/** [hips, chest] heights sitting and lying. */
	sit: [0.12, 0.325] as [number, number],
	lie: [0.105, 0.115] as [number, number],
	/** The joints in their part's frame: shoulder in the chest's, hip in the hips'. `z` is for the right side. */
	shoulder: [0.035, -0.045, 0.072] as V3,
	hip: [-0.015, -0.04, 0.078] as V3,
	/** Upper and lower leg lengths, front and hind; the ankle's height over the sole. */
	front: [0.135, 0.145] as [number, number],
	hind: [0.15, 0.155] as [number, number],
	ankle: 0.03,
	/** The feet's resting places standing: [forward, right] of the middle. Order: left fore, right fore, left hind, right hind. */
	feet: [[0.2, -0.075], [0.2, 0.075], [-0.2, -0.08], [-0.2, 0.08]] as [number, number][],
	neckBase: [0.1, 0.055, 0] as V3,
	neck: 0.125,
	jaw: [0.045, -0.04, 0] as V3,
	eyes: [0.075, 0.025, 0] as V3,
	ear: [-0.025, 0.08, 0.062] as V3,
	tailBase: [-0.11, 0.02, 0] as V3,
	tail: [0.22, 0.23, 0.21] as [number, number, number],
} as const;

export type FoxPose = {
	x: number;
	z: number;
	h: number;
	/** The ground under each foot. */
	ground: [number, number, number, number];
	feet: Foot[];
	/** The spine's bend: the chest looks `bend / 2` to the left of `h`, the hips as much to the right. */
	bend: number;
	sit: number;
	lie: number;
	/** Chest down, hips up: the play bow, the stretch, the crouch before a pounce. */
	bow: number;
	/** Hips down a little, for the rear half of a stretch and the crouch. */
	hunker: number;
	/** The whole body off the ground: a leap's arc. */
	rise: number;
	/**
	 * Up on its hind legs (0..1), springing at a bird out of reach: the chest raised high over the hips (`REAR_PITCH`),
	 * the hips sunk on bent hind legs where they stood, the fore legs reaching up and out ahead of the chest at full
	 * stretch (`REAR_REACH`), swiping the air in turn at `paw` (radians: each paw's swing is a sine of it, the two
	 * half a turn apart).
	 */
	rear?: number;
	paw?: number;
	bobF: number;
	bobH: number;
	roll: number;
	/** The hips' own roll: in a walk each girdle tips over the leg that carries it, and the two are out of step. */
	rollH: number;
	headYaw: number;
	headPitch: number;
	headRoll: number;
	/** The neck: 1 held high, 0 level, -1 down to the ground. */
	neck: number;
	jaw: number;
	blink: number;
	/** Each ear: turned (to its own outside, radians) and laid back (0..1). */
	earL: [number, number];
	earR: [number, number];
	/** The tail's three joints: swing to its right, and lift, at each. */
	tailYaw: [number, number, number];
	tailUp: [number, number, number];
	fluff: number;
	/** The chest's swell with a breath: about 1. */
	breath: number;
	/**
	 * Hackles up (0..1): the fur along its back from the shoulders to the hips raised on end, the coat standing taller
	 * over the spine with the belly's line where it was (`HACKLE_RISE`).
	 */
	hackles?: number;
	/**
	 * Each end of the trunk (chest, hips) raised off the ground it would lie on by this much: where the body lying,
	 * sitting or curled over a slab's step or a rise would be in it (behave.ts `Fox.fitBody`). 0 when left out.
	 */
	lift?: [number, number];
};
export type FoxPoints = { soles: V3[]; tailTip: V3; tailBase: V3; hipsH: number; head: V3; nose: V3; planted: boolean[]; neckBase: V3; chestH: number; pitch: number };

const POLE_STAND_F: V3 = [-1, 0.15, 0];
/** The spine's pitch reared right up (`FoxPose.rear`): about 66 degrees. */
const REAR_PITCH = 1.15;
/**
 * Reared, the fore legs reach out from the shoulder at `angle` radians over level (up and out toward what it springs
 * at, not tucked to the chest), `stretch` of their length, each swinging `swing` radians either way as it swipes.
 */
const REAR_REACH = { angle: 0.95, stretch: 0.93, swing: 0.28 } as const;
/**
 * How far a lying fox's fore elbow keeps over the ground its paw is on (m, the elbow's middle: the upper leg's round
 * underside reaches about 5 cm below it).
 */
const ELBOW_OVER = 0.055;
const POLE_STAND_H: V3 = [-1, 0.5, 0];

/**
 * The neck and the head on a chest: `nb` the neck's root, `hC` the chest's heading, `pitch` the trunk's pitch (all
 * in `FoxPoints`). (behave.ts solves the head out of things with this.)
 */
export function foxHead(nb: V3, hC: number, pitch: number, p: { neck: number; headYaw: number; headPitch: number; headRoll: number; bobF: number }): { neck: M4; head: M4; hp: V3; nose: V3 } {
	const np = (p.neck >= 0 ? lerp(0.3, 1.0, p.neck) : lerp(0.3, -0.95, -p.neck)) + pitch * 0.25;
	const ny = hC + p.headYaw * 0.45;
	const neck = chain(translate(nb[0], nb[1], nb[2]), rotY(ny), rotZ(np));
	const hp = xform(neck, [FX.neck + 0.035, 0, 0]);
	// The head rides level: most of the shoulders' bob is taken up in the neck.
	hp[1] -= 0.75 * p.bobF;
	const head = chain(translate(hp[0], hp[1], hp[2]), rotY(hC + p.headYaw), rotZ(p.headPitch), rotX(p.headRoll));
	return { neck, head, hp, nose: xform(head, [0.24, -0.03, 0]) };
}
/**
 * Hackles up (`FoxPose.hackles` 1): how much taller the coat over the trunk stands (a fraction: about 2.5 cm on its
 * back), and how far below the trunk bones' middle the belly's line is, which stays where it was (actors.ts `pelt`).
 */
const HACKLE_RISE = 0.11;
const HACKLE_FROM = 0.11;

export function foxBones(p: FoxPose, out: M4[]): FoxPoints {
	const down = clamp(p.sit + p.lie);
	// (The lower foot of a pair rules, nearly: with one paw down off a slab, the shoulder comes down to it and the
	// other leg bends, where the mean of the two would leave the low paw hanging short of the ground.)
	const gF = Math.min(p.ground[0], p.ground[1]) + Math.abs(p.ground[0] - p.ground[1]) * 0.15 + (p.lift?.[0] ?? 0);
	const gH = Math.min(p.ground[2], p.ground[3]) + Math.abs(p.ground[2] - p.ground[3]) * 0.15 + (p.lift?.[1] ?? 0);
	const rear = clamp(p.rear ?? 0);
	let hipY = FX.stand + p.sit * (FX.sit[0] - FX.stand) + p.lie * (FX.lie[0] - FX.stand) + 0.025 * p.bow * (1 - down) - 0.07 * p.hunker * (1 - down) - 0.07 * rear;
	let chestY = FX.stand + p.sit * (FX.sit[1] - FX.stand) + p.lie * (FX.lie[1] - FX.stand) - 0.13 * p.bow * (1 - down) - 0.02 * p.hunker * (1 - down);
	// (Reared, the spine's length stands up over the hips; the hips stay over the hind paws where it stood, so the
	// middle goes back by as much as the spine's plan shortens.)
	const plan0 = Math.sqrt(Math.max(0.01, FX.spine * FX.spine - (chestY - hipY + (gF - gH)) ** 2));
	chestY = lerp(chestY, hipY - (gF - gH) + FX.spine * Math.sin(REAR_PITCH), rear);
	const dy = chestY - hipY + (gF - gH);
	const plan = Math.sqrt(Math.max(0.01, FX.spine * FX.spine - dy * dy));
	const back = (plan0 - plan) * 0.5;
	const pitch = Math.atan2(dy, plan);
	hipY += gH + p.bobH + p.rise;
	chestY += gF + p.bobF + p.rise;
	const hC = p.h + p.bend / 2;
	const hH = p.h - p.bend / 2;
	// The spine's two ends sit either side of the middle, each along its own heading.
	const cx = p.x + Math.cos(hC) * (plan * 0.5 - back);
	const cz = p.z - Math.sin(hC) * (plan * 0.5 - back);
	const hx = p.x - Math.cos(hH) * (plan * 0.5 + back);
	const hz = p.z + Math.sin(hH) * (plan * 0.5 + back);
	let chest = chain(translate(cx, chestY, cz), rotY(hC), rotZ(pitch * 0.85), rotX(p.roll));
	let hips = chain(translate(hx, hipY, hz), rotY(hH), rotZ(pitch), rotX(p.rollH));
	// Its height follows its feet: where a leg at its full length would not reach the paw it stands on (a paw down
	// off a slab's edge, a sit with the fore paws a little far out), that end of the body comes down to it. No paw
	// hangs short of the ground it is planted on.
	const short = (front: boolean, part: M4): number => {
		const j = front ? FX.shoulder : FX.hip;
		const [l1, l2] = front ? FX.front : FX.hind;
		const reach = (l1 + l2) * 0.985;
		let most = 0;
		for (let i = front ? 0 : 2; i < (front ? 2 : 4); i++) {
			const joint = xform(part, [j[0], j[1], (i % 2 === 0 ? -1 : 1) * j[2]]);
			const f = p.feet[i];
			// (A paw further out than four fifths of the leg counts as that far: the rest is the heel coming up, and
			// the body does not drop to the ground after a paw left behind.)
			const dh = Math.min(Math.hypot(f.x - joint[0], f.z - joint[2]), reach * 0.8);
			most = Math.max(most, joint[1] - (p.ground[i] + f.y + FX.ankle + Math.sqrt(reach * reach - dh * dh)));
		}
		return Math.min(most, 0.12);
	};
	// (Reared, the fore paws are not on the ground to come down to.)
	const downF = short(true, chest) * (1 - rear);
	const downH = short(false, hips);
	if (downF > 0) {
		chestY -= downF;
		chest = chain(translate(cx, chestY, cz), rotY(hC), rotZ(pitch * 0.85), rotX(p.roll));
	}
	if (downH > 0) {
		hipY -= downH;
		hips = chain(translate(hx, hipY, hz), rotY(hH), rotZ(pitch), rotX(p.rollH));
	}
	// (Hackles: the coat scaled up from its lowest line, so the back rises and the belly stays.)
	const hk = p.hackles ?? 0;
	const bristle = chain(translate(0, HACKLE_RISE * HACKLE_FROM * hk, 0), scale(1, 1 + HACKLE_RISE * hk, 1 + 0.25 * HACKLE_RISE * hk));
	out[ABONE.foxChest] = chain(chest, bristle, scale(1, p.breath, p.breath));
	out[ABONE.foxHips] = mul(hips, bristle);
	out[ABONE.foxBelly] = chain(translate((cx + hx) / 2, (chestY + hipY) / 2 - 0.005, (cz + hz) / 2), rotY(Math.atan2(-(cz - hz), cx - hx)), rotZ(pitch), rotX((p.roll + p.rollH) / 2), bristle, scale(1, 0.5 + 0.5 * p.breath, 0.5 + 0.5 * p.breath));

	// ---- legs ----
	const fwdC: V3 = [Math.cos(hC), 0, -Math.sin(hC)];
	const fwdH: V3 = [Math.cos(hH), 0, -Math.sin(hH)];
	const rightC: V3 = [Math.sin(hC), 0, Math.cos(hC)];
	const rightH: V3 = [Math.sin(hH), 0, Math.cos(hH)];
	const soles: V3[] = [];
	const planted: boolean[] = [];
	const legBones = [[ABONE.foxLFu, ABONE.foxLFl], [ABONE.foxRFu, ABONE.foxRFl], [ABONE.foxLHu, ABONE.foxLHl], [ABONE.foxRHu, ABONE.foxRHl]] as const;
	for (let i = 0; i < 4; i++) {
		const front = i < 2;
		const side = i % 2 === 0 ? -1 : 1;
		const j = front ? FX.shoulder : FX.hip;
		const joint = xform(front ? chest : hips, [j[0], j[1], side * j[2]]);
		const f = p.feet[i];
		let ankle: V3 = [f.x, p.ground[i] + f.y + FX.ankle, f.z];
		const fw = front ? fwdC : fwdH;
		// Reared: the fore legs reach up and out ahead at full stretch, swiping at the air by turns. (Not below a fifth
		// of the way up: there the paws are still planted where they stand, `planted` below.)
		const air = front ? rear : 0;
		const lift = smooth(0.2, 1, air);
		if (lift > 0) {
			const b = Math.sin((p.paw ?? 0) + (side < 0 ? 0 : Math.PI));
			const a = REAR_REACH.angle + REAR_REACH.swing * b;
			const len = REAR_REACH.stretch * (FX.front[0] + FX.front[1]);
			ankle = lerp3(ankle, [joint[0] + fw[0] * len * Math.cos(a), joint[1] + len * Math.sin(a), joint[2] + fw[2] * len * Math.cos(a)], lift);
		}
		const rt = front ? rightC : rightH;
		// Standing, a joint bends backward. Sitting, the hind knees come up and out beside the belly. Lying, nothing
		// sticks up: the elbows lie back along the chest, the knees flat out to the sides as haunches.
		const st = front ? POLE_STAND_F : POLE_STAND_H;
		const sitP: V3 = front ? st : [0.55, 0.8, 0.5];
		const lieP: V3 = front ? [-0.6, 0.12, 0.45] : [0.4, 0.22, 1];
		const ws = front ? 0 : p.sit;
		const wl = clamp(p.lie);
		// (Reared, the elbows bend a little down and back under the legs held out.)
		const pf = lerp(st[0] * (1 - ws - wl) + sitP[0] * ws + lieP[0] * wl, -0.6, air);
		const pu = lerp(st[1] * (1 - ws - wl) + sitP[1] * ws + lieP[1] * wl, -0.8, air);
		const po = (sitP[2] * ws + lieP[2] * wl) * side;
		const pole: V3 = [fw[0] * pf + rt[0] * po, pu, fw[2] * pf + rt[2] * po];
		const [l1, l2] = front ? FX.front : FX.hind;
		// A leg stretched to its end rolls up onto its toes: the heel comes off the ground and the paw stays where it is.
		const reach = (l1 + l2) * 0.985;
		const dh = Math.hypot(ankle[0] - joint[0], ankle[2] - joint[2]);
		if (dh < reach && air < 1) ankle[1] = Math.max(ankle[1], joint[1] - Math.sqrt(reach * reach - dh * dh));
		let k = leg2(joint, ankle, l1, l2, pole);
		// Lying, a fore elbow keeps `ELBOW_OVER` over the ground its paw is on: closed-form analytical swivel on the
		// 2-bone elbow circle `E_y(phi) = C_y + R*(u_y cos phi + v_y sin phi) >= over` (exact single acos, zero bisection).
		const over = p.ground[i] + ELBOW_OVER;
		if (front && wl > 0 && air === 0 && k.knee[1] < over) {
			const c = buildSwivelCircle(joint[0], joint[1], joint[2], ankle[0], ankle[1], ankle[2], l1, l2, pole[0], pole[1], pole[2], side, FOX_SWIVEL, 1e-4, 1e-4);
			const amp = Math.hypot(c.uy, c.vy);
			if (c.r * amp > 1e-7) {
				const alpha = Math.atan2(c.vy, c.uy);
				const req = clamp((over - c.cy) / (c.r * amp), -1, 1);
				const delta = Math.acos(req);
				const p1 = wrapAngle(alpha + delta);
				const p2 = wrapAngle(alpha - delta);
				const phi = (Math.abs(p1) <= Math.abs(p2) ? p1 : p2) * wl;
				swivelElbow(c, phi, FOX_ELBOW_SCR);
				k = { knee: [FOX_ELBOW_SCR[0], FOX_ELBOW_SCR[1], FOX_ELBOW_SCR[2]], foot: [c.hx, c.hy, c.hz] };
			}
		}
		out[legBones[i][0]] = hang(joint, k.knee, fw);
		out[legBones[i][1]] = hang(k.knee, k.foot, fw);
		soles.push([k.foot[0], k.foot[1] - FX.ankle, k.foot[2]]);
		// (In a hop or a leap the whole fox is off the ground, whatever its gait's clock says of a foot.)
		planted.push(f.planted && p.rise < 0.002 && air < 0.2);
	}

	// ---- neck and head ----
	const nb = xform(chest, FX.neckBase);
	const { neck, head, hp } = foxHead(nb, hC, pitch, p);
	out[ABONE.foxNeck] = neck;
	out[ABONE.foxHead] = head;
	out[ABONE.foxJaw] = chain(head, translate(FX.jaw[0], FX.jaw[1], FX.jaw[2]), rotZ(-0.75 * p.jaw));
	out[ABONE.foxEyes] = chain(head, translate(FX.eyes[0], FX.eyes[1], FX.eyes[2]), scale(1, Math.max(0.12, 1 - 0.88 * p.blink), 1));
	for (const [ear, side, bone] of [[p.earL, -1, ABONE.foxEarL], [p.earR, 1, ABONE.foxEarR]] as const)
		out[bone] = chain(head, translate(FX.ear[0], FX.ear[1], side * FX.ear[2]), rotY(-side * ear[0]), rotZ(0.9 * ear[1]), rotX(side * 0.25 * ear[1]));

	// ---- tail ----
	const tb = xform(hips, FX.tailBase);
	const fl = scale(1, p.fluff, p.fluff);
	const l3 = FX.tail[2];
	const [t1, ta, t2, tc, t3] = tailFrames(tb, hH, p.tailYaw, p.tailUp);
	out[ABONE.foxTail1] = mul(t1, fl);
	out[ABONE.foxTailA] = mul(ta, fl);
	out[ABONE.foxTail2] = mul(t2, fl);
	out[ABONE.foxTailB] = mul(tc, fl);
	out[ABONE.foxTail3] = mul(t3, fl);
	return { soles, planted, tailTip: xform(t3, [-(l3 - TAIL_LINK), 0, 0]), tailBase: tb, hipsH: hH, head: hp, nose: xform(head, [0.24, -0.03, 0]), neckBase: nb, chestH: hC, pitch };
}

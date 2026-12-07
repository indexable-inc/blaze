/**
 * The fox actor: body/head/tail fitting (`HEAD_FIT_NOSE`, `headMesh`, `tailHull`, `fitBody`, `fitTail`),
 * multi-level navigation (`climb`, `jump`, `along`, `onto`), and pose synthesis (`makePose`). Scene and outing
 * routines live in `fox-scenes.ts`.
 */
import { Math } from './dmath';
import { type M4, type V3, add, chain, clamp, fbm2, lerp, lerp3, mul, rotX, rotY, rotZ, scale, smooth, sub, translate, xform } from './math';
import { type Disc, type P2, type Pose, clear, dirOf, headingOf, pathLength, poseSearch, solidDist, turnTo, within } from './nav';
import { ABONE, FX, type FoxPose, RB, TAIL_LINK, TAIL_RS, TAIL_SECTION, TAIL_THICK, foxBones, foxHead, robotBody, robotBones, robotHead, tailFrames, tailPoints, tailTo } from './rig';
import { type Foot, Spring, Stepper, ease, easeAngle, foxGait, placeOf } from './gait';
import { BARK, BEG, BIRD_CREEP, CHASE, DIG, EXCITED, GROWL, HACKLES, HAPPY, HOPEFUL, JUMP, LEAN, NUDGE, PAWLIFT, POUNCE, PRESS, REAR, SAD, SHAKE, SHIVER, SIGH, SNEEZE, SNIFF, SNUGGLE, STALK, TAIL_FIRE, THORN, VISITOR, WIGGLE, YAWN } from './foxacts';
import { birdEye, birdFid, groundBirds } from './birds';
import { CLEAR, CLEAR_CTX, type Hull, WHO_HULL, boneBalls, boneCover, boneSupport, floorUnder, resetClearCtx } from './hull';
import { worksLaidPosts, worksSoft } from './projects';
import { fillOf, inWater } from './water';
import { type Around, BARREL_R, type Ball, FOX_FEET, FOX_SPINE, Give, HEAD_AT, HEAD_HALF, HEAD_RS, foxRoom, pushOut, solidDist3 } from './body';
import { FINDS, type FindName, FLOOR, type Leap, type Level, PLACES, POOLS, SURFACES, TOP_DEPTH, type Solid, drawnGroundAt, groundAt, heightAt, hopRoute, hopsFrom, levelOf, slabAt, topAt } from './world';
import {
	AWAY,
	BODY_GAP,
	type Deck,
	DT,
	FOX_ACTS,
	type FoxAct,
	HOMES,
	IDENT,
	ORDER,
	PAWS_LEVEL,
	PAW_SHORT,
	type Posture,
	ROBOT_ACTS,
	ROOF,
	type Run,
	S,
	SCRATCH,
	SEARCH_GAP,
	SLEEP_BREATH,
	SPOTS,
	type SceneName,
	type Spot,
	TAIL_LIE,
	TAIL_SWEEP,
	TAIL_TOUCH,
	TAIL_UP,
	TAIL_WAYS,
	THORN_AWAY,
	THORN_PAW,
	TURN_GAP,
	bump,
	headRoom,
	lieRoom,
	pawsSpread,
	span,
} from './sim-types';
import { type Flight, Footing, Walker, arcY, landing, raised } from './locomotion';
import {
	foxBandageOff,
	foxBirdPart,
	foxChasePart,
	foxExplore,
	foxInvestigate,
	foxMakeWay,
	foxNightPart,
	foxReflect,
	foxRoofOuting,
	foxScenePart,
	foxShelterPart,
	foxSniffAbout,
	foxStalkPart,
	foxStormPart,
	foxStoryPart,
	foxWatchFly,
} from './fox-scenes';
import type { Sim } from './sim';

/**
 * The nose's place among the head fit's points (`headMesh`'s: the head's mesh's foremost place, its muzzle's tip,
 * first): what scripts/hero-collide-check.ts holds to no pop and no shake as the nose.
 */
export const HEAD_FIT_NOSE = 0;
/** The head's mesh's ε-cover (hull.ts `boneCover`: every vertex including concave snout/cheek recesses within 16 mm), its foremost first (`HEAD_FIT_NOSE`). */
const headSupport = (() => {
	let s: Float64Array | null = null;
	return (): Float64Array => {
		if (s) return s;
		const at = boneCover(ABONE.foxHead, 0.016);
		let f = 0;
		for (let i = 3; i < at.length; i += 3) if (at[i] > at[f]) f = i;
		const o = Array.from(at);
		const nose = o.splice(f, 3);
		s = Float64Array.from([...nose, ...o]);
		return s;
	};
})();
/** How far from the neck's base the head's mesh may reach, its ears' tips the furthest (`Fox.fitTail`'s box of solids). */
const HEAD_REACH = FX.neck + 0.035 + 0.45;
/** How near the ground (m, past `HEAD_SKIN`) the head as posed may come before its fit keeps it out of the ground. */
const HEAD_GROUND_NEAR = 0.05;
/** How far off a solid or the floor the head's mesh's places are kept (its fit's balls are points on the mesh). */
const HEAD_SKIN = 0.003;
/**
 * The head as drawn, for its frame (rig.ts `foxHead`'s `head`), its jaw's opening and its ears' angles: the places on
 * the head's, the jaw's and each ear's mesh furthest out each way (hull.ts `boneSupport`: however a bone is turned,
 * its furthest out any way is one of them, to a few millimetres), the jaw and the ears posed on the head as rig.ts
 * `foxBones` poses them. What its solver keeps out of things (`Fox.fitTail`): a face of a solid, the ground or a
 * place's top meets the mesh at one of them first. `k` (1) scales them about each bone's root (`Sim.plant.blind`).
 */
export function headMesh(head: M4, jaw: number, earL: readonly [number, number], earR: readonly [number, number], k: number): V3[] {
	const out: V3[] = [];
	const put = (s: Float64Array, m: M4) => {
		for (let i = 0; i < s.length; i += 3) {
			const [x, y, z] = [s[i] * k, s[i + 1] * k, s[i + 2] * k];
			out.push([m[0] * x + m[4] * y + m[8] * z + m[12], m[1] * x + m[5] * y + m[9] * z + m[13], m[2] * x + m[6] * y + m[10] * z + m[14]]);
		}
	};
	put(headSupport(), head);
	put(boneSupport(ABONE.foxJaw), chain(head, translate(FX.jaw[0], FX.jaw[1], FX.jaw[2]), rotZ(-0.75 * jaw)));
	for (const [ear, side, bone] of [[earL, -1, ABONE.foxEarL], [earR, 1, ABONE.foxEarR]] as const)
		put(boneSupport(bone), chain(head, translate(FX.ear[0], FX.ear[1], side * FX.ear[2]), rotY(-side * ear[0]), rotZ(0.9 * ear[1]), rotX(side * 0.25 * ear[1])));
	return out;
}
/** Where each bone's places start among `headMesh`'s and where the last ends: the head's, the jaw's, each ear's. */
const headBones = (() => {
	let b: number[] | null = null;
	return (): readonly number[] => {
		if (b) return b;
		b = [0];
		for (const n of [headSupport().length, boneSupport(ABONE.foxJaw).length, boneSupport(ABONE.foxEarL).length, boneSupport(ABONE.foxEarR).length]) b.push(b[b.length - 1] + n / 3);
		return b;
	};
})();
/** The most a head place's ball may be (its skin and `Give`'s 18 mm cushion slack) for `headSure` to answer for it. */
const HEAD_SURE = 0.024;
/**
 * Which of `pts` (`headMesh`'s, 1 each) a ball of up to `HEAD_SURE` at surely touches nothing of
 * the head fit's world: each bone's places in one ball round them, clear of every box of `among` and every plate
 * (Hull `ballClear`), above the ground under it (`floorUnder` of that ball holds each smaller ball inside it), and
 * off `others`' balls and posts. So a bone in the open costs a ball, not its dozens of places; a place marked is
 * one the full test would find clear (what the fit's `out` skips).
 */
/** Reusable scratch buffers for fox clearance queries (module-level so `state.ts` ignores them). */
const FOX_PUSH = new Float64Array(3);
const FOX_PUSH_V3: V3 = [0, 0, 0];
let FOX_WORKS_AVOID: Disc[] = [];
let FOX_ROBOT_GROW: Float64Array | null = null;
let FOX_ROBOT_OFF: boolean[] | null = null;
function foxRobotClear(hull: Hull, laidHand: number): { grow: Float64Array; off: boolean[]; most: number } {
	const n = hull.pieces.length;
	if (!FOX_ROBOT_GROW || FOX_ROBOT_GROW.length !== n) {
		FOX_ROBOT_GROW = new Float64Array(n);
		FOX_ROBOT_OFF = new Array<boolean>(n);
		for (let i = 0; i < n; i++) {
			const b = hull.pieces[i].bone;
			FOX_ROBOT_GROW[i] =
				b === ABONE.robotFootL || b === ABONE.robotFootR
					? 0.035
					: b === ABONE.robotKey
						? 0.03
						: b === ABONE.robotArmL || b === ABONE.robotArmR || b === ABONE.robotForeL || b === ABONE.robotForeR
							? 0.025
							: 0.02;
		}
	}
	const skipBone = laidHand === 0 ? ABONE.robotForeL : laidHand === 1 ? ABONE.robotForeR : -1;
	for (let i = 0; i < n; i++) {
		const pc = hull.pieces[i];
		FOX_ROBOT_OFF![i] = pc.who !== WHO_HULL.robot || pc.bone === skipBone;
	}
	return { grow: FOX_ROBOT_GROW, off: FOX_ROBOT_OFF!, most: 0.035 };
}

/** Single enclosing sphere in head-local coordinates covering head, jaw, and both ears (for zero-alloc fast-path when `!this.head.ang`). */
const headEnclosing = (() => {
	let sph: { c: V3; r: number } | null = null;
	return (): { c: V3; r: number } => {
		if (sph) return sph;
		const pts = headMesh(IDENT, 0, [0, 0], [0, 0], 1);
		const c: V3 = [0, 0, 0];
		for (const p of pts) {
			c[0] += p[0] / pts.length;
			c[1] += p[1] / pts.length;
			c[2] += p[2] / pts.length;
		}
		let r2 = 0;
		for (const p of pts) {
			const dx = p[0] - c[0];
			const dy = p[1] - c[1];
			const dz = p[2] - c[2];
			const d2 = dx * dx + dy * dy + dz * dz;
			if (d2 > r2) r2 = d2;
		}
		// Pad by 0.06 m to conservatively cover any jaw opening and ear swivel range.
		sph = { c, r: Math.sqrt(r2) + 0.06 };
		return sph;
	};
})();
function headAllClear(headM: M4, shrink: number, hull: Hull, among: readonly Solid[], otherBalls: readonly Ball[], checkRobotHull: boolean): boolean {
	const sp = headEnclosing();
	const k = shrink;
	const x = sp.c[0] * k;
	const y = sp.c[1] * k;
	const z = sp.c[2] * k;
	const cx = headM[0] * x + headM[4] * y + headM[8] * z + headM[12];
	const cy = headM[1] * x + headM[5] * y + headM[9] * z + headM[13];
	const cz = headM[2] * x + headM[6] * y + headM[10] * z + headM[14];
	const r = sp.r * k + HEAD_SURE;
	const c: V3 = [cx, cy, cz];
	if (!hull.ballClear(c, r, among) || cy < floorUnder(cx, cz, r)) return false;
	if (checkRobotHull && hull.on[WHO_HULL.robot]) {
		const rB = WHO_HULL.robot * 6;
		const g = r + 0.04;
		if (cx >= hull.bodyBox[rB] - g && cx <= hull.bodyBox[rB + 3] + g && cy >= hull.bodyBox[rB + 1] - g && cy <= hull.bodyBox[rB + 4] + g && cz >= hull.bodyBox[rB + 2] - g && cz <= hull.bodyBox[rB + 5] + g) return false;
	}
	for (let i = 0; i < otherBalls.length; i++) {
		const o = otherBalls[i];
		const d = o.r + r;
		const dx = cx - o.p[0];
		const dy = cy - o.p[1];
		const dz = cz - o.p[2];
		if (dx * dx + dy * dy + dz * dz < d * d) return false;
	}
	return true;
}

function headSure(pts: readonly V3[], hull: Hull, among: readonly Solid[], otherBalls: readonly Ball[], checkRobotHull: boolean): Uint8Array {
	const b = headBones();
	const sure = new Uint8Array(pts.length);
	const rB = WHO_HULL.robot * 6;
	const rHull = checkRobotHull && hull.on[WHO_HULL.robot];
	for (let k = 0; k + 1 < b.length; k++) {
		const n = b[k + 1] - b[k];
		const c: V3 = [0, 0, 0];
		for (let i = b[k]; i < b[k + 1]; i++) for (let a = 0; a < 3; a++) c[a] += pts[i][a] / n;
		let r2 = 0;
		for (let i = b[k]; i < b[k + 1]; i++) {
			const [x, y, z] = [pts[i][0] - c[0], pts[i][1] - c[1], pts[i][2] - c[2]];
			r2 = Math.max(r2, x * x + y * y + z * z);
		}
		const r = Math.sqrt(r2) + HEAD_SURE;
		if (!hull.ballClear(c, r, among) || c[1] < floorUnder(c[0], c[2], r)) continue;
		if (rHull) {
			const g = r + 0.04;
			if (c[0] >= hull.bodyBox[rB] - g && c[0] <= hull.bodyBox[rB + 3] + g && c[1] >= hull.bodyBox[rB + 1] - g && c[1] <= hull.bodyBox[rB + 4] + g && c[2] >= hull.bodyBox[rB + 2] - g && c[2] <= hull.bodyBox[rB + 5] + g) continue;
		}
		const sq = (x: number, y: number, z: number, d: number) => x * x + y * y + z * z < d * d;
		if (otherBalls.some((o) => sq(c[0] - o.p[0], c[1] - o.p[1], c[2] - o.p[2], o.r + r))) continue;
		sure.fill(1, b[k], b[k + 1]);
	}
	return sure;
}

export class Fox extends Walker {
	/**
	 * A fox is a metre long from its nose to the root of its tail, and it goes nowhere that length does not fit.
	 * The route across the yard is planned for the circle at its middle, as the robot's is (nav.ts `Grid`); the two
	 * ends of every walk, and any turn, are planned for its whole body at its heading (nav.ts `poseSearch`): it
	 * comes round to its way by turning where it has room to and by stepping out to where it has when it has not, it
	 * walks the route, and it comes onto its mark by whatever steps, forward, back or sideways, bring it there
	 * facing as it will stand. Where it is asked to stand somewhere its body would not fit (nose first against the
	 * robot's barrel, the stove, a crate) it stands at the nearest place and facing that it does.
	 */
	override *goTo(x: number, z: number, face: number | null, speed: number): Run<boolean> {
		if (this.sim.plant.narrow) return yield* super.goTo(x, z, face, speed);
		yield* this.rise();
		const m = this.mover;
		let why = 'stopped four times on the way';
		let waited = 0;
		for (let tries = 0; tries < 4; tries++) {
			const goal = this.fitPose(x, z, face);
			if (!goal) {
				why = 'no room to stand there';
				break;
			}
			if (Math.hypot(goal[0] - m.x, goal[1] - m.z) < 0.03 && Math.abs(turnTo(m.h, goal[2])) < 0.04) return true;
			const route = this.plan(goal[0], goal[1], this.other().mover.still || tries > 0);
			if (!route) {
				if (!this.grid.path([m.x, m.z], [goal[0], goal[1]], [])) {
					why = 'no way at all';
					break;
				}
				// The robot stands in the only way: wait for it to move on, as one does, before thinking of something else.
				why = 'no way round the other one';
				const o = this.other().mover;
				// (Longer where the other is right there in a narrow place, busy at something: it is plainly the
				// thing to wait for.)
				if (waited > (Math.hypot(o.x - m.x, o.z - m.z) < 2.5 ? 18 : 7)) break;
				this.look([o.x, 0.6, o.z], 0.7);
				yield* this.wait(0.5);
				waited += 0.5;
				tries--;
				continue;
			}
			if (m.still && tries === 0) yield* this.windUp(route);
			if (yield* this.along(route, goal, speed)) return true;
			why = `stopped four times (the last ${this.stage})`;
			m.halt();
			yield* this.wait(0.25 + 0.4 * this.r());
		}
		m.halt();
		this.failed++;
		const o = this.other().mover;
		this.gaveUp.push(`${this.sim.time.toFixed(1)} s: ${why}, from (${m.x.toFixed(2)}, ${m.z.toFixed(2)}) to (${x.toFixed(2)}, ${z.toFixed(2)}); the other at (${o.x.toFixed(2)}, ${o.z.toFixed(2)})${o.still ? ' standing' : ' moving'}`);
		if (this.gaveUp.length > 200) this.gaveUp.shift();
		return false;
	}
	/** What the last go at a walk was doing when it was stopped. */
	private stage = '';
	/** Its walking, for a trace. */
	get walkState(): string {
		const m = this.mover;
		return `${this.stage || 'no walk yet'}; making for ${m.making}; refused for ${m.blocked.toFixed(2)} s; room ${this.roomAt(m.x, m.z, m.h).toFixed(3)}`;
	}
	/** One go at a walk: round to the route, along it, and onto the goal pose. False if it was stopped. */
	private *along(route: P2[], goal: Pose, speed: number): Run<boolean> {
		const m = this.mover;
		const slow = Math.min(speed, 0.75);
		const stopped = () => m.blocked > (this.other().yields ? 3.5 : 0.6);
		// (A walk of a few steps is all close quarters: straight to the pose.)
		if (pathLength(route) > 1.0) {
			const way = route.map((q): P2 => [q[0], q[1]]);
			// The route is walked to within a body's length of its end, if its end can be seen from there.
			let cut = 0.6;
			while (cut > 0 && way.length >= 2) {
				const a = way[way.length - 2];
				const b = way[way.length - 1];
				const l = Math.hypot(b[0] - a[0], b[1] - a[1]);
				if (l > cut + 0.05) {
					way[way.length - 1] = [b[0] - ((b[0] - a[0]) * cut) / l, b[1] - ((b[1] - a[1]) * cut) / l];
					cut = 0;
				} else if (way.length > 2) {
					way.pop();
					cut -= l;
				} else break;
			}
			for (let rescues = 0; ; rescues++) {
				// Round to its way: on the spot if it has the room, else by stepping out to where it has.
				yield* this.ease();
				const first = yield* this.onto(way);
				if (first?.length) {
					this.stage = 'coming round to its way';
					m.follow(first, slow);
					while (!m.arrived && !stopped()) yield;
					if (!m.arrived) return false;
				}
				this.stage = 'on its way';
				m.go(way, null, speed);
				while (!m.arrived && m.blocked < 0.35) yield;
				if (m.arrived || Math.hypot(way[way.length - 1][0] - m.x, way[way.length - 1][1] - m.z) < 0.25) break;
				// Refused a step (its nose at something on a bend, or the robot come by): it works its way back onto
				// the route past that, twice; then thinks again.
				if (rescues >= 2) {
					while (!m.arrived && !stopped()) yield;
					if (!m.arrived) return false;
					break;
				}
				// (What is left of the way, from where it has got to.)
				let near = 0;
				let nd = Infinity;
				for (let i = 0; i < way.length; i++) {
					const d = Math.hypot(way[i][0] - m.x, way[i][1] - m.z);
					if (d < nd) {
						nd = d;
						near = i;
					}
				}
				way.splice(0, near);
				if (way.length < 2) way.unshift([m.x, m.z]);
			}
		}
		yield* this.ease();
		const last = yield* this.manoeuvre(goal);
		this.stage = last ? 'stepping onto its place' : 'finding no steps onto its place';
		if (!last) {
			// No way found onto the pose from here: as near as the route goes, facing as it can.
			m.go(route, null, slow);
			while (!m.arrived && !stopped()) yield;
			return m.arrived && Math.hypot(goal[0] - m.x, goal[1] - m.z) < 0.3;
		}
		m.follow(last, slow);
		while (!m.arrived && !stopped()) yield;
		return m.arrived;
	}
	/**
	 * Out of a tight place before anything else: stopped with its nose (or its rump, or its flank) nearly on
	 * something, it takes a short step the way that gives it most room, as many as three times, until it has a
	 * hand's breadth all round. From there a turn is free and a way out can be found.
	 */
	*ease(): Run {
		const m = this.mover;
		for (let n = 0; n < 3; n++) {
			const here = this.roomAt(m.x, m.z, m.h);
			if (here >= SEARCH_GAP + 0.015) return;
			const c = Math.cos(m.h);
			const s = Math.sin(m.h);
			let best: Pose | null = null;
			let most = here + 0.01;
			for (const [f, r] of [[-0.1, 0], [0.1, 0], [0, 0.08], [0, -0.08], [-0.07, 0.07], [-0.07, -0.07]]) {
				const x = m.x + c * f + s * r;
				const z = m.z - s * f + c * r;
				// (The whole of the step must be an easing: its middle too.)
				const room = Math.min(this.roomAt(x, z, m.h), this.roomAt((x + m.x) / 2, (z + m.z) / 2, m.h) + 0.02);
				if (room > most && this.free(x, z, m.h)) {
					most = room;
					best = [x, z, m.h];
				}
			}
			if (!best) return;
			this.stage = 'easing out of a tight place';
			m.follow([best], 0.35);
			while (!m.arrived && m.blocked < 0.3) yield;
			if (!m.arrived) return m.halt();
		}
	}
	/** The poses that bring it from where it is onto `way`, heading along it; null if it is there already or no such steps were found. */
	private *onto(way: P2[]): Run<Pose[] | null> {
		const m = this.mover;
		const on = (x: number, z: number, h: number): boolean => {
			let s = 0;
			for (let i = 1; i < way.length && s < 1.6; i++) {
				const ax = way[i - 1][0];
				const az = way[i - 1][1];
				const dx = way[i][0] - ax;
				const dz = way[i][1] - az;
				const len = Math.hypot(dx, dz) || 1e-6;
				const t = clamp(((x - ax) * dx + (z - az) * dz) / (len * len));
				if (s + t * len > 0.12 && Math.hypot(x - ax - dx * t, z - az - dz * t) < 0.09 && Math.abs(turnTo(h, headingOf(dx, dz))) < 0.35) return true;
				s += len;
			}
			return false;
		};
		// (Heading the way the route goes a few steps on, it simply walks.)
		let ahead = way[way.length - 1];
		for (let i = 1, s = 0; i < way.length; i++) {
			s += Math.hypot(way[i][0] - way[i - 1][0], way[i][1] - way[i - 1][1]);
			if (s >= 0.35) {
				ahead = way[i];
				break;
			}
		}
		if (Math.abs(turnTo(m.h, headingOf(ahead[0] - m.x, ahead[1] - m.z))) < 0.35) return null;
		return yield* this.manoeuvre(on);
	}
	/** The room its whole length has at a pose, as a search asks it (thousands of times: from the grid's distances). */
	private roomFast = (x: number, z: number, h: number): number => {
		if (!within(this.grid.bounds, x, z, 0.12)) return -1;
		const rm = this.robotNear;
		const c = Math.cos(h);
		const s = Math.sin(h);
		const avoid = this.mover.level === 0 && FOX_WORKS_AVOID.length > 0 ? FOX_WORKS_AVOID : null;
		let room = Infinity;
		for (const [d, r] of FOX_SPINE) {
			const px = x + c * d;
			const pz = z - s * d;
			// (As the step's own test has it, `free`: a gap from what stands as high as its body and from the robot;
			// off the footprint of what lies lower.)
			room = Math.min(room, this.deck.walls.at(px, pz) - r, Math.hypot(px - rm.x, pz - rm.z) - BARREL_R - r);
			// (Its feet, under its chest and its hips, with a little to spare for the measure.)
			if (Math.abs(d) <= 0.2) room = Math.min(room, this.deck.lows.at(px, pz) - r - 0.02 + SEARCH_GAP);
			if (avoid && Math.abs(d) <= 0.25) {
				for (let i = 0; i < avoid.length; i++) {
					const a = avoid[i];
					room = Math.min(room, Math.hypot(px - a.x, pz - a.z) - a.r);
				}
			}
		}
		return room;
	};
	/** What a pose costs besides its length: a tail with nowhere to lie straight, and close quarters. */
	private tailCost = (x: number, z: number, h: number): number => {
		const c = Math.cos(h);
		const s = Math.sin(h);
		let cost = 0;
		for (const d of [-0.5, -0.7, -0.88]) cost += Math.max(0, 0.16 - this.deck.walls.at(x + c * d, z - s * d)) * 4;
		return cost;
	};
	/**
	 * The room the thick of its tail has behind it at a pose, held straight: what a turn sweeps round. (Its last
	 * third bends and lifts out of the way.)
	 */
	private tailSweep = (x: number, z: number, h: number): number => {
		const rm = this.robotNear;
		const c = Math.cos(h);
		const s = Math.sin(h);
		let room = Infinity;
		for (const [d, r] of TAIL_SWEEP) {
			const px = x - c * d;
			const pz = z + s * d;
			room = Math.min(room, this.deck.walls.at(px, pz) - r, Math.hypot(px - rm.x, pz - rm.z) - BARREL_R - r);
		}
		return room;
	};
	/**
	 * Whether its tail has somewhere to lie at a pose: straight out behind, or swung round to one side. (A place to
	 * stand or to turn to is one where it has: the tail is two thirds of a metre of brush, and does not fold into
	 * a hand's breadth between its rump and a wall.)
	 */
	private tailFits = (x: number, z: number, h: number): boolean => {
		for (const swing of TAIL_WAYS) if (this.tailRoom(x, z, h, swing) >= 0) return true;
		return false;
	};
	/** The room a tail has at a pose, lying out from its root swung so far round from straight behind (`lieRoom`, among the solids of its level and by the robot where it is). */
	private tailRoom(x: number, z: number, h: number, swing: number, lie: readonly (readonly [number, number])[] = TAIL_LIE): number {
		return lieRoom(x, z, h, swing, (px, pz) => this.deck.walls.at(px, pz), this.robotNear, BARREL_R + 0.05, lie);
	}
	/**
	 * How far to its right the tail lies now, metres (to its left, negative): the middle and end of it, off the line
	 * of its spine. The side a positive swing at the root would carry it to is the right. (Folded back on itself
	 * against a wall, its joints' angles sum to little: where it lies is the measure.)
	 */
	private tailLies(): number {
		const pts = this.tail.pts;
		if (!pts) return 0;
		const m = this.mover;
		const s = Math.sin(m.h);
		const c = Math.cos(m.h);
		let lat = 0;
		// (From the middle of its second length: `tailHull`.)
		for (let j = tailLiesFrom(); j < pts.length; j++) lat += (pts[j][0] - m.x) * s + (pts[j][2] - m.z) * c;
		return lat / (pts.length - tailLiesFrom());
	}
	/**
	 * The tail of a fox sat or lain down, round to its side: swung so far at the root and at each joint, and at the
	 * root further than that where something stands close behind (sat with its back to the cabinets, the tail
	 * leaves its rump sideways and not backward into them, to fold there).
	 */
	private curlTail(root: number, mid: number, end: number): [number, number, number] {
		const m = this.mover;
		const s = -this.side;
		let a = root;
		if (!this.sim.plant.tail && !this.sim.plant.narrow) {
			// (Carried round to that side as it stood, for want of room behind: it sits with its tail where it is, and
			// keeps it there while it sits. Brought back in behind it to curl, it would fold against the wall.)
			const held = this.tailWay === this.tailWay && Math.sign(this.tailWay) === s ? Math.abs(this.tailWay) : 0;
			const first = Math.max(root, held, this.curled);
			for (const w of [first, 1.3, 1.8, 2.2]) {
				a = Math.max(first, w);
				if (this.tailRoom(m.x, m.z, m.h, s * a, TAIL_LIE.slice(0, 2)) >= 0.015) break;
			}
			this.curled = a > root ? a : 0;
		}
		const k = root / a;
		return [s * a, s * mid * k, s * end * k];
	}
	/**
	 * How a standing fox holds its tail where it is: straight out behind (0), swung round to one side from the root
	 * (so many radians), or up over its back (NaN), by the room a tail lying each way would have. A fox backed up to
	 * a wall, or turning beside one, carries its tail aside before the wall is there to bend it; and it keeps to the
	 * way it has while that has room.
	 */
	private tailWay = 0;
	/**
	 * Being made at its place (the constructor's first poses): its tail lies whichever way has room from the first,
	 * there being no swing round from straight behind it to sweep. (Made by a wall, a tail swung only through open
	 * air has no way out from behind it, and would go up over its back and thrash.)
	 */
	private placing = true;
	/** How far round at the root a sitting or lying fox's tail is held, where that is further than its curl asks. */
	private curled = 0;
	/** Its tail up over its back as `tailHold` sends it (NaN), most of the way: from there it may come down any way with room. */
	/** Sent up over its back (`tailHold` NaN) and not yet down again where it is now sent: it swings round up there. */
	private tailDown = false;
	/** The way its tail was last carried, lying (`tailHold`, not NaN): sent up, it is lifted there. */
	private tailFrom = 0;
	private get tailIsUp(): boolean {
		return !this.tail.ang || this.tail.ang[3] >= TAIL_UP[3] * 0.8;
	}
	private tailHold(): number {
		const m = this.mover;
		const of = (w: number) => (w !== w ? 0.03 : this.tailRoom(m.x, m.z, m.h, w));
		const now = this.tailWay;
		this.curled = 0;
		// (Round to the side it lies on already, if it will go either way: it is not asked to cross behind itself.)
		const lat = this.tailLies();
		// (Only a way it can swing round to from where it lies, with room all the way: a tail does not pass through
		// a cabinet's corner to lie along its front, nor back through a crate to trail behind again. Where no way is
		// open it goes up over its back, and comes down from there: once it is up (`tailIsUp`). Sent up, it is still
		// where it lay till it gets there, and asked straight back down behind it would sweep through the crate that
		// shut its way.)
		const from = this.tail.ang ? clamp(this.tail.ang[0] + this.tail.ang[1], -1.8, 1.8) : now !== now ? 0 : now;
		const open = (w: number) => {
			if ((now !== now && this.tailIsUp) || this.placing) return true;
			const n = Math.ceil(Math.abs(w - from) / 0.3);
			for (let i = 1; i < n; i++) if (of(from + ((w - from) * i) / n) < -0.02) return false;
			return true;
		};
		if (of(0) >= (now === 0 ? 0.015 : 0.06) && (now === 0 || open(0))) return (this.tailWay = 0);
		// (It keeps to the way it has while that has room: unless, sat down meanwhile, its tail came to lie the other
		// side.)
		if (of(now) >= 0.015 && !(now === now && now !== 0 && Math.abs(lat) > 0.08 && Math.sign(now) !== Math.sign(lat))) return now;
		let best = Number.NaN;
		let most = 0.03;
		for (const w of TAIL_WAYS) {
			const r = of(w) - Math.abs(w) * 0.01 + (Math.abs(lat) > 0.05 && Math.sign(w) === Math.sign(lat) ? 0.06 : 0);
			if (w !== 0 && r > most && open(w)) {
				most = r;
				best = w;
			}
		}
		return (this.tailWay = best);
	}
	/** Steps for its whole body from where it is to a pose, or to any pose `goal` accepts (nav.ts `poseSearch`). */
	*manoeuvre(goal: Pose | ((x: number, z: number, h: number) => boolean)): Run<Pose[] | null> {
		const m = this.mover;
		// (It stands the few steps the search takes: a moment's thought before a turn in a tight place.)
		FOX_WORKS_AVOID = m.level === 0 ? worksSoft(this.sim, true).map((d) => ({ x: d.x, z: d.z, r: Math.max(0.14, d.r - 0.06) })) : [];
		try {
			return yield* poseSearch([m.x, m.z, m.h], this.roomFast, this.tailCost, goal, SEARCH_GAP, 1.3, 4000, this.tailSweep);
		} finally {
			FOX_WORKS_AVOID = [];
		}
	}
	/**
	 * Where to stand for a wish to stand at (x, z) facing `face` (null: any way): there, if its whole length fits
	 * there; else the nearest facing, then the nearest place, at which it does. Null if nothing within half a metre
	 * will do.
	 */
	fitPose(x: number, z: number, face: number | null): Pose | null {
		const m = this.mover;
		const coming = Math.hypot(x - m.x, z - m.z) > 0.05 ? headingOf(x - m.x, z - m.z) : m.h;
		const f0 = face ?? coming;
		if (this.sim.story.phase !== 'none') return [x, z, f0];
		const need = TURN_GAP + 0.05;
		const avoid = m.level === 0 ? worksSoft(this.sim, true) : [];
		const clearOfWorks = (px: number, pz: number) => {
			for (let i = 0; i < avoid.length; i++) {
				const d = avoid[i];
				if (Math.hypot(px - d.x, pz - d.z) < d.r) return false;
			}
			return true;
		};
		let best: Pose | null = null;
		let cost = Infinity;
		for (let ring = 0; ring <= 5 && !best; ring++) {
			const n = ring ? 12 : 1;
			for (let a = 0; a < n; a++) {
				const px = x + ring * 0.1 * Math.cos((a / n) * 2 * Math.PI);
				const pz = z + ring * 0.1 * Math.sin((a / n) * 2 * Math.PI);
				if (ring && !this.grid.open(px, pz)) continue;
				if (!clearOfWorks(px, pz)) continue;
				for (let k = 0; k <= 12; k++)
					for (const side of k ? [1, -1] : [1]) {
						const h = f0 + (side * k * Math.PI) / 12;
						const c = k * (face === null ? 0.01 : 0.05) + this.tailCost(px, pz, h) * 0.2;
						if (c >= cost || this.roomFast(px, pz, h) < need || !this.tailFits(px, pz, h)) continue;
						cost = c;
						best = [px, pz, h];
					}
			}
		}
		return best;
	}
	/** Turns to face `h`: on the spot the way round on which its whole length sweeps through nothing, or, where neither way is free, by stepping out to where it can turn and back. */
	override *turnTo(h: number): Run {
		yield* this.rise();
		const m = this.mover;
		if (this.sim.plant.narrow) return yield* super.turnTo(h);
		if (this.sim.story.phase !== 'none') this.turnVia(h);
		else {
			yield* this.ease();
			const to = m.h + turnTo(m.h, h);
			// Where a turn on the spot would leave its tail folded against something, it turns to that heading at the
			// nearest place where it does not.
			const here = this.roomFast(m.x, m.z, to) >= SEARCH_GAP && this.tailFits(m.x, m.z, to);
			let poses = here ? yield* this.manoeuvre([m.x, m.z, to]) : null;
			poses ??= yield* this.manoeuvre((x, z, hh) => Math.abs(turnTo(hh, to)) < 0.14 && this.roomFast(x, z, hh) >= SEARCH_GAP + 0.02 && this.tailFits(x, z, hh));
			if (poses) m.follow(poses, 0.6);
			else this.turnVia(h);
		}
		while (!m.arrived && m.blocked < 1.2) yield;
		if (!m.arrived) m.halt();
	}
	/**
	 * Starts a turn on the spot and returns at once (the story's turns run on its clock, at marks made for them):
	 * the way round on which its whole length sweeps through the least.
	 */
	turnVia(h: number): void {
		const m = this.mover;
		if (this.sim.plant.narrow) return m.turn(h);
		const d = turnTo(m.h, h);
		const least = (dir: number) => {
			const span = dir * d > 0 ? Math.abs(d) : 2 * Math.PI - Math.abs(d);
			let room = Infinity;
			for (let a = 0.1; a < span; a += 0.1) room = Math.min(room, this.roomFast(m.x, m.z, m.h + dir * a));
			return room;
		};
		const short = Math.sign(d) || 1;
		m.turn(h, least(short) >= TURN_GAP || least(short) >= least(-short) ? short : -short);
	}
	/** Whether something stands within its tail's reach (as of its last pose). */
	private crowded = false;
	/** The head and neck as joints that give way. */
	readonly head = new Give([0.0006, 0.0006, 0.0004], 0.03);
	/** Its body as balls, as of its last pose (skull, muzzle, nose, neck, chest, belly, hips), and its tail's while that is being solved. */
	balls: Ball[] = [];
	tailBalls: Ball[] = [];
	/** `tailHull`'s scratch. */
	private tailBuf: number[] = [];
	/** The world's solids within its head's reach, this step (`fitTail`; scratch). */
	private headNear: Solid[] = [];
	/** The world's solids within its tail's reach, this step (`fitTail`; scratch). */
	private tailNear: Solid[] = [];
	/** The solids that are walls to it where it stands now. */
	private walls: Solid[] = [];
	/** The low things near it (a lump, a root), which its body passes over and its feet do not tread on. */
	private lows: Solid[] = [];
	/** The least room its whole length would have at a place and heading, among what is near it now. */
	roomAt(x: number, z: number, h: number, walls: readonly Solid[] = this.walls): number {
		const rm = this.robotNear;
		return foxRoom(x, z, h, walls, [{ x: rm.x, z: rm.z, r: BARREL_R, top: 1.4 }], this.robotLimbs);
	}
	/**
	 * The floor under a point of its body (its head, its tail): the top of the level it stands on. In a jump, the
	 * highest top of the two it is between that the point is over and not under (world.ts `TOP_DEPTH`), else the ground.
	 */
	private floorAt(p: V3): number {
		const m = this.mover;
		const f = m.flight;
		if (!f) return groundAt(p[0], p[2], m.level);
		let floor = groundAt(p[0], p[2]);
		for (const lv of [m.level, f.to]) {
			if (!lv || !within(SURFACES[lv].at, p[0], p[2], 0)) continue;
			const top = topAt(lv, p[0], p[2]);
			if (p[1] > top - TOP_DEPTH) floor = Math.max(floor, top);
		}
		return floor;
	}
	/**
	 * The floor under a point of its body as the picture draws it: on the ground, world.ts `drawnGroundAt` (the slabs'
	 * top to their own edge, what the collide check measures against); up on a level or in a jump, `floorAt`. What
	 * its trunk (`fitBody`) and its tail (`fitTail`) are kept over.
	 */
	private drawnFloorAt(p: V3): number {
		const m = this.mover;
		if (m.level || m.flight) return this.floorAt(p);
		// Slab-edge safe: a bone's bottom edge between two support vertices can overhang a slab step by ~3 cm.
		return Math.max(drawnGroundAt(p[0], p[2]), floorUnder(p[0], p[2], 0.035) - 0.035);
	}
	/**
	 * How high the middle of a ball of radius `R` at `p` must be to touch no floor as drawn: on the ground, hull.ts
	 * `floorUnder` (the earth under all of it, and a slab's edge by the ball's own curve); up on a level or in a
	 * jump, `floorAt` and its radius.
	 */
	private tailFloor(p: V3, R: number): number {
		const m = this.mover;
		return m.level || m.flight ? this.floorAt(p) + R : floorUnder(p[0], p[2], R);
	}
	/** What it has to keep out of on the level it stands on (`Sim.deck`). */
	private get deck(): Deck {
		return this.sim.deck(this.mover.level);
	}
	/** The robot where its ways and its room must keep from it: where it is, if the two are on one level; else nowhere near. */
	private get robotNear(): { x: number; z: number } {
		const rm = this.sim.robot.mover;
		return rm.level === this.mover.level ? rm : AWAY;
	}
	private get robotLimbs(): readonly Ball[] {
		if (this.sim.robot.mover.level !== this.mover.level) return [];
		const kb = this.sim.robot.keyBall;
		return kb.r > 0 ? this.sim.robot.limbs.concat(kb) : this.sim.robot.limbs;
	}
	/** Every step and every turn is held to its whole length: nose to the root of its tail out of every wall and of the robot, or going that way. */
	/**
	 * Whether it may be at (x, z) heading `h`. Its body is its length at its heading, not a circle (side on to a
	 * wall it stands a hand's breadth off it; nose on, a head's length): every part of its spine keeps a gap from
	 * what stands as high as its body and from the robot, and off the footprint of what lies lower (a lump, a root:
	 * it does not tread on them). A pose with less room may only be left for one with more.
	 */
	override free(x: number, z: number, h: number): boolean {
		if (this.sim.plant.narrow) return super.free(x, z, h);
		const m = this.mover;
		// (On the ground its middle keeps in the clearing; up on a ledge, every paw keeps on it.)
		if (m.level) {
			const [c, s] = dirOf(h);
			if (!FX.feet.every(([a, b]) => within(SURFACES[m.level].at, x + a * c - b * s, z + a * s + b * c, 0))) return false;
		} else if (!within(this.grid.bounds, x, z, 0.12)) return false;
		// (Walking, its body sways a hand's breadth; turning where it stands, or stepping with care, it does not.)
		const gap = lerp(TURN_GAP, BODY_GAP, clamp((Math.hypot(x - m.x, z - m.z) / DT - 0.3) / 0.5));
		// (Its tail squeezed behind it with nowhere to go, it does not back onto it: no step that takes the root of its
		// tail nearer what squeezes it. For half a second, while the tail gets out of the way, up over its back; a
		// fox is not held where it stands by its own tail for longer.)
		if (this.tail.deep > 0.005 && m.blocked < 0.5 && (x - m.x) * Math.cos(m.h) - (z - m.z) * Math.sin(m.h) < -1e-4) {
			const f = this.deck.walls;
			const was = f.at(m.x - Math.cos(m.h) * 0.3, m.z + Math.sin(m.h) * 0.3);
			const will = f.at(x - Math.cos(h) * 0.3, z + Math.sin(h) * 0.3);
			if (will < was - 1e-4 && will < 0.5) return false;
		}
		// (And squeezed by the turn it is making, it stops turning till the tail has got out of the way: lifted over
		// its back, body.ts `Give`.)
		if (this.tail.deep > 0.002 && m.blocked < 0.5 && h !== m.h && x === m.x && z === m.z) return false;
		// Each of the three is held to on its own: room made from the robot is not to be spent on a wall.
		const rm = this.robotNear;
		const post = [{ x: rm.x, z: rm.z, r: BARREL_R, top: 1.4 }];
		// (What gives way to it, it keeps off as it goes, but is not held by: the robot's hands, which are solved
		// round a fox, and its own head against a wall, which turns aside. Stood refused by those alone for a moment,
		// it goes on for a second or two and they give. Wedged between a hand and a crate with the robot waiting on
		// it to move, it would otherwise stand there for good.)
		const giving = this.sim.time < this.pastSoft;
		const limbs = giving ? [] : this.robotLimbs;
		const ok = (will: number, was: () => number) => will >= gap || will > was() + 1e-5;
		const laidPosts = m.level === 0 ? worksLaidPosts(this.sim) : [];
		if (
			!ok(foxRoom(x, z, h, this.walls, [], []), () => foxRoom(m.x, m.z, m.h, this.walls, [], [])) ||
			!ok(foxRoom(x, z, h, [], post, []), () => foxRoom(m.x, m.z, m.h, [], post, [])) ||
			!ok(foxRoom(x, z, h, this.lows, [], [], FOX_FEET) + gap, () => foxRoom(m.x, m.z, m.h, this.lows, [], [], FOX_FEET) + gap) ||
			(laidPosts.length > 0 && !ok(foxRoom(x, z, h, [], laidPosts, [], FOX_FEET) + gap, () => foxRoom(m.x, m.z, m.h, [], laidPosts, [], FOX_FEET) + gap))
		)
			return false;
		let soft = limbs.length === 0 || ok(foxRoom(x, z, h, [], [], limbs), () => foxRoom(m.x, m.z, m.h, [], [], limbs));
		// (And its head as it really holds it, turned to look at something: a step or a turn does not swing its nose
		// into a wall or into the robot. Turned aside, its nose is a hand's length off the line of its spine.)
		if (soft && this.balls.length) {
			const [wall, bot] = this.headRoom(x, z, h);
			if (wall < 0.012 || bot < 0.012) {
				const [wall0, bot0] = this.headRoom(m.x, m.z, m.h);
				if (bot < 0.012 && bot <= bot0 + 1e-5) return false;
				if (!giving && wall < 0.012 && wall <= wall0 + 1e-5) soft = false;
			}
		}
		if (soft) return true;
		if (m.blocked > 0.4) {
			this.pastSoft = this.sim.time + 1.5;
			return true;
		}
		return false;
	}
	/** Until when it goes on past what gives way to it (the robot's hands, its own turned head by a wall). */
	private pastSoft = -1;
	/** The room its head, muzzle and nose would have, as they are held now, with its body at a pose: from the walls, and from the robot (barrel and wind-up key). */
	private headRoom(x: number, z: number, h: number): [walls: number, robot: number] {
		const m = this.mover;
		const rm = this.sim.robot.mover;
		const kb = rm.level === m.level && this.sim.robot.keyBall.r > 0 ? this.sim.robot.keyBall : null;
		const c = Math.cos(h - m.h);
		const s = Math.sin(h - m.h);
		let wall = Infinity;
		let bot = Infinity;
		for (let i = 0; i < 3; i++) {
			const b = this.balls[i];
			const rx = b.p[0] - m.x;
			const rz = b.p[2] - m.z;
			const p: V3 = [x + rx * c + rz * s, b.p[1], z - rx * s + rz * c];
			for (const w of this.walls) wall = Math.min(wall, solidDist3(w, p) - b.r);
			bot = Math.min(bot, Math.hypot(p[0] - rm.x, p[2] - rm.z) - b.r - BARREL_R);
			if (kb) bot = Math.min(bot, Math.hypot(p[0] - kb.p[0], p[1] - kb.p[1], p[2] - kb.p[2]) - b.r - kb.r);
		}
		return [wall, bot];
	}
	/** How much of the turn of its head it is let: less with its nose a hand off the robot's barrel. */
	private headIn = 1;
	/** How the tail is giving way, in words: for the nav check's `--why`. */
	get tailState(): string {
		const f = (v: readonly number[]) => v.map((x) => x.toFixed(2)).join(' ');
		const a = this.tail.ang;
		return `tail to side ${this.side}, held ${this.tailWay !== this.tailWay ? 'up' : this.tailWay} (room ${TAIL_WAYS.map((w) => this.tailRoom(this.mover.x, this.mover.z, this.mover.h, w).toFixed(2)).join(' ')}), ${this.tail.deep > 0 ? `${(this.tail.deep * 1000).toFixed(0)} mm in, ` : ''}${a ? `solved: swing ${f(a.slice(0, 3))}, lift ${f(a.slice(3))}` : 'as posed'}`;
	}
	/** The tail as joints that give way, and where its root and the hips' heading were a step ago. */
	// (Its tip goes no faster than four metres a second: a brush, not a whip.)
	readonly tail = new Give([0.002, 0.0006, 0.0006, 0.002, 0.0006, 0.0006], 0.055);
	private tBase: V3 = [0, 0, 0];
	private tHead = 0;
	tailScratch: M4[] = [];
	/** The trunk's two ends raised off the ground (`FoxPose.lift`: chest, hips), as `fitBody` eases them. */
	private lift0: [number, number] = [0, 0];
	/**
	 * Each end of the trunk raised to clear the ground under it, where it lies, sits or curls over a slab's step or a
	 * rise its feet are not on (rig.ts `FoxPose.lift`): the lowest places of the chest and the upper fore legs (the
	 * front end), the hips and the upper hind legs (the back), and the belly (both; hull.ts `boneSupport`), kept 2 mm
	 * over the ground as drawn there (world.ts `drawnGroundAt`, what the picture and the collide check have; up on a
	 * level or in a leap, the level's top, `floorAt`). One rule for every posture: a standing body is well clear and
	 * nothing is raised. Up at once (a lift asked is a part in the ground now), down slowly. The lift is solved, not
	 * guessed: raised, an end's upper legs rise by less than it does (the paws stay put and the leg folds round its
	 * elbow or knee), so it is posed again with the lift found and raised by what is still short, a few times over.
	 */
	private fitBody(pose: FoxPose, dt: number) {
		const m0 = this.mover;
		const cur = this.lift0;
		const goal: [number, number] = [cur[0], cur[1]];
		// (Up to 8 rounds: a fore leg folding fast as the fox lies down rises by a small share of each, and 4 left it short.)
		for (let round = 0; round < 8; round++) {
			// (Posed with the lift found so far: what is asked is on top of that.)
			pose.lift = [goal[0], goal[1]];
			foxBones(pose, this.tailScratch);
			const want: [number, number] = [-Infinity, -Infinity];
			for (const [bone, ends] of [[ABONE.foxChest, [0]], [ABONE.foxLFu, [0]], [ABONE.foxRFu, [0]], [ABONE.foxBelly, [0, 1]], [ABONE.foxHips, [1]], [ABONE.foxLHu, [1]], [ABONE.foxRHu, [1]]] as const) {
				const sup = boneSupport(bone, bone === ABONE.foxHips);
				const m = this.tailScratch[bone];
				for (let k = 0; k < sup.length; k += 3) {
					const p = xform(m, [sup[k], sup[k + 1], sup[k + 2]]);
					const short = this.drawnFloorAt(p) + 0.003 - p[1];
					for (const e of ends) want[e] = Math.max(want[e], short);
				}
			}
			// (The first round as before: the lift it has and what is asked on top, down as well as up.)
			if (round === 0) for (const e of [0, 1]) goal[e] = Math.max(0, goal[e] + want[e]);
			else if (want[0] > 0.0005 || want[1] > 0.0005) for (const e of [0, 1]) goal[e] += Math.max(0, want[e]);
			else break;
			if (goal[0] <= cur[0] && goal[1] <= cur[1]) break;
		}
		// (Up at once: eased even over a few milliseconds, an eighth of a lift asked stayed in the ground for a step.)
		const next: [number, number] = [
			goal[0] > cur[0] ? goal[0] : ease(cur[0], goal[0], dt, 0.25),
			goal[1] > cur[1] ? goal[1] : ease(cur[1], goal[1], dt, 0.25),
		];
		// When an end eases downward (e.g. near a slab edge), verify the eased height stays clear of the floor.
		if (next[0] < cur[0] || next[1] < cur[1]) {
			pose.lift = [next[0], next[1]];
			foxBones(pose, this.tailScratch);
			const want: [number, number] = [-Infinity, -Infinity];
			for (const [bone, ends] of [[ABONE.foxChest, [0]], [ABONE.foxLFu, [0]], [ABONE.foxRFu, [0]], [ABONE.foxBelly, [0, 1]], [ABONE.foxHips, [1]], [ABONE.foxLHu, [1]], [ABONE.foxRHu, [1]]] as const) {
				const sup = boneSupport(bone, bone === ABONE.foxHips);
				const m = this.tailScratch[bone];
				for (let k = 0; k < sup.length; k += 3) {
					const p = xform(m, [sup[k], sup[k + 1], sup[k + 2]]);
					const short = this.drawnFloorAt(p) + 0.003 - p[1];
					for (const e of ends) want[e] = Math.max(want[e], short);
				}
			}
			for (const e of [0, 1]) if (want[e] > 0) next[e] += want[e];
		}
		this.lift0[0] = next[0];
		this.lift0[1] = next[1];
		pose.lift = [this.lift0[0], this.lift0[1]];
	}
	/**
	 * The tail meets things: where it would lie in a solid, in the robot or under the ground it swings round its
	 * root and lifts until it is clear (the least change that clears it, eased, started a few centimetres early so
	 * it bends away before it touches), with the far lengths curling on round. It falls back as the room returns.
	 */
	private fitTail(pose: FoxPose, dt: number) {
		const sim = this.sim;
		if (sim.plant.tail) return;
		const m = this.mover;
		const rm = this.robotNear;
		const deck = this.deck;
		// (In a leap between two levels, what stands on the level it lands on as well: jumping down off the drum, the
		// drum itself, which is no solid of the drum's top.)
		const landing = m.flight && m.flight.to !== m.level ? this.sim.deck(m.flight.to) : null;
		let near = (landing ? deck.solids.concat(landing.solids) : deck.solids).filter((s) => solidDist(s, m.x, m.z) < 1.0);
		const robot = Math.hypot(rm.x - m.x, rm.z - m.z) < 1.5;
		this.crowded = robot || near.some(deck.tall);
		// ---- the head and neck first: turned aside and lifted off whatever the skull, the muzzle or the nose would be in ----
		let base = foxBones(pose, this.tailScratch);
		// (The robot's arms, barrel, shoes, and wind-up key where it leans: taken a little big, for the step it takes
		// before the fox's next. Less the robot's hand laid on it in a scene, `Sim.touch`: the head leans into that hand.)
		const laidHand = sim.touch ? sim.touch.hand : -1;
		const laid = sim.touch ? (sim.touch.hand ? 5 : 2) : -1;
		const useRobotHull = robot && sim.hull.on[WHO_HULL.robot];
		const kb = sim.robot.keyBall;
		const fallbackLimbs =
			robot && !useRobotHull
				? sim.robot.barrel
						.map((b) => ({ p: b.p, r: b.r + 0.02 }))
						.concat(sim.robot.limbs.filter((_, k) => k !== laid).map((b) => ({ p: b.p, r: b.r + 0.025 })))
						.concat(sim.robot.shoes.map((b) => ({ p: b.p, r: b.r + 0.035 })))
						.concat(kb.r > 0 ? [{ p: kb.p, r: kb.r + 0.03 }] : [])
				: [];
		const moved = (Math.hypot(m.vx, m.vz) + Math.abs(m.omega) * 0.7) * dt + 0.02;
		// It looks at the robot from a head's reach: where the turn of its head would put its nose to the barrel or key
		// (the robot come up beside it, or its own body turning), it turns its head less, before there is anything to
		// push it back. Solved continuously by bisection (zero 0.25 quantization pops).
		let let_ = 1;
		if (robot && Math.abs(pose.headYaw) > 1e-4) {
			const headClear = (k: number): number => {
				const f = foxHead(base.neckBase, base.chestH, base.pitch, { headYaw: pose.headYaw * k, headPitch: pose.headPitch, neck: pose.neck, headRoll: pose.headRoll, bobF: pose.bobF });
				let clr = Math.min(
					Math.hypot(f.nose[0] - rm.x, f.nose[2] - rm.z) - BARREL_R - HEAD_RS[2] - 0.07,
					Math.hypot(f.hp[0] - rm.x, f.hp[2] - rm.z) - BARREL_R - HEAD_RS[0] - 0.05,
				);
				if (kb.r > 0) {
					clr = Math.min(
						clr,
						Math.hypot(f.nose[0] - kb.p[0], f.nose[1] - kb.p[1], f.nose[2] - kb.p[2]) - kb.r - HEAD_RS[2] - 0.05,
						Math.hypot(f.hp[0] - kb.p[0], f.hp[1] - kb.p[1], f.hp[2] - kb.p[2]) - kb.r - HEAD_RS[0] - 0.04,
					);
				}
				return clr;
			};
			if (headClear(1) < 0) {
				if (headClear(0) <= 0) {
					let_ = 0;
				} else {
					let lo = 0;
					let hi = 1;
					for (let it = 0; it < 6; it++) {
						const mid = (lo + hi) * 0.5;
						if (headClear(mid) >= 0) lo = mid;
						else hi = mid;
					}
					let_ = lo;
				}
			}
		}
		this.headIn = ease(this.headIn, let_, dt, let_ < this.headIn ? 0.1 : 0.3);
		pose.headYaw *= this.headIn;
		// The head as drawn (`headMesh`), kept out of the world, ground, and robot (including `robotKey`) through unified
		// `Hull.clearancePush` so planner, solver, and collide check share one world.
		const nb = base.neckBase;
		const hAmong = this.headNear;
		hAmong.length = 0;
		sim.hull.solidsNear([nb[0] - HEAD_REACH, nb[1] - HEAD_REACH, nb[2] - HEAD_REACH], [nb[0] + HEAD_REACH, nb[1] + HEAD_REACH, nb[2] + HEAD_REACH], hAmong);
		const shrink = sim.plant.blind ? 0.6 : 1;
		// (The ground is in no `hAmong`: it is near when the head as posed comes within `HEAD_GROUND_NEAR` of it, lying,
		// curled or nose down; up on a raised place its plate is a solid of `hAmong`. Reject fast by the head's 0.30 m
		// bounding sphere before allocating `headMesh`.)
		const grounded =
			hAmong.length === 0 &&
			!robot &&
			!sim.hull.levelAt(nb[0], nb[1], nb[2]) &&
			(() => {
				const fh = foxHead(nb, base.chestH, base.pitch, pose).head;
				if (fh[13] >= floorUnder(fh[12], fh[14], 0.3 + HEAD_SKIN + HEAD_GROUND_NEAR)) return false;
				return headMesh(fh, pose.jaw, pose.earL, pose.earR, shrink).some((p) => p[1] < floorUnder(p[0], p[2], HEAD_SKIN + HEAD_GROUND_NEAR));
			})();
		const hCtx = resetClearCtx(CLEAR_CTX);
		hCtx.solids = hAmong;
		hCtx.hullSolids = true;
		if (robot) {
			if (useRobotHull) {
				const rc = foxRobotClear(sim.hull, laidHand);
				hCtx.otherWho = WHO_HULL.robot;
				hCtx.otherGrow = rc.grow;
				hCtx.otherOff = rc.off;
				hCtx.otherMost = rc.most;
			} else {
				hCtx.otherBalls = fallbackLimbs;
			}
		}
		const hMask = CLEAR.SOLIDS | CLEAR.GROUND | (robot ? CLEAR.OTHER_ACTOR : 0);
		// (Each bone's places tried in one ball first: those it answers for need no test of their own, `headSure`. A
		// place the fit asks about is one of the last few calls' points: `Give.fit` tests what it just posed.)
		const tried: { pts: V3[]; sure: Uint8Array }[] = [];
		const headCrowd = (hAmong.length > 0 || robot || grounded) && (this.head.ang !== null || !headAllClear(foxHead(nb, base.chestH, base.pitch, pose).head, shrink, sim.hull, hAmong, fallbackLimbs, useRobotHull));
		const hd = this.head.fit(
			[pose.headYaw, pose.headPitch, pose.neck],
			[-1.6, -1, -1],
			[1.6, 1, 1],
			(a) => {
				const pts = headMesh(foxHead(nb, base.chestH, base.pitch, { headYaw: a[0], headPitch: a[1], neck: a[2], headRoll: pose.headRoll, bobF: pose.bobF }).head, pose.jaw, pose.earL, pose.earR, shrink);
				tried.push({ pts, sure: headSure(pts, sim.hull, hAmong, fallbackLimbs, useRobotHull) });
				if (tried.length > 4) tried.shift();
				return pts;
			},
			(p, j, slack) => {
				const R = HEAD_SKIN + slack;
				if (R <= HEAD_SURE)
					for (let q = tried.length - 1; q >= 0; q--)
						if (tried[q].pts[j] === p) {
							if (tried[q].sure[j]) return null;
							break;
						}
				if (!sim.hull.clearancePush(p[0], p[1], p[2], R, hMask, hCtx, FOX_PUSH)) return null;
				FOX_PUSH_V3[0] = FOX_PUSH[0];
				FOX_PUSH_V3[1] = FOX_PUSH[1];
				FOX_PUSH_V3[2] = FOX_PUSH[2];
				return FOX_PUSH_V3;
			},
			headCrowd,
			moved,
		);
		if (hd) {
			[pose.headYaw, pose.headPitch, pose.neck] = hd;
			base = foxBones(pose, this.tailScratch);
		}
		const at = (i: number, l: V3 = [0, 0, 0]): V3 => xform(this.tailScratch[i], l);
		this.balls = [
			{ p: base.head, r: HEAD_RS[0] },
			{ p: [base.head[0] + (base.nose[0] - base.head[0]) * 0.6, base.head[1] + (base.nose[1] - base.head[1]) * 0.6, base.head[2] + (base.nose[2] - base.head[2]) * 0.6], r: HEAD_RS[1] },
			{ p: base.nose, r: HEAD_RS[2] },
			{ p: at(ABONE.foxNeck, [FX.neck / 2, 0, 0]), r: 0.08 },
			{ p: at(ABONE.foxChest), r: 0.105 },
			{ p: at(ABONE.foxBelly), r: 0.1 },
			{ p: at(ABONE.foxHips), r: 0.105 },
		];
		// ---- the tail: a chain of three lengths, solved so that it cannot end inside anything (body.ts `Give`) ----
		// Its six angles are a swing and a lift at the root and at each joint. It starts each step where it was in the
		// world (the body turns under it), and is kept out of the solids, the ground, the robot and its hands, and its
		// own body. It bends as sharply as it must, lies along a face, drapes over a low thing's top, and with no room
		// curls by its body.
		const tail = this.tail;
		const tb = base.tailBase;
		const hH = base.hipsH;
		if (tail.ang) tail.ang[0] -= Math.atan2(Math.sin(hH - this.tHead), Math.cos(hH - this.tHead));
		const ownBalls: Ball[] = [ABONE.foxHips, ABONE.foxBelly, ABONE.foxChest, ABONE.foxHead].map((i) => ({ p: [this.tailScratch[i][12], this.tailScratch[i][13], this.tailScratch[i][14]] as V3, r: 0.07 }));
		// Over the floor as drawn, as the trunk is (`fitBody`): the tail as posed is lifted till the brush as drawn
		// clears it at each ball (`TAIL_LOW_RS`), the bend spread up the chain (`liftTail`), whether it is swept over the
		// grass or lying; and what it gives way to it gives way to over that same floor.
		pose.tailUp = liftTail(tb, hH, pose.tailYaw, pose.tailUp, (q, j) => this.tailFloor(q, TAIL_LOW_RS[j] * pose.fluff + 0.002));
		// What it gives way by is the tail as drawn: the balls that hold each of its bones' mesh (`tailHull`), the very
		// ones the drawn tail is measured by. (Thirteen balls of its own, inside the brush, let a curled tail its
		// solver called clear lie 50 mm into the stack.)
		const fl = pose.fluff;
		const rs = tailHull(tb, hH, pose.tailYaw, pose.tailUp, fl, this.tailBuf).radii;
		if (sim.plant.blind) for (let j = 0; j < rs.length; j++) rs[j] *= 0.6;
		// And out of the world, ground, robot (including `robotKey`), and own body via unified `Hull.clearancePush`.
		const TR = FX.tail[0] + FX.tail[1] + FX.tail[2] + 0.15;
		const among = this.tailNear;
		among.length = 0;
		sim.hull.solidsNear([tb[0] - TR, tb[1] - TR, tb[2] - TR], [tb[0] + TR, tb[1] + TR, tb[2] + TR], among);
		const tCtx = resetClearCtx(CLEAR_CTX);
		tCtx.solids = among;
		tCtx.hullSolids = true;
		tCtx.foxSelf = ownBalls;
		if (robot) {
			if (useRobotHull) {
				const rc = foxRobotClear(sim.hull, laidHand);
				tCtx.otherWho = WHO_HULL.robot;
				tCtx.otherGrow = rc.grow;
				tCtx.otherOff = rc.off;
				tCtx.otherMost = rc.most;
			} else {
				tCtx.otherBalls = fallbackLimbs;
			}
		}
		const tBaseMask = CLEAR.SOLIDS | CLEAR.GROUND | (robot ? CLEAR.OTHER_ACTOR : 0);
		const ownFrom = tailOwnFrom();
		const th = tail.fit(
			[...pose.tailYaw, ...pose.tailUp],
			[-2.6, -2.4, -2.4, -1.3, -1.3, -1.3],
			[2.6, 2.4, 2.4, 1.45, 1.45, 1.45],
			(a) => tailHullAt(tb, hH, [a[0], a[1], a[2]], [a[3], a[4], a[5]], fl, this.tailBuf),
			(p, j, slack) => {
				const R = rs[j] + slack;
				// (Its root's two bones are against its rump: kept out of its own body from the second length on.)
				const mask = j < ownFrom ? tBaseMask : tBaseMask | CLEAR.FOX_SELF;
				if (!sim.hull.clearancePush(p[0], p[1], p[2], R, mask, tCtx, FOX_PUSH)) return null;
				FOX_PUSH_V3[0] = FOX_PUSH[0];
				FOX_PUSH_V3[1] = FOX_PUSH[1];
				FOX_PUSH_V3[2] = FOX_PUSH[2];
				return FOX_PUSH_V3;
			},
			among.length > 0 || robot,
			Math.hypot(tb[0] - this.tBase[0], tb[1] - this.tBase[1], tb[2] - this.tBase[2]),
			// (With truly no room to lie behind it or beside it, it is held up: a brush over its back.)
			[[clamp(pose.tailYaw[0], -0.5, 0.5), ...TAIL_UP.slice(1)]],
		);
		this.tBase = tb;
		this.tHead = hH;
		if (th) {
			pose.tailYaw = [th[0], th[1], th[2]];
			pose.tailUp = [th[3], th[4], th[5]];
		}
		this.tailBalls = (tail.pts ?? []).map((p, j) => ({ p, r: rs[j] }));
	}
	override get tall(): number {
		return 0.6;
	}
	/**
	 * Its blinks: one every three to seven seconds, never on a beat, now and then two together; settled (down and
	 * still, nothing to do) most are slow, the lids taking half a second. (From the second, not its die: a blink
	 * changes nothing it does.)
	 */
	protected override blinkGap(t: number): [number, number] {
		const h = (k: number) => {
			const x = Math.sin(t * 12.9898 + k * 78.233) * 43758.5453;
			return x - Math.floor(x);
		};
		const settled = this.posture !== 'sit' && this.posture !== 'lie' ? false : this.mover.still && !this.act;
		return [t + (h(1) < 0.15 ? 0.14 : 3 + 4 * h(2)), settled && h(3) < 0.6 ? 0.5 : 0.16];
	}
	posture: Posture = 'sit';
	asleep = false;
	pose: FoxPose;
	/** How fast it is going, for the flame: metres a second, eased. */
	pace = 0;
	private rollH = 0;
	/** Which way it curls: 1 the head to its left. */
	side = 1;
	private sp = {
		// (Under-damped a little: it sits and lies down with a small settle.)
		sit: new Spring(1, 2.0, 0.7),
		lie: new Spring(0, 1.45, 0.68),
		curl: new Spring(0, 1.1, 0.9),
		bow: new Spring(0, 2.4, 0.6),
		hunker: new Spring(0, 2.6, 0.65),
		hy: new Spring(0, 2.3, 0.75),
		hp: new Spring(0, 2.6, 0.7),
		hr: new Spring(0, 2.6, 0.55),
		neck: new Spring(0.85, 1.7, 0.8),
		bend: new Spring(0, 1.5, 0.85),
		jaw: new Spring(0, 3, 0.8),
		fluff: new Spring(1, 3, 0.45),
		ty: [new Spring(0, 1.8, 0.55), new Spring(0, 1.5, 0.48), new Spring(0, 1.3, 0.42)],
		tu: [new Spring(0, 2.0, 0.6), new Spring(0, 1.7, 0.5), new Spring(0, 1.5, 0.45)],
		ear: [new Spring(0, 5, 0.6), new Spring(0, 5, 0.6), new Spring(0, 4, 0.7), new Spring(0, 4, 0.7)],
	};
	private gaitBlend = 0;
	private lagH: [number, number, number];
	private bobF = 0;
	private bobH = 0;
	private roll = 0;
	private rise0 = 0;
	/** How far it is reared up on its hind legs (rig.ts `FoxPose.rear`), eased. */
	private rear0 = 0;
	/** When it last went after a bird perched out of reach (`birdPart`), and which bird. */
	birdLast = -1e9;
	birdAt: 0 | 1 = 0;
	/** When it last chased the squirrel (`chasePart`); whether it is at that now (`chasing`), and running after it (`chaseOn`). */
	chaseLast = -1e9;
	chasing = false;
	chaseOn = false;
	/** When it last stalked a bird on the ground (`stalkPart`), and whether it is at it now. */
	stalkLast = -1e9;
	stalkOn = false;
	/** How long its leap in the air lasts (the paws' swing in it): a pounce's, or a dash's bound. */
	airDur: number = POUNCE.air;
	private effort = 0;
	private breathT = 0;
	private flick = 0;
	private glanceAt = 1;
	airborne = false;
	/** Since it last came down from a jump (`jump`): its hind paws, tucked in the air, come down `JUMP.tuck` after the fore. */
	private landT = Infinity;
	private wasDown = [true, true, true, true];
	/** Where the end of its tail has lately been (the newest first): the flame's sparks hang there when it trots. */
	wake: P2[] = [];
	/** Its tail flame's size: 1, smaller in the rain. */
	flame = 1;
	/** Lying close and curled round, as it does to watch the rain. */
	snug = false;

	/** Made at `at`, as `posture` has it (`Sim`'s `Starts`): its first poses made there (`placing`). */
	constructor(sim: Sim, at: Spot, posture: Posture) {
		super(sim, { r: FX.radius, top: 2.2, accel: 3.2, decel: 4.5, omega: 4.6, alpha: 26, burst: STALK.burst }, at, FX.feet, 23);
		this.posture = posture;
		this.lagH = [at.face, at.face, at.face];
		this.pose = this.makePose(DT);
		for (let i = 0; i < 120; i++) this.pose = this.makePose(DT);
		this.placing = false;
	}
	other(): Walker {
		return this.sim.robot;
	}
	get awake() {
		return !this.asleep && this.posture !== 'curl';
	}
	get yields() {
		// (Not up on its hind legs at a bird either: the robot goes round, or waits the few seconds.)
		return !this.ready && !this.inScene && this.sim.story.phase !== 'run' && !this.mover.leaping && this.act !== 'rearUp' && this.mover.level === 0;
	}
	/** A moment with a voice begins now (`FoxAct`): told to the ear, which plays it on the act's clock. */
	voice(act: FoxAct, dur: number, strength = 1, time = this.sim.time) {
		this.sim.emit({ kind: 'fox', act, dur, x: this.mover.x, z: this.mover.z, time, strength });
	}
	override *play(name: string, dur: number): Run {
		if (FOX_ACTS.has(name)) this.voice(name as FoxAct, dur);
		yield* super.play(name, dur);
	}
	override hold(name: string, dur = 1e9) {
		// The fire catching: a start (the pose's first quarter second), ears flat.
		if (name === 'fluff' && this.act !== name) this.voice('flinch', 0.5);
		super.hold(name, dur);
	}
	/** The sky's flash it last answered, and the breath it last told (asleep). */
	private flashSeen = -1e9;
	private breathTold = 0;
	/**
	 * The moments the pose makes by itself: a flinch at the sky's flash (the pose ducks 0.12 s after it, less asleep);
	 * each breath asleep, told as the chest is at its lowest (the pose's `breath` is a sine of `breathT`).
	 */
	private voiceOwn() {
		const sim = this.sim;
		if (sim.flashAt !== this.flashSeen) {
			this.flashSeen = sim.flashAt;
			if (sim.time - sim.flashAt < 0.1) this.voice('flinch', 0.5, this.asleep ? 0.4 : 1, sim.flashAt);
		}
		const n = Math.floor(this.breathT + 0.25);
		if (n !== this.breathTold) {
			this.breathTold = n;
			if (this.asleep) this.voice('breath', 1 / SLEEP_BREATH);
		}
	}

	private aim: V3 = [0, 0, 0];
	private aimW = 0;
	/** In the middle of a leap nothing can call it away: what would have is kept until it lands. */
	waiting: { first?: Run } | null = null;
	interrupt(first?: Run) {
		if (this.airborne) this.waiting = { first };
		else {
			// (Called away from a bird (a press, a poke, the rain): the robot it held still is let go.)
			if (this.sim.birdHold > this.sim.time) this.sim.birdHold = -1;
			this.chaseOn = false;
			this.chasing = false;
			this.stalkOn = false;
			// (Called away with its paw in the robot's hands: it keeps still, the paw held out and its head down out of the
			// way, while the robot lets go and rises (`Robot.interrupt`); only then up.)
			if (this.act === 'pawOut' && this.averted > 0.1) {
				const self = this;
				const sim = this.sim;
				const then = first;
				const [t0, d0] = [this.actT, this.actDur];
				first = (function* (): Run {
					const until = sim.time + ROBOT_ACTS.pawLet.dur;
					self.act = 'pawOut';
					self.actT = t0;
					self.actDur = d0;
					while (sim.time < until) yield;
					self.act = '';
					if (then) yield* then;
				})();
			}
			// (Called away up on the machine: down first, the way it came, from wherever it is up there.)
			super.interrupt(this.mover.level ? this.downFirst(first) : first);
		}
	}
	/**
	 * Which side its tail lies round to when it sits or lies (and which way it curls): the side where the tail,
	 * laid on the ground as it will be, is in nothing; the one it has if both do.
	 */
	private fitSide(): number {
		const sim = this.sim;
		const m = this.mover;
		const rm = this.robotNear;
		const deck = this.deck;
		const low = deck.solids.filter((s) => s.h > (m.level ? topAt(m.level, s.x, s.z) : FLOOR) + 0.02 && solidDist(s, m.x, m.z) < 1.0);
		const near = low.filter(deck.tall);
		const base = foxBones(this.pose, this.tailScratch);
		const into = (side: number) => {
			let sum = 0;
			for (const ty of [[-0.75, -0.85, -0.6], [-1.0, -1.0, -0.85]])
				tailPoints(base.tailBase, base.hipsH, ty.map((a) => side * a), [-0.1, 0, 0]).forEach((p, k) => {
					for (const s of near) sum += Math.max(0, TAIL_RS[k] + 0.03 - solidDist(s, p[0], p[2]));
					sum += Math.max(0, TAIL_RS[k] + BARREL_R + 0.1 - Math.hypot(p[0] - rm.x, p[2] - rm.z));
				});
			// (And its head, which curled up lies round to the other side of it.)
			const hx = m.x + 0.34 * Math.cos(m.h) - side * 0.25 * Math.sin(m.h);
			const hz = m.z - 0.34 * Math.sin(m.h) - side * 0.25 * Math.cos(m.h);
			for (const s of low) sum += Math.max(0, 0.12 - solidDist(s, hx, hz));
			return sum;
		};
		// (A tail that has already been pushed well round to one side stays on it: it does not cross under the body.)
		// (Round to a side by all its joints together: bent sharp at the second with the root straight, backed up to a
		// wall, it lies as far round as one swung from the root. And the further round it lies, the surer it stays.)
		const lat = this.tailLies();
		// (Carried round to one side as it stands, for want of room behind it: that is the side. To lie the other
		// way it would have to cross behind its rump, where the wall is.)
		if (this.tailWay === this.tailWay && this.tailWay !== 0 && Math.sign(lat) === Math.sign(this.tailWay)) return -Math.sign(this.tailWay);
		const lies = Math.abs(lat) > 0.05 ? -Math.sign(lat) : 0;
		const cost = (side: number) => into(side) + (lies === -side ? (Math.abs(lat) > 0.12 ? 0.2 : 0.04) : 0);
		const here = cost(this.side);
		return here > 0 && cost(-this.side) < here - 0.01 ? -this.side : this.side;
	}
	/** Goes from the posture it is in to `to`, by way of the ones between. */
	*settle(to: Posture): Run {
		let i = ORDER.indexOf(this.posture);
		const j = ORDER.indexOf(to);
		while (i !== j) {
			i += j > i ? 1 : -1;
			// (Not down onto a lump: sitting, lying or curled, its paws rest where that posture puts them, and are not
			// stepped off what is under them as a walking paw is. Where one would rest on a lump, it stays as it is.)
			if (ORDER[i] !== 'stand' && i > ORDER.indexOf(this.posture) && !this.pawsRest(ORDER[i])) return;
			const from = this.posture;
			if (from === 'stand' && !this.sim.plant.tail) this.side = this.fitSide();
			this.posture = ORDER[i];
			if (this.posture !== 'curl') this.asleep = false;
			const slow = from === 'curl' || this.posture === 'curl' ? 1.0 : from === 'lie' || this.posture === 'lie' ? 0.75 : 0.5;
			yield* this.wait(slow);
			// Let the paws find their new places before the next change.
			let guard = 0;
			while (!this.stepper.settled && guard++ < 90) yield;
		}
	}
	/** Whether each paw, where `to` rests it from where it is now, is off every lump and root (a paw's breadth clear). */
	private pawsRest(to: Posture): boolean {
		const m = this.mover;
		return HOMES[to].every(([fwd, side]) => {
			const [x, z] = placeOf({ x: m.x, z: m.z, h: m.h, vx: 0, vz: 0, omega: 0 }, fwd, side);
			return this.deck.lows.at(x, z) > 0.04;
		});
	}
	*rise(): Run {
		this.snug = false;
		if (this.posture !== 'stand') yield* this.settle('stand');
	}
	/**
	 * Full puddles, and what the robot has laid out or stood in the open grass (projects.ts `worksSoft(sim, true)`: the
	 * spinner's mast once planted and parts laid out, without disturbing the fox's ways round the stone's starting parts;
	 * the feeder post is already in `SOLIDS`): it goes round them when it can.
	 */
	soft(): Disc[] {
		const out: Disc[] = worksSoft(this.sim, true);
		if (this.sim.wx.pool < 0.3) return out;
		for (const h of POOLS) {
			const f = Math.sqrt(fillOf(h, this.sim.wx.pool));
			if (f < 0.3) continue;
			const n = Math.max(1, Math.round((h.rx - h.rz) / h.rz));
			for (let k = -n; k <= n; k++) out.push({ x: h.x + (k / n) * (h.rx - h.rz) * f * Math.cos(h.yaw), z: h.z - (k / n) * (h.rx - h.rz) * f * Math.sin(h.yaw), r: h.rz * f + 0.1 });
		}
		return out;
	}

	*life(): Run {
		const sim = this.sim;
		for (;;) {
			// (Up on the machine with nothing to do there: down, before anything else.)
			if (this.mover.level) {
				yield* this.climb(0);
				yield;
				continue;
			}
			if (sim.story.phase !== 'none' && !sim.story.foxDone) {
				yield* this.storyPart();
				yield;
				continue;
			}
			if (sim.storm && sim.fireLit) {
				yield* this.stormPart();
				yield;
				continue;
			}
			if (sim.isNight) {
				yield* this.nightPart();
				yield;
				continue;
			}
			if (sim.raining) {
				yield* this.shelterPart();
				yield;
				continue;
			}
			const left = sim.untilGather;
			const k = this.r();
			const robotOut = !sim.robot.mover.still || Math.hypot(sim.robot.mover.x - SPOTS.terminal.x, sim.robot.mover.z - SPOTS.terminal.z) > 0.8;
			// (The thorn's bandage worn its while: off with it, between one thing and the next, never cutting one short.)
			if (sim.thorn.worn && sim.time > sim.thorn.offAt) yield* this.bandageOff();
			// (Up the machine now and then, days apart; off exploring up the meadow on about half the mornings it is free to.)
			else if (!this.findsAhead && this.climbMay(false) && this.r() < ROOF.odds) yield* this.roofOuting();
			else if (this.mayRoam && (this.findsAhead || this.r() < 0.55)) yield* this.explore();
			// (The robot about to feed the tit: it sits back and watches, `Sim.palmKeep` off.)
			else if (sim.palmKeep()) yield* this.sitBy(3 + 3 * this.r());
			else if (robotOut && k < 0.6) yield* this.follow(5 + 4 * this.r());
			else if (k < 0.2 && left > 20) yield* this.nap(8 + 6 * this.r());
			else if (k < 0.48 && left > 13 && sim.night < 0.3) yield* this.watchFly();
			else if (k < 0.72 && left > 9) yield* this.sniffAbout(1 + Math.floor(this.r() * 2.2));
			else yield* this.sitBy(3.5 + 5 * this.r());
			yield;
		}
	}
	/** No part in a fire story is waiting for it. */
	get calm() {
		return this.sim.story.phase === 'none' || this.sim.story.foxDone;
	}
	/** After a bird (`birdPart`): the robot's quiet spells keep off while it is. */
	get stalking(): boolean {
		return this.sim.birdHold > this.sim.time || this.stalkOn;
	}

	/** Sits and looks about for `sec` seconds: at the robot, at what flies, at the pointer; a yawn, an ear turned. */
	*idleSit(sec: number, posture: Posture = 'sit'): Run {
		yield* this.settle(posture);
		const until = this.sim.time + sec;
		while (this.sim.time < until) {
			if (!this.calm && !this.ready) return;
			// (Too near the robot as it comes to feed the tit: up, to sit back (`sitBy`, `follow`). A step first, so a
			// caller that sits again at once does not go round without one.)
			const rm = this.sim.robot.mover;
			if (Math.hypot(rm.x - this.mover.x, rm.z - this.mover.z) < this.sim.palmKeep()) {
				yield;
				return;
			}
			const bird = this.sim.birdSight();
			if (bird) this.look(bird, 0.4);
			const k = this.r();
			if (k < 0.006) yield* this.play('yawn', 1.9);
			else if (k < 0.01) yield* this.play('scratchEar', 1.4);
			else yield;
		}
	}
	*sitBy(sec: number): Run {
		const s = this.sim.besideRobot(this);
		if (s && !(Math.hypot(s.x - this.mover.x, s.z - this.mover.z) < 0.25)) {
			const far = Math.hypot(s.x - this.mover.x, s.z - this.mover.z);
			if (!(yield* this.goTo(s.x, s.z, s.face, far > 2.2 ? 1.5 : 0.6))) {
				yield* this.idleSit(1.5);
				return;
			}
		}
		this.count('sitBy');
		yield* this.idleSit(sec);
	}
	/** Trots after the robot while it is out, and sits to watch when it stops. */
	*follow(sec: number): Run {
		const sim = this.sim;
		const until = sim.time + sec;
		this.count('follow');
		while (sim.time < until && this.calm) {
			const s = sim.besideRobot(this);
			if (!s) {
				yield* this.idleSit(1);
				continue;
			}
			const far = Math.hypot(s.x - this.mover.x, s.z - this.mover.z);
			if (far < 0.45) {
				// Near enough: sit and watch what it does.
				const rm = sim.robot.mover;
				if (this.posture !== 'sit') {
					yield* this.turnTo(headingOf(rm.x - this.mover.x, rm.z - this.mover.z));
					yield* this.settle('sit');
				}
				this.look([rm.x, 0.9, rm.z], 0.6);
				yield;
				continue;
			}
			yield* this.rise();
			const p = this.plan(s.x, s.z, sim.robot.mover.still);
			if (!p) {
				yield* this.idleSit(1.2);
				continue;
			}
			this.mover.go(p, s.face, far > 1.8 ? 1.45 : 0.62);
			// Walk a while on this plan, then look again where the robot has got to.
			const again = sim.time + 0.7;
			while (!this.mover.arrived && sim.time < again && this.mover.blocked < 0.5) yield;
			if (this.mover.blocked >= 0.5) {
				this.mover.halt();
				yield* this.wait(0.4);
			}
		}
		this.mover.halt();
	}
	/** To the warm slab: down, curled, asleep; then up with a stretch, a yawn and a shake. */
	*nap(sec: number, at: Spot = SPOTS.warm): Run {
		if (!this.open(at) || !(yield* this.goTo(at.x, at.z, at.face, 0.6))) {
			yield* this.idleSit(2);
			return;
		}
		this.count('nap');
		// Round once, the way they do, before lying down.
		yield* this.turnTo(at.face + 2.1);
		yield* this.turnTo(at.face + 4.2);
		yield* this.turnTo(at.face);
		yield* this.settle('lie');
		yield* this.play('yawn', 1.9);
		yield* this.settle('curl');
		this.asleep = true;
		const until = this.sim.time + sec;
		while (this.sim.time < until && !this.sim.isNight) yield;
		yield* this.wakeUp();
	}
	*wakeUp(): Run {
		this.asleep = false;
		yield* this.settle('lie');
		yield* this.wait(0.5);
		yield* this.settle('stand');
		yield* this.play('stretch', 2.3);
		if (this.r() < 0.7) yield* this.play('yawn', 1.8);
		yield* this.play('shake', 1.0);
	}
	/** Goes to where the butterfly plays, watches it, and now and then pounces. */
	*watchFly(): Run { return yield* foxWatchFly(this); }
	birdWanted(): { i: 0 | 1; spot: Spot; seconds: number } | null {
		const sim = this.sim;
		// (Asked for, `--scene bird@second`: at the first bird at home that fits, wherever it is.)
		const asked = sim.birdAsked <= sim.time;
		const rb = sim.robot;
		const left = sim.untilGather;
		// (The robot need not be standing: it stops where it is to watch, `Robot.watchBird`. The fox is out and about,
		// not asleep, not out exploring, not in the air, not at its own story or a scene.)
		if (left < 12 || !rb.calm || rb.inScene || rb.holding || sim.scene.name || !this.calm || this.inScene || !this.awake || this.asleep || this.roaming || this.airborne || sim.raining || sim.storm) return null;
		if (!asked && (sim.time - this.birdLast < 600 || sim.night > 0.3 || this.r() > 0.15)) return null;
		const m = this.mover;
		const home = ([0, 1] as const).filter((i) => asked || Math.hypot(PLACES.perches[i].at[0] - m.x, PLACES.perches[i].at[2] - m.z) < 4.2);
		if (!home.length) return null;
		const i = home[Math.floor(this.r() * home.length)];
		const spot = sim.birdSpot(i, this);
		if (!spot) return null;
		// (The walk there at its own pace, the creep the last metre, a second or two of settling and turning.)
		const far = Math.hypot(spot.x - m.x, spot.z - m.z);
		const walk = far > 1.4 ? (1.4 * (far - 1)) / (far > 2.5 ? 1.3 : 0.62) : 0;
		const seconds = walk + (1.2 * Math.min(far, 1)) / BIRD_CREEP.speed + 2 + EXCITED.dur + REAR.dur + HOPEFUL.dur;
		// (The bird sits till the second spring has stirred it: it does not fly off from under the fox's nose by itself.)
		if (left < seconds + 1.5 || sim.birdSitsFor(i) < seconds - HOPEFUL.dur - (REAR.dur - REAR.stir) + 1) return null;
		return { i, spot, seconds };
	}
	/**
	 * A bird up on its perch (the wire's, the rail's), out of reach: it freezes at the sight of it, ears up, the tail
	 * high and going; creeps under it, low; springs up at it twice on its hind legs, the fore legs reaching up and out,
	 * and drops back; at the second the bird, unbothered, hops along its perch or flutters up higher and settles (`Sim.stirBird`); down again, one more
	 * hopeful look up; then sits staring up at it, the tail swishing, or trots off about its business.
	 */
	*birdPart(arg: { i: 0 | 1; spot: Spot; seconds: number }): Run { return yield* foxBirdPart(this, arg); }
	chaseWanted(): boolean {
		const sim = this.sim;
		if (!this.huntMay(12) || this.mover.level !== 0 || sim.raining) return false;
		const sq = sim.squirrel;
		const now = sq.at(sim.time);
		if (now.where !== 'ground' || sq.fled) return false;
		const d = Math.hypot(now.p[0] - this.mover.x, now.p[2] - this.mover.z);
		// (One asked for: from wherever it is, the first chance it has a way at it.)
		if (sim.chaseAsked <= sim.time) return d >= CHASE.near && !!this.chaseWay([now.p[0], now.p[2]]);
		if (d > CHASE.far || d < CHASE.near) return false;
		// (Its own draws, `Sim.chaseR`: asking twice a second leaves the fox's other chances as they were.)
		return sim.time - this.chaseLast >= CHASE.gap && sim.chaseR() < CHASE.odds && !!this.chaseWay([now.p[0], now.p[2]]);
	}
	/** Its way at a run toward `at`, to `CHASE.under` short of it, round the robot (`wayNear`); null if there is none. */
	chaseWay(at: P2): P2[] | null {
		const m = this.mover;
		const d = Math.hypot(at[0] - m.x, at[1] - m.z);
		const k = Math.max(0, d - CHASE.under) / Math.max(d, 1e-6);
		return this.wayNear(m.x + (at[0] - m.x) * k, m.z + (at[1] - m.z) * k);
	}
	/**
	 * A way round the robot to the open ground nearest (x, z), or else to (x, z) itself (the nearest open ground may be
	 * tucked between the crates and a post, with no way in). Open ground first: stopped where it may not stand, it would
	 * find no way on from there.
	 */
	wayNear(x: number, z: number): P2[] | null {
		const to = this.grid.snap(x, z, this.planDiscs(), 1.2);
		return (to && this.plan(to[0], to[1], true)) || this.plan(x, z, true);
	}
	/**
	 * After the squirrel (`CHASE`): it freezes at the sight (`spot`), ears up, then goes for it flat out. The
	 * squirrel is away at once (squirrel.ts `Squirrel.threats`, `bolt`), up the ladder to the rail or onto the crates,
	 * or off into the wood, and scolds from up there, each burst with a flick of its tail. The fox pulls up under it,
	 * looks up hopeful, and sits watching it a while, or gives it up.
	 */
	*chasePart(): Run { return yield* foxChasePart(this); }
	huntMay(room: number): boolean {
		const sim = this.sim;
		return sim.untilGather >= room && !sim.scene.name && !sim.storm && this.calm && !this.inScene && this.awake && !this.asleep && !this.roaming && !this.airborne;
	}
	/**
	 * A bird on the ground to stalk now (birds.ts `groundBirds`)? (`Sim.direct` asks twice a second, as for a scene.)
	 * By day, the fox free and awake, no scene, the robot in no quiet spell, `STALK.room` seconds before the story at least; the
	 * nearest bird `STALK.far` metres off at most and outside the distance it would go at with its head up. Now and then
	 * (`STALK.gap`, `STALK.odds`); one asked for (`stalk@second`) at the first bird on the ground. Which, or null.
	 */
	stalkWanted(): { i: 0 | 1 } | null {
		const sim = this.sim;
		const asked = sim.stalkAsked <= sim.time;
		if (!this.huntMay(STALK.room) || sim.isNight || sim.robotSpell) return null;
		// (Its own draws, `Sim.stalkR`: asking twice a second leaves the fox's other chances as they were.)
		if (!asked && (sim.time - this.stalkLast < STALK.gap || sim.stalkR() > STALK.odds)) return null;
		const m = this.mover;
		const near = groundBirds(sim.time, sim.wx.wetAt, sim.birdMoves)
			.map((g) => ({ i: g.i, d: Math.hypot(g.x - m.x, g.z - m.z) }))
			.filter(({ i, d }) => d > birdFid(i, 1) + 0.1 && (asked || d < STALK.far))
			.sort((a, b) => a.d - b.d)[0];
		return near ? { i: near.i ? 1 : 0 } : null;
	}
	/**
	 * The stalk of a bird on the ground (`STALK`): round to it and down low; creeping while its head is down, frozen
	 * mid-step while it is up; at the edge of where it would go, the haunches wiggling, then the dash, bounds straight at
	 * where it was. The bird goes (the Sim flushes it, `Sim.stepBirds`); still near, it snaps and swipes up after it;
	 * then a skid, a look up after it, and a huff, or it sits staring up while the bird scolds. A bird that looks up
	 * while it is too near goes early (sometimes the fox dashes after it all the same, too late); one that goes about
	 * its own business leaves it stood looking.
	 */
	*stalkPart(arg: { i: 0 | 1 }): Run { return yield* foxStalkPart(this, arg); }
	get seen(): number {
		return this.stalkOn && this.low ? STALK.low : 1;
	}
	/** Low and stalking (`seen`): from the stalk's start to its dash's first bound. */
	low = false;
	/** The heading of the first `len` metres of its way to `to` (round what is between; straight, if there is none). */
	freezePaw = 0;
	/** How far up that paw is (0..1): it comes up as it freezes and goes down again as it goes on, not dropped in a step. */
	freezeUp = 0;
	/** When it went down low for a stalk: the crouch is held from then on, through each freeze and creep, not begun again. */
	lowFrom = 0;
	*sniffAbout(n: number): Run { return yield* foxSniffAbout(this, n); }
	/**
	 * When it last set out exploring (`explore`) and when it last turned for home from an outing; the finds still ahead
	 * on this one (`going`); the finds it has been to, the latest last.
	 */
	outAt = -1e9;
	backAt = -1e9;
	/**
	 * When it last set out for the machine's top (`roofOuting`) and when it was last back down from there. (As if just
	 * before it is first seen: its first is `ROOF.every` on, the opening minutes as they always were.)
	 */
	upAt = 0;
	downAt = 0;
	going: FindName[] = [];
	found: FindName[] = [];
	/**
	 * Out exploring with a find still ahead (`Sim.direct` starts no scene of the day then: the outing is the fox's own
	 * scene). Called away on the way (out of the robot's way, say), it takes it up again at its next idle moment
	 * (`life`); an outing is over a minute after it set out, whatever cut it short.
	 */
	get roaming(): boolean {
		return this.findsAhead || this.mover.level !== 0 || (this.upAt > this.downAt && this.sim.time - this.upAt < 60 && !this.inScene);
	}
	/** Out on the machine (`roofOuting`), from setting out till down again (90 s at most, whatever cut it short): projects.ts starts nothing meanwhile. */
	get outing(): boolean {
		return this.upAt > this.downAt && this.sim.time - this.upAt < 90;
	}
	/** Out exploring the meadow with a find still ahead (`roaming` counts the machine's top too). */
	get findsAhead(): boolean {
		return this.going.length > 0 && this.outAt > this.backAt && this.sim.time - this.outAt < 60 && !this.inScene;
	}
	/**
	 * Whether it may set out exploring now, or take up an outing again: by day, in the dry, in no scene with the robot,
	 * not lately out (unless still out), and time in the day to get to a find before they set out for the fire story
	 * (which calls it home from wherever it is: it trots to its mark in the ten seconds the story gives them).
	 */
	get mayRoam(): boolean {
		const sim = this.sim;
		return !this.inScene && !sim.raining && !sim.storm && sim.night < 0.2 && (this.findsAhead || sim.time - this.outAt > 60) && sim.untilGather > this.roamTime(0) + 11;
	}
	/**
	 * About how long `n` finds take from where it is: there at a trot, then a trail and a find each. (The way home is not
	 * counted: see `mayRoam`.)
	 */
	roamTime(n: number): number {
		const m = this.mover;
		const way = Math.hypot(m.x - FINDS.log.x, m.z - FINDS.log.z) < 2.5 ? null : this.grid.path([m.x, m.z], [SPOTS.log.x, SPOTS.log.z]);
		return (way ? pathLength(way) : 2) / 1.6 + n * 12 + 4;
	}
	/**
	 * Off up the meadow to explore (world.ts `FINDS`, the places worth finding): to one, or two when the day leaves
	 * room, never the one it saw last first. A trot to where the scent starts, then nose down along it in a zigzag,
	 * stopping with a paw lifted and its ears forward, looking back at the robot now and then; at the find, what that
	 * one asks for (a dig and a sneeze at the burrow, a pounce into the clover after the moth); then home to sit by
	 * the robot. It gives it up for the fire story, the rain or the dark, as for anything else. `to`: those finds, in that
	 * order, instead (hero-nav-check sends it to each). Still out (`roaming`), it goes on to the finds it had ahead.
	 */
	*explore(to?: readonly FindName[]): Run { return yield* foxExplore(this, to); }
	/**
	 * Whether it may set out up the machine now (`roofOuting`): as `mayRoam`, by day, in the dry, in no scene, with time
	 * before the gathering to go up and look round; and of itself (not `asked`, `--scene roof@second`) rarely and from
	 * near its first jump (`ROOF`).
	 */
	climbMay(asked: boolean): boolean {
		const sim = this.sim;
		const m = this.mover;
		const first = hopsFrom(0)[0].a;
		const now = !this.inScene && !sim.raining && !sim.storm && sim.night < 0.2 && sim.wx.rain < 0.05 && sim.untilGather > ROOF.need;
		return now && (asked || (sim.time - this.upAt > ROOF.every && Math.hypot(first[0] - m.x, first[1] - m.z) < ROOF.near));
	}
	/**
	 * Up onto the machine's overgrown top (world.ts `SURFACES`) by its jumps (`climb`: the drum, the catwalk, the
	 * firebox's roof), where it noses the moss, lies at the front edge peering down at the robot (on a clear morning
	 * curling up there in the sun a while), and sniffs at the stack's warm side and the steam chest; then down the same
	 * way. Each while there is time for it before the gathering, which calls it down from anywhere up there
	 * (`interrupt`: it comes down first).
	 */
	*roofOuting(): Run { return yield* foxRoofOuting(this); }
	private *downFirst(then?: Run): Run {
		yield* this.climb(0);
		if (then) yield* then;
	}
	/**
	 * Up or down the machine to level `to` (world.ts `SURFACES`), a jump at a time (`hopRoute`, `jump`), walking across
	 * each level between. False if a walk to a jump failed or something called it away: it has gone to that instead.
	 */
	*climb(to: Level): Run<boolean> {
		for (const l of hopRoute(this.mover.level, to)) if (!(yield* this.jump(l))) return false;
		return true;
	}
	/**
	 * One jump to another level (`Leap`): to where it goes from, round to where it lands, down in a crouch, the spring
	 * (`jump`, told as it leaves) up its arc (`Mover.hop`: up first onto a ledge, out first off one), down on its fore
	 * paws with the hind tucked under it (`landT`), and up. Nothing calls it away in the air (`airborne`): what would
	 * have waits till it lands; then it goes to that, and this is false.
	 */
	private *jump(l: Leap): Run<boolean> {
		const m = this.mover;
		// (A trot over the ground to the first; a walk along a ledge.)
		if (Math.hypot(l.a[0] - m.x, l.a[1] - m.z) > 0.05 && !(yield* this.goTo(l.a[0], l.a[1], headingOf(l.b[0] - l.a[0], l.b[1] - l.a[1]), m.level ? 1.1 : 1.5))) return false;
		yield* this.settle('stand');
		yield* this.turnTo(headingOf(l.b[0] - m.x, l.b[1] - m.z));
		// (Not come round to it, its tail or the place in the way: back to the mark and round again, once.)
		if (Math.abs(turnTo(m.h, headingOf(l.b[0] - m.x, l.b[1] - m.z))) > JUMP.twist && (yield* this.goTo(l.a[0], l.a[1], headingOf(l.b[0] - l.a[0], l.b[1] - l.a[1]), 0.6))) yield* this.turnTo(headingOf(l.b[0] - m.x, l.b[1] - m.z));
		// (Its eyes on where it will land: `gather`.)
		this.look([l.b[0], groundAt(l.b[0], l.b[1], l.to) + 0.1, l.b[1]], JUMP.crouch + 0.1);
		yield* this.play('gather', JUMP.crouch);
		const air = m.hop(l.to, l.b[0], l.b[1], l.clear);
		this.voice('jump', air);
		this.hold('jump', air + 0.02);
		this.airborne = true;
		while (m.hopping) yield;
		this.airborne = false;
		this.count('jump');
		yield* this.play('land', JUMP.land);
		if (this.waiting) {
			const w = this.waiting;
			this.waiting = null;
			this.interrupt(w.first);
			return false;
		}
		return true;
	}
	/**
	 * A pounce `jump` metres along heading `h` (`roomToPounce` has said it may): up, round to it, down in a crouch, the leap (`pounce`, told
	 * as it springs; `scare` the quarry then), down on its fore paws. False if something called it away in the air: it
	 * has gone to that instead, and the caller stops.
	 */
	*stormPart(): Run { return yield* foxStormPart(this); }
	*investigate(x: number, z: number): Run { return yield* foxInvestigate(this, x, z); }
	*makeWay(to: P2): Run { return yield* foxMakeWay(this, to); }
	*shelterPart(): Run { return yield* foxShelterPart(this); }
	*reflect(): Run { return yield* foxReflect(this); }
	*nightPart(): Run { return yield* foxNightPart(this); }
	*storyPart(): Run { return yield* foxStoryPart(this); }
	walkerInterrupt(first?: Run) { super.interrupt(first); }
	*poked(): Run {
		this.count('poked');
		if (this.asleep) {
			// Half awake: the head comes up, an ear turns, a yawn, and back to sleep.
			yield* this.settle('lie');
			yield* this.play('sleepyLook', 1.6);
			yield* this.play('yawn', 1.8);
			yield* this.settle('curl');
			this.asleep = true;
			return;
		}
		// Awake: a curious chirp as it notices, up, and the bow and bounce.
		this.voice('chirp', 0.4);
		this.mover.halt();
		yield* this.rise();
		yield* this.play('happy', 1.7);
	}

	update(dt: number) {
		this.upkeep(dt);
		this.voiceOwn();
		const sim = this.sim;
		const rm = sim.robot.mover;
		const m = this.mover;
		// Out of the robot's way: if it is coming and this fox sits on its line, it gets up and moves over.
		if (rm.path && m.still && this.yields && sim.time - this.movedOver > 2.5) {
			const need = this.cfg.r + RB.radius + 0.06;
			// (Asleep, it is not woken by a robot that is only passing near: only by one that cannot get by.)
			for (let q = this.awake ? 0.2 : 1e9; q <= 1.5; q += 0.15) {
				const p = rm.pointAhead(q);
				if (Math.hypot(p[0] - m.x, p[1] - m.z) < need || (this.balls.length > 0 && Math.hypot(p[0] - this.balls[1].p[0], p[1] - this.balls[1].p[2]) < RB.radius + 0.2)) {
					const side = sim.aside(this, rm);
					if (side) {
						this.movedOver = sim.time;
						this.interrupt(this.makeWay(side));
					}
					break;
				}
			}
		}
		if (rm.path && (m.still ? rm.blocked > 0.25 : m.blocked > 0.3) && this.yields && sim.time - this.movedOver > 1.5 && (Math.hypot(rm.x - m.x, rm.z - m.z) < this.cfg.r + RB.radius + 0.3 || (this.balls.length > 0 && Math.hypot(rm.x - this.balls[1].p[0], rm.z - this.balls[1].p[2]) < RB.radius + 0.45))) {
			// The robot has walked up against it and stopped (or each has stopped the other): it gets up, asleep or
			// not, and lets the robot by.
			const side = sim.aside(this, rm);
			if (side) {
				this.movedOver = sim.time;
				this.interrupt(this.makeWay(side));
			}
		}
		this.advance();
		// Walking toward the robot's back, it holds off rather than crowd it.
		let slow = 1;
		if (!m.still) {
			const d = Math.hypot(rm.x - m.x, rm.z - m.z);
			const facing = Math.abs(turnTo(m.h, headingOf(rm.x - m.x, rm.z - m.z)));
			// (Not on the last steps to its own place, which may be beside the robot. And a robot that is going
			// somewhere: one stood at its desk is a thing to walk round, as the route does, not to wait behind.)
			if (facing < 0.9 && m.left > 0.35 && !rm.still) slow = clamp((d - (this.cfg.r + RB.radius + 0.12)) / 0.5);
			// Held up behind it for long is as good as stopped by it: the walk is thought over again.
			if (slow < 0.05 && m.path) m.blocked += dt;
		}
		// (With things in reach of its tail it turns at half its speed: the tail can then keep out of them.)
		m.turnCap = this.crowded && !sim.plant.tail ? 2.6 : Infinity;
		// (Held up by its own tail, squeezed behind it: the tail goes up over its back, and it goes on.)
		if (m.blocked > 0.15 && this.tail.deep > 0.002 && !sim.plant.narrow) this.tail.take(TAIL_UP, 100);
		const deck = this.deck;
		this.walls = deck.solids.filter((s) => deck.tall(s) && solidDist(s, m.x, m.z) < 1.15);
		this.lows = deck.solids.filter((s) => !deck.tall(s) && solidDist(s, m.x, m.z) < 1.15);
		const flying = m.flight;
		m.step(dt, (x, z, h) => this.free(x, z, h), slow);
		if (flying && !m.flight) this.landT = 0;
		else this.landT += dt;
		// Walk to trot as it speeds up; back again as it slows.
		this.gaitBlend = ease(this.gaitBlend, m.v > 0.95 ? 1 : 0, dt, 0.25);
		this.pace = ease(this.pace, m.v, dt, 0.2);
		this.flame = ease(this.flame, (1 - 0.4 * clamp(sim.wx.rain * 1.6)) * (this.act === 'sheepish' || this.act === 'fret' ? 0.5 : 1), dt, 0.8);
		const at = { x: m.x, z: m.z, h: m.h, vx: m.vx, vz: m.vz, omega: m.omega };
		const fl = m.flight;
		if (fl || this.landT < JUMP.tuck) {
			// A jump: the paws go with the body, tucked under it; the fore reach down for the landing, the hind stay tucked
			// and come down after.
			const u = fl ? fl.t / fl.dur : 1;
			const c = Math.cos(m.h);
			const s = Math.sin(m.h);
			this.stepper.feet.forEach((f, i) => {
				const hm = FX.feet[i];
				if (!fl && i < 2) {
					f.planted = true;
					f.y = 0;
					f.swing = 0;
					return;
				}
				const fwd = hm[0] + (i < 2 ? 0.05 * Math.sin(Math.PI * u) : -0.04 * Math.sin(Math.PI * u));
				f.x = f.tx = m.x + c * fwd + s * hm[1];
				f.z = f.tz = m.z - s * fwd + c * hm[1];
				f.y = i < 2 ? JUMP.foreTuck * Math.sin(Math.PI * clamp(u / 0.85)) : JUMP.hindTuck * smooth(0, 0.25, u) * (fl ? 1 : (1 - this.landT / JUMP.tuck) ** 2);
				f.yaw = m.h;
				f.planted = !fl && f.y < 1e-3;
				f.swing = fl ? u : 0.9;
			});
			if (!fl && this.landT + dt >= JUMP.tuck)
				for (const f of this.stepper.feet) {
					f.planted = true;
					f.y = 0;
					f.swing = 0;
				}
		} else if (this.airborne) {
			// In the air: the paws go with the body, fore reaching, hind trailing.
			const u = clamp(this.actT / this.airDur);
			const reach = Math.sin(Math.PI * u);
			this.stepper.feet.forEach((f, i) => {
				const hm = FX.feet[i];
				const fwd = hm[0] + (i < 2 ? 0.1 * reach + 0.06 * u : -0.12 * reach + 0.04 * u);
				const c = Math.cos(m.h);
				const s = Math.sin(m.h);
				f.x = m.x + c * fwd + s * hm[1];
				f.z = m.z - s * fwd + c * hm[1];
				f.y = (i < 2 ? 0.2 : 0.24) * Math.pow(Math.sin(Math.PI * clamp(i < 2 ? u * 1.08 : u * 0.96 + 0.04)), 0.9);
				f.yaw = m.h;
				f.planted = false;
				f.swing = u;
			});
		} else this.stepper.update(dt, at, this.stalkOn && this.low ? { ...foxGait(0, m.v), duty: STALK.duty } : foxGait(this.gaitBlend, m.v), HOMES[this.posture], 0.24, this.posture === 'stand' ? 2.4 : 1.7, this.posture === 'stand' ? 0.035 : 0.05, this.posture === 'stand' ? this.land : undefined, this.posture === 'stand' ? 0.15 : undefined);
		if (sim.tick % 5 === 0) {
			this.wake.unshift([m.x - Math.cos(m.h) * 0.62, m.z + Math.sin(m.h) * 0.62]);
			if (this.wake.length > 5) this.wake.pop();
		}
		this.stepper.feet.forEach((f, i) => {
			if (f.planted && !this.wasDown[i] && this.sore === 1 - i) this.soundDown = sim.time;
			if (f.planted && !this.wasDown[i] && (m.v > 0.05 || this.airborne) && !(this.sore === i && this.limpK > 0.5)) {
				sim.emit({ kind: 'paw', x: f.x, z: f.z, time: sim.time, strength: clamp(0.3 + 0.4 * m.v) });
				// (A print from the fore paws only: a fox's hind paw comes down in the fore paw's print. And a fox walks a
				// line, each paw set under its middle, so the print goes on the walk line: the trail is single file.)
				if (i < 2 && m.level === 0 && !inWater(f.x, f.z, sim.wx.pool)) {
					const lat = Math.sin(m.h) * (f.x - m.x) + Math.cos(m.h) * (f.z - m.z);
					sim.print(1, f.x - Math.sin(m.h) * lat, f.z - Math.cos(m.h) * lat, f.yaw, this.stepper.defs[i].side > 0);
				}
			}
			this.wasDown[i] = f.planted;
		});
		this.pose = this.makePose(dt);
		// A planted paw its leg does not reach (the sole lifted off where it was put down: sat up from lying with that
		// paw down off a slab's edge, or the body moved off it) is picked up and put down again under the body as it is,
		// whether the body moves or stands still. A place is not trusted to have its ground level.
		if (!fl && !this.airborne) {
			const soles = foxBones(this.pose, this.tailScratch).soles;
			this.stepper.feet.forEach((f, i) => {
				if (f.planted && soles[i][1] - (this.pose.ground[i] + f.y) > PAW_SHORT) this.stepper.replant(i, 0.02);
			});
		}
	}
	private movedOver = -1e9;

	// ---- the scenes (`SceneName`, `Sim.direct`): its part in each ----
	/**
	 * The thorn. Off at a trot into the long grass, it steps on one: a yelp, a start, the paw held up and shaken. It
	 * limps a few steps on three legs, sits and licks at the pad; then limps over to the robot and sits before it,
	 * holding the paw out, ears back, looking up at it with a whimper, and waits. It flinches at the tug and settles.
	 * Let go, wrapped, it stands, sets the paw down by itself, takes a careful step on it and then goes off on it
	 * sound; it comes back round to the robot and licks its hand.
	 */
	*bandageOff(): Run { return yield* foxBandageOff(this); }
	soothed = 0;
	/**
	 * The thorn: the fore paw it is sore in (0 left, 1 right), held up as it goes on three legs; how far it holds it up
	 * (`limpK`, eased to `limpTo`; a careful step is a little); the last sore paw, for the easing out; when the sound
	 * fore paw last took its weight (the head's nod).
	 */
	sore: 0 | 1 | null = null;
	limpTo = 1;
	private limpK = 0;
	private soreWas: 0 | 1 = 0;
	private soundDown = -1e9;
	/** Where its tail is swept to, along the dry grass behind it (the tail fire). */
	fireAt: V3 = [0, 0, 0];
	*scenePart(name: SceneName): Run { return yield* foxScenePart(this, name); }
	hackled = false;
	/** How far they are up, eased (rig.ts `FoxPose.hackles`): up fast, down slowly (`HACKLES`). */
	private hackles0 = 0;
	/**
	 * The feet with fore paw `i` held up off the ground: `fwd` forward of its home (rig.ts `FX.feet`, drawn in toward
	 * the middle by `inward`), its ankle's base `up` over the ground; `k` of the way from where the stepper has it.
	 */
	private heldPaw(feet: readonly Foot[], i: number, fwd: number, up: number, k: number, inward = 0.2): Foot[] {
		const m = this.mover;
		const c = Math.cos(m.h);
		const sn = Math.sin(m.h);
		const f0 = FX.feet[i][0] + fwd;
		const sd = FX.feet[i][1] * (1 - inward);
		return feet.map((f, j) => (j === i ? { ...f, x: lerp(f.x, m.x + c * f0 + sn * sd, k), z: lerp(f.z, m.z - sn * f0 + c * sd, k), y: lerp(f.y, up, k), planted: k < 0.01 && f.planted } : f));
	}
	private readonly thornBuf: M4[] = [];
	/** How far its head is turned away from its paw in the robot's hands (scene `thorn`), eased. */
	private averted = 0;
	/**
	 * In a jump, the ground under each paw: the arc (`arcY`) where the body's middle is, the fore paws higher and the
	 * hind lower by its slope over a tenth of the jump (no more than `JUMP.pitch`), so the body leaves nose up and
	 * lands nose down; tipped up over the first third, level again by the landing.
	 */
	private flightGround(f: Flight): number[] {
		const u = f.t / f.dur;
		const mid = arcY(f, u);
		const tip = smooth(0, 0.3, u) * (1 - smooth(0.7, 1, u)) * clamp((arcY(f, clamp(u + 0.1)) - arcY(f, clamp(u - 0.1))) / 2, -JUMP.pitch, JUMP.pitch);
		return [mid + tip, mid + tip, mid - tip, mid - tip];
	}
	private makePose(dt: number): FoxPose {
		const m = this.mover;
		const sim = this.sim;
		const t = sim.time;
		const feet = this.stepper.feet;
		// (Down from a jump this step: its paws are on the top it landed on, to the millimetre, and go on from there.)
		if (!m.flight && this.landT === 0) this.footing.set(feet.map((f) => groundAt(f.x, f.z, m.level)));
		const lift = feet.map((f) => (f.planted ? 0 : Math.sin(Math.PI * f.swing)));
		const moving = clamp(m.v / 0.35);
		const trot = this.gaitBlend * moving;
		const a = this.act;
		const u = clamp(this.actT / this.actDur);
		const at = this.actT;
		const P = this.posture;
		const standing = P === 'stand';
		// ---- posture ----
		let sit = P === 'sit' ? 1 : 0;
		let lie = P === 'lie' || P === 'curl' ? 1 : 0;
		const curl = P === 'curl' ? 1 : 0;
		let bow = 0;
		let hunker = 0;
		let rise = 0;
		/** Reared on its hind legs (rig.ts `FoxPose.rear`), and its fore paws' batting (`paw`). */
		let rear = 0;
		let paw = 0;
		let roll = 0;
		let bend = clamp(m.omega * 0.2, -0.6, 0.6) * (standing ? 1 : 0);
		if (standing) {
			// The spine follows the feet: each girdle turns toward its leading foot, so the body snakes a little
			// as it walks and bends through a turn on the spot.
			const fx = Math.cos(m.h);
			const fz = -Math.sin(m.h);
			const lead = (a: number, b: number) => (feet[b].x - feet[a].x) * fx + (feet[b].z - feet[a].z) * fz;
			bend += clamp(0.55 * (lead(0, 1) - lead(2, 3)), -0.3, 0.3) * (1 - 0.5 * trot);
		}
		// ---- head and neck ----
		let neck = standing ? lerp(0.82, 0.5, moving) - 0.14 * trot : P === 'sit' ? 0.95 : P === 'lie' ? 0.72 : -0.72;
		let hy = 0;
		let hp = standing ? -0.08 * moving : 0;
		let hr = 0;
		let jaw = 0;
		let shut = 0;
		let earBack = 0.12 * trot;
		let earTurn: [number, number] = [0, 0];
		let fluff = 1;
		let lookFree = 1;
		// ---- tail: how it is carried ([lift at each joint], [swing at each joint]) ----
		let tu: [number, number, number] = [-0.55, 0.3, 0.22];
		let ty: [number, number, number] = [0, 0, 0];
		let wag = 0;
		let wagHz = 1.0;
		/** Where the tail's tip is wanted, and how much that counts over the pose (the story's touch). */
		let aim: V3 | null = null;
		let aimW = 0;
		if (standing) {
			tu = [lerp(-0.55, -0.25, moving) + 0.3 * trot, lerp(0.3, 0.18, moving) + 0.02 * trot, 0.22 - 0.1 * trot];
			// (With no room for it straight behind, it is carried round to a side, or up: `tailHold`.)
			const way = this.sim.plant.tail || this.sim.plant.narrow ? 0 : this.tailHold();
			if (way !== way) {
				// (Up over its back: lifted at the way it had, and swung in over the middle once it is up, not swept round
				// low through what stands beside it.)
				tu = [TAIL_UP[3], TAIL_UP[4], TAIL_UP[5]];
				if (!this.tailIsUp) ty = [this.tailFrom, 0, 0];
				this.tailDown = true;
			} else {
				this.tailFrom = way;
				if (way) {
					ty = [way, 0, 0];
					tu = [-0.3, 0.12, 0.1];
				}
				// (Down from up over its back: swung round over the way it is sent first, still up, then lowered there.)
				if (this.tailDown && this.tail.ang && Math.abs(this.tail.ang[0] + this.tail.ang[1] - way) > 0.4) tu = [TAIL_UP[3], TAIL_UP[4], TAIL_UP[5]];
				else this.tailDown = false;
			}
			wag = lerp(0.16, 0.2, moving) - 0.06 * trot;
			wagHz = lerp(0.4, this.stepper.rate || 1, moving);
		} else if (P === 'sit') {
			// Sitting, the tail lies round to one side along the ground, its tip by the fore paws.
			tu = [-0.12, 0.02, 0.04];
			ty = this.curlTail(0.75, 0.85, 0.6);
			wag = 0.03;
		} else if (P === 'lie') {
			tu = [-0.02, 0.0, 0.02];
			ty = this.curlTail(0.5, 0.7, 0.6);
			wag = 0.03;
		} else {
			tu = [0.02, 0.0, 0.0];
			ty = this.curlTail(1.0, 1.0, 0.85);
		}
		if (this.snug && P === 'lie') {
			// Lying close: bent round a little, the tail drawn up along its side, chin up.
			bend = this.side * 0.6;
			ty = [this.side * -0.9, this.side * -0.95, this.side * -0.8];
			neck = 0.6;
			hy = this.side * -0.35;
		}
		if (curl) {
			// Curled: the spine bent round, nose to the root of its tail, eyes shut.
			bend = this.side * 1.3;
			hy = this.side * 1.0;
			hp = -0.22;
			hr = this.side * -0.25;
			shut = 1;
			earBack = 0.35;
			lookFree = 0;
		}
		// Walking, the head goes first into the turn.
		if (standing && m.path && m.v > 0.05) {
			const p = m.pointAhead(0.7);
			hy += 0.6 * clamp(turnTo(m.h, headingOf(p[0] - m.x, p[1] - m.z)), -0.8, 0.8) * moving;
		}
		// The tip twitches now and then when it is at rest.
		if (t > this.flick + 0.5) this.flick = t + 2 + 5 * this.r();
		const tw = t >= this.flick ? Math.sin((Math.PI * (t - this.flick)) / 0.5) : 0;
		// Ears: one or the other swivels by itself.
		const e0 = bump((t * 0.31 + 0.2) % 1, 0.5, 0.06);
		const e1 = bump((t * 0.23 + 0.7) % 1, 0.5, 0.05);
		earTurn = [0.7 * e0, 0.7 * e1];
		// ---- the scenes' acts: what they look at, and a sigh's heave ----
		let heave = 0;
		const rmv = sim.robot.mover;
		const rp = sim.robot.pose;
		const rh = robotHead(rp, robotBody(rp));
		/** The robot's face, and the side of it (1 left of its heading, -1 right) the robot is on. */
		const face: V3 = [rh[12], rh[13] + 0.1, rh[14]];
		const robotSide = Math.sign(turnTo(m.h, headingOf(rmv.x - m.x, rmv.z - m.z))) || 1;
		/** Turns its head to a place (yaw and pitch, from the body's middle), by `k`. */
		const toward = (p: V3, k: number) => {
			const dx = p[0] - m.x;
			const dz = p[2] - m.z;
			hy = lerp(hy, clamp(turnTo(m.h + bend / 2, headingOf(dx, dz)), -1.45, 1.45), k);
			hp = lerp(hp, clamp(Math.atan2(p[1] - 0.45, Math.hypot(dx, dz)), -0.6, 0.8), k);
		};
		/** Its head tipped up to a place high over it (a bird perched): as `toward`, but the head goes further back. */
		const upTo = (p: V3, k: number) => {
			const dx = p[0] - m.x;
			const dz = p[2] - m.z;
			hy = lerp(hy, clamp(turnTo(m.h + bend / 2, headingOf(dx, dz)), -1.45, 1.45), k);
			hp = lerp(hp, clamp(Math.atan2(p[1] - 0.45 - 0.35 * this.rear0, Math.hypot(dx, dz)), -0.6, 1.0), k);
		};
		const sc = sim.scene;
		/** The feet as drawn: the stepper's, but for a fore paw an act lifts off the ground (`pawLift`, `dig`). */
		let paws = feet;
		switch (a) {
			case 'beg': {
				// Sat close, looking up into its face; ears up, a tilt of the head this way and that; the tail sweeping the
				// ground behind; a little bounce. Waiting, after the nudge: the same, keener.
				const k = smooth(0, 0.45, at);
				const keen = sc.phase === 'nudged' ? 1 : 0;
				toward(face, k);
				hr += (0.24 + 0.08 * keen) * Math.sin(at * 1.25) * k;
				neck = lerp(neck, 1.05, k);
				ty = [ty[0] + 0.32 * Math.sin(at * BEG.sweep) * k, ty[1] + 0.38 * Math.sin(at * BEG.sweep - 0.9) * k, ty[2] + 0.3 * Math.sin(at * BEG.sweep - 1.8) * k];
				wag = 0;
				rise = (0.01 + 0.008 * keen) * Math.abs(Math.sin(at * BEG.sweep)) * k;
				earBack = 0;
				earTurn = [0, 0];
				lookFree = 0;
				break;
			}
			case 'nudge': {
				// Twice: the nose into the robot's leg, low, eyes half shut, and back.
				const n = clamp(bump(at, NUDGE.at[0], 0.17) + 0.75 * bump(at, NUDGE.at[1], 0.15));
				const leg: V3 = [rmv.x + (m.x - rmv.x) * 0.3, 0.3, rmv.z + (m.z - rmv.z) * 0.3];
				toward(lerp3(face, leg, smooth(0, 0.3, at)), 1);
				bow = 0.32 * n;
				neck = lerp(1, 0.5, n);
				hp -= 0.12 * n;
				shut = 0.5 * n;
				earBack = 0.3 * n;
				ty = [ty[0] + 0.25 * Math.sin(at * 3), ty[1], ty[2]];
				lookFree = 0;
				break;
			}
			case 'leanInto': {
				// The hand on its head: eyes shut, ears laid back with it, the head ducked a little into the hand (the
				// crown and the back of the neck given to it from above, the robot's shoulder over them) and rolled toward
				// it, a slow wag; leant a little into the robot.
				const k = smooth(0, 0.5, at);
				toward(face, 0.55 * k);
				hp += -0.2 * k;
				hr += 0.3 * robotSide * k + 0.05 * Math.sin(at * 1.4) * k;
				neck = lerp(neck, 0.7, k);
				shut = 0.92 * k;
				earBack = 0.8 * k;
				earTurn = [0, 0];
				roll = 0.05 * robotSide * k;
				wag = 0.16 * k;
				wagHz = 0.65;
				fluff = 1 + 0.08 * k;
				lookFree = 0;
				break;
			}
			case 'content': {
				// Eyes opening slow, a lick of the lips, the tail going.
				const k = span(at, 0, this.actDur, 0.3);
				shut = 0.6 * (1 - smooth(0.2, 1.0, at));
				jaw = 0.3 * bump(at, 0.55, 0.1);
				toward(face, 0.6 * k);
				hr += 0.12 * robotSide * k;
				wag = 0.3 * k;
				wagHz = 1.8;
				earBack = 0.3 * (1 - smooth(0.4, 1.2, at));
				earTurn = [0, 0];
				lookFree = 0;
				break;
			}
			case 'sad':
			case 'sigh': {
				// Low: ears back and down, eyes open (curled, it does not sleep), the head low. Its hand on it: the eyes
				// close. A sigh: a big breath in, the head lifting with it, out, and down lower.
				this.soothed = ease(this.soothed, sc.phase === 'touch' ? 1 : 0, dt, 0.6);
				const touched = this.soothed;
				shut = curl ? lerp(0.32, 0.78, touched) : lerp(0.25, 0.7, touched);
				earBack = 0.95 - 0.25 * touched;
				earTurn = [-0.15, -0.15];
				hp -= standing ? 0.3 : 0.08;
				if (standing) {
					neck = lerp(neck, 0.35, 0.8);
					tu = [-0.85, 0.05, 0.1];
					wag = 0;
				}
				if (a === 'sigh') {
					heave = bump(at, SIGH.inhale, 0.38) - 0.4 * bump(at, SIGH.exhale, 0.3);
					hp += 0.14 * bump(at, SIGH.inhale - 0.05, 0.3) - 0.06 * bump(at, SIGH.exhale, 0.3);
					shut = Math.max(shut, 0.7 * bump(at, 1.1, 0.4));
				}
				lookFree = 0;
				break;
			}
			case 'press': {
				// Head up off its paws and into the robot's side, the cheek rubbed against it; eyes shut; curled round toward it.
				const k = smooth(0, 0.6, at);
				const side: V3 = [rmv.x + (m.x - rmv.x) * 0.2, 0.42, rmv.z + (m.z - rmv.z) * 0.2];
				toward(side, k);
				hr += (0.35 * robotSide + 0.08 * Math.sin(at * 1.6)) * k;
				neck = lerp(neck, 0.95, k);
				bend = lerp(bend, 0.4 * robotSide, k);
				shut = 0.8 * k;
				earBack = 0.6 * k;
				wag = 0.12 * k;
				wagHz = 0.7;
				lookFree = 0;
				break;
			}
			case 'wiggle': {
				// Every part of its back end going: hips swung side to side, the tail a blur, a play bow; ears back, eyes
				// squeezed, looking up at it. (Calmer under the hand.)
				const k = smooth(0, 0.3, at);
				const calm = sc.phase === 'pat' ? 0.4 : 1;
				const w = at * Math.PI * 2 * WIGGLE.hz;
				bend += 0.34 * Math.sin(w) * k * calm;
				roll = 0.08 * Math.sin(w + 1) * k * calm;
				bow = 0.22 * k;
				rise = 0.02 * Math.abs(Math.sin(w)) * k * calm;
				tu = [0.35, 0.25, 0.2];
				wag = 0.75 * k * calm;
				wagHz = 3.8;
				earBack = 0.55 * k;
				shut = 0.35 * k + 0.4 * (1 - calm);
				toward(face, k);
				hr += 0.15 * Math.sin(w * 0.5) * k;
				fluff = 1 + 0.12 * k;
				lookFree = 0;
				break;
			}
			case 'tailSweep': {
				// Sat in the grass, idle: the tail swept to and fro along the ground behind it.
				const k = span(at, 0.3, this.actDur + 10, 0.5);
				const sw = 0.15 * Math.sin(at * 2.4) * (1 - smooth(TAIL_FIRE.sweep - 0.6, TAIL_FIRE.sweep, at));
				aim = [this.fireAt[0] + Math.sin(m.h) * sw, this.fireAt[1], this.fireAt[2] + Math.cos(m.h) * sw];
				aimW = 0.8 * k;
				break;
			}
			case 'startle': {
				// A jump: ears flat, fur and tail up, eyes on the fire.
				const st = bump(at, 0.12, 0.12);
				rise = 0.1 * st;
				hunker = 0.55 * smooth(0, 0.15, at);
				earBack = 1;
				fluff = 1 + 0.45 * smooth(0, 0.2, at);
				tu = [0.25, 0.15, -0.1];
				// (A tail still laid where it swept, as it caught, is let go of over a moment, not flung up in a step.)
				aimW = this.aimW * (1 - smooth(0, 0.4, at));
				toward([sim.blaze.x, 0.15, sim.blaze.z], smooth(0, 0.12, at));
				lookFree = 0;
				break;
			}
			case 'fret': {
				// From the fire to the robot and back: low, ears flat, tail down.
				const k = smooth(0, 0.3, at);
				const which = Math.floor(at / 1.3) % 2;
				toward(which ? face : [sim.blaze.x, 0.15, sim.blaze.z], 0.85 * k);
				hunker = 0.35 * k;
				earBack = 0.9 * k;
				tu = [-0.7, 0.1, 0.15];
				wag = 0;
				fluff = 1 + 0.2 * k;
				lookFree = 0;
				break;
			}
			case 'sheepish': {
				// Sorry: head low, looking up at it from under its brows, ears back, tail tucked, the flame small.
				const k = smooth(0, 0.5, at);
				toward(face, 0.55 * k);
				hp -= 0.32 * k;
				neck = lerp(neck, 0.45, k);
				earBack = 0.8 * k;
				earTurn = [-0.2 * k, -0.2 * k];
				tu = [-0.9, -0.05, 0.05];
				wag = 0.04;
				hr += 0.12 * robotSide * k;
				lookFree = 0;
				break;
			}
			case 'yawn': {
				// The head goes back, the mouth wide, eyes shut, ears flat; then a lick of the lips.
				const k = span(at, YAWN.open, YAWN.shut, YAWN.ease);
				jaw = k + 0.25 * bump(at, YAWN.lick, 0.07);
				hp += 0.42 * k;
				neck += 0.1 * k;
				shut = smooth(0.2, 0.5, at) * (1 - smooth(1.3, 1.6, at));
				earBack = Math.max(earBack, 0.7 * k);
				bow += standing ? 0.12 * k : 0;
				lookFree = 0;
				break;
			}
			case 'stretch': {
				// Fore paws out, chest to the ground, tail up; then forward over them with the hind legs long. (Not down
				// onto a lump before it: with one under its nose the bow is a shallow one.)
				const room = clamp((this.deck.lows.at(m.x + 0.3 * Math.cos(m.h), m.z - 0.3 * Math.sin(m.h)) - 0.05) / 0.2);
				const front = span(at, 0.1, 1.3, 0.35) * room;
				const back = span(at, 1.25, 2.2, 0.3);
				bow = front;
				hunker = back * 0.9;
				hp += 0.25 * front + 0.15 * back;
				neck = lerp(neck, 0.35, front);
				tu = [0.5 * front + 0.1, 0.25, 0.2];
				earBack = 0.5 * front;
				shut = 0.8 * front;
				jaw = 0.25 * bump(at, 0.9, 0.2);
				lookFree = 0;
				break;
			}
			case 'shiver': {
				// Cold and wet: a quick tremble, fur up, down a little on its legs.
				const k = span(at, 0, this.actDur, SHIVER.ease);
				const w = at * SHIVER.swing;
				roll = 0.045 * k * Math.sin(w);
				hr += 0.07 * k * Math.sin(w + 1);
				fluff = 1 + 0.16 * k;
				earBack = Math.max(earBack, 0.5 * k);
				hunker = 0.25 * k;
				break;
			}
			case 'shake': {
				// A shake that starts at the nose and runs down to the tail.
				const k = Math.pow(Math.sin(Math.PI * u), 0.6);
				const w = at * SHAKE.swing;
				hr += 0.55 * k * Math.sin(w);
				roll = 0.22 * k * Math.sin(w - 1.0);
				ty = [0.5 * k * Math.sin(w - 2.0), 0.6 * k * Math.sin(w - 2.8), 0.6 * k * Math.sin(w - 3.6)];
				earBack = 0.5 * k;
				shut = k;
				fluff = 1 + 0.35 * k;
				lookFree = 0;
				break;
			}
			case 'sniff': {
				// Nose to the ground, working from side to side.
				const k = span(at, 0, this.actDur, SNIFF.ease);
				neck = lerp(neck, -0.86, k);
				hp += -0.5 * k + 0.05 * Math.sin(at * SNIFF.bob) * k;
				hy += 0.4 * Math.sin(at * 2.6) * k;
				tu = [lerp(tu[0], -0.2, k), 0.15, 0.1];
				wag = 0.1;
				wagHz = 2.2;
				lookFree = 0;
				break;
			}
			case 'trail': {
				// On a scent, walking: nose low and working it from side to side, ears forward, the tail out level.
				const k = smooth(0, 0.4, at);
				neck = lerp(neck, -0.45, k);
				hp += (-0.4 + 0.05 * Math.sin(at * SNIFF.bob)) * k;
				hy += 0.3 * Math.sin(at * 2.2) * k;
				earTurn = [0, 0];
				tu = [lerp(tu[0], -0.12, k), 0.15, 0.12];
				wag = 0.08;
				wagHz = 1.8;
				lookFree = 1 - k;
				break;
			}
			case 'pawLift': {
				// Stock still, one fore paw held up and drawn back, ears forward, head up and a little cocked: listening.
				const k = span(at, 0, this.actDur, PAWLIFT.ease);
				const i = (this.actDur * 7) % 2 < 1 ? 0 : 1;
				if (standing && !m.path)
					paws = feet.map((f, j) => (j === i ? { ...f, x: f.x - Math.cos(m.h) * 0.035 * k, z: f.z + Math.sin(m.h) * 0.035 * k, y: f.y + PAWLIFT.lift * k, planted: false } : f));
				neck = lerp(neck, 0.95, k);
				hp += 0.08 * k;
				hr += (i ? 0.14 : -0.14) * k;
				earTurn = [0, 0];
				earBack = 0;
				tu = [lerp(tu[0], 0.05, k), 0.2, 0.15];
				wag = 0;
				lookFree = 1;
				break;
			}
			case 'dig': {
				// Head down at it, the fore paws scraping back in turn, the tail up and going.
				const k = span(at, 0, this.actDur, DIG.ease);
				bow = 0.4 * k;
				neck = lerp(neck, -0.6, k);
				hp += -0.45 * k + 0.04 * Math.sin(at * DIG.stroke * 2) * k;
				earTurn = [0, 0];
				tu = [lerp(tu[0], 0.35, k), 0.2, 0.15];
				wag = 0.15 * k;
				wagHz = 2.4;
				lookFree = 0;
				if (standing && !m.path)
					paws = feet.map((f, j) => {
						if (j > 1) return f;
						const w = at * DIG.stroke + j * Math.PI;
						const back = 0.05 * Math.cos(w) * k;
						return { ...f, x: f.x - Math.cos(m.h) * back, z: f.z + Math.sin(m.h) * back, y: f.y + 0.05 * Math.max(0, Math.sin(w)) * k, planted: k < 0.02 && f.planted };
					});
				break;
			}
			case 'sneeze': {
				// A breath in, the head drawn back and up, eyes screwing shut; snapped down at `SNEEZE.at` (the sneeze);
				// a shake of the head after.
				const back = smooth(0.05, SNEEZE.at, at) * (1 - smooth(SNEEZE.at, SNEEZE.at + SNEEZE.snap, at));
				const down = smooth(SNEEZE.at, SNEEZE.at + SNEEZE.snap, at) * (1 - smooth(SNEEZE.at + 0.15, this.actDur, at));
				const shake = smooth(SNEEZE.at + 0.1, SNEEZE.at + 0.2, at) * (1 - smooth(SNEEZE.at + 0.2, this.actDur, at));
				neck = lerp(lerp(neck, 0.9, back), 0.2, down);
				hp += 0.35 * back - 0.5 * down;
				hr += 0.25 * Math.sin((at - SNEEZE.at) * 30) * shake;
				jaw = 0.3 * back;
				shut = Math.max(back, down);
				earBack = 0.6 * Math.max(back, down);
				bow = 0.15 * down;
				lookFree = 0;
				break;
			}
			case 'reflect': {
				// Head down over the water; a tilt one way, then the other; an ear turned; a paw is not risked.
				const k = span(at, 0, this.actDur, 0.5);
				neck = lerp(neck, -0.55, k);
				hp += -0.55 * k;
				hr += 0.32 * Math.sin(at * 2.1) * k;
				tu = [lerp(tu[0], 0.1, k), 0.2, 0.15];
				wag = 0.12 * k;
				wagHz = 1.4;
				earTurn = [0, 0];
				lookFree = 0;
				break;
			}
			case 'hackles':
			case 'growl':
			case 'bark': {
				// At the eyes in the dark (`visitorPart`): stood stiff, a little crouched, the head level and thrust at them,
				// ears pricked forward, the tail held low and still, bushed. A growl: the head lower, the lips drawn back a
				// little, ears half back, the jaw working with it. A bark: the head jerked up and forward, the mouth snapped
				// open and shut.
				const k = smooth(0, 0.25, at);
				if (sim.visitorHere) toward(sim.visitorLook(), k);
				neck = lerp(neck, 0.55, k);
				hunker = 0.14 * k;
				earBack = 0;
				earTurn = [0, 0];
				tu = [-0.62, 0.02, 0.06];
				wag = 0;
				if (a === 'growl') {
					const g = span(at, 0, this.actDur, GROWL.ease);
					hp -= 0.14 * g;
					neck = lerp(neck, 0.4, g);
					earBack = 0.35 * g;
					jaw = (0.05 + 0.025 * Math.sin(at * 31) * Math.sin(at * 7)) * g;
					hunker += 0.08 * g;
				} else if (a === 'bark') {
					const b = bump(at, BARK.at, BARK.open);
					hp += 0.22 * b;
					neck = lerp(neck, 0.8, b);
					jaw = 0.32 * b;
					hunker = Math.max(0, hunker - 0.1 * b);
				}
				lookFree = 0;
				break;
			}
			case 'alert': {
				neck = 1;
				earTurn = [0, 0];
				tu = [0.3, 0.3, 0.2];
				lookFree = 1;
				break;
			}
			case 'scratchEar':
			case 'sleepyLook': {
				const k = span(at, 0, this.actDur, 0.4);
				neck = lerp(neck, 0.6, k);
				hr += 0.2 * k;
				shut = 0.55 * k;
				earTurn = [0.6 * k, 0];
				lookFree = k * 0.7;
				break;
			}
			case 'excited': {
				// Stock still at the sight of it: tall, ears pricked forward, the head tipped back to it, mouth a little
				// open; the tail up high and going hard.
				const k = smooth(0, 0.2, at);
				upTo(sim.birdHead(this.birdAt), k);
				neck = lerp(neck, 1, k);
				jaw = 0.12 * k;
				earBack = 0;
				earTurn = [0, 0];
				tu = [0.75, 0.45, 0.3];
				wag = 0.3 * k;
				wagHz = EXCITED.wagHz;
				lookFree = 0;
				break;
			}
			case 'spot': {
				// At the sight of the squirrel (`Fox.chasePart`): stock still and tall, the head to it, ears pricked, the
				// tail held still; let go again over the last fifth of a second, as it is off after it.
				const k = span(at, 0, this.actDur, 0.2);
				const p = sim.squirrel.at(sim.time).p;
				upTo([p[0], p[1] + 0.12, p[2]], k);
				neck = lerp(neck, 1, k);
				jaw = 0.1 * k;
				earBack *= 1 - k;
				earTurn = [earTurn[0] * (1 - k), earTurn[1] * (1 - k)];
				wag *= 1 - k;
				lookFree *= 1 - k;
				break;
			}
			case 'creep': {
				// Closer under it, low on bent legs, the head up to it all the way; the tail still high and going.
				upTo(sim.birdHead(this.birdAt), 1);
				hunker = 0.45;
				neck = lerp(neck, 0.85, 0.8);
				earBack = 0;
				earTurn = [0, 0];
				tu = [0.55, 0.35, 0.25];
				wag = 0.2;
				wagHz = 6;
				lookFree = 0;
				break;
			}
			case 'rearUp': {
				// Twice a spring: the weight back onto the haunches, a quick lunge up off the hind legs with the fore legs
				// reaching up and out at it, the head and neck stretched up to it, a pause at the top swiping the air, and
				// a drop back onto the fore paws, sinking into the landing; the tail out behind and low, sweeping, to
				// balance it; eyes on the bird all the while.
				let up = 0;
				for (const sp of REAR.springs) {
					const u = sp + REAR.lunge + REAR.top;
					up = Math.max(up, smooth(sp, sp + REAR.lunge, at) * (1 - smooth(u, u + REAR.drop, at)));
					const load = smooth(sp - REAR.load, sp - 0.05, at) * (1 - smooth(sp, sp + 0.06, at));
					const land = smooth(u + REAR.drop * 0.6, u + REAR.drop + 0.08, at) * (1 - smooth(u + REAR.drop + 0.1, u + REAR.drop + 0.45, at));
					hunker = Math.max(hunker, 0.75 * load, 0.4 * land);
					rise += 0.07 * Math.sin(Math.PI * clamp((at - sp) / REAR.hopAir));
				}
				rear = up;
				paw = at * REAR.batHz;
				upTo(sim.birdHead(this.birdAt), 1);
				neck = 1;
				jaw = (0.15 + 0.1 * Math.sin(at * 7)) * up;
				earBack = 0;
				earTurn = [0, 0];
				tu = [lerp(0.6, -0.05, up), lerp(0.4, 0.08, up), lerp(0.3, 0.12, up)];
				ty = [0.22 * Math.sin(at * 4.5) * up, 0.3 * Math.sin(at * 4.5 - 0.8) * up, 0.35 * Math.sin(at * 4.5 - 1.6) * up];
				wag = 0;
				lookFree = 0;
				break;
			}
			case 'hopeful': {
				// Down again: one more look up at it, the head cocked one way and the other, ears up; the tail slow.
				const k = smooth(0, 0.3, at);
				upTo(sim.birdHead(this.birdAt), k);
				hr += 0.3 * Math.sin(at * 2.4) * k;
				neck = lerp(neck, 1, k);
				earBack = 0;
				earTurn = [0, 0];
				tu = [0.35, 0.25, 0.2];
				wag = 0.12;
				wagHz = 3;
				lookFree = 0;
				break;
			}
			case 'gazeUp': {
				// Sat staring up at it, the tail swishing along the ground behind.
				const k = smooth(0, 0.5, at);
				upTo(sim.birdHead(this.birdAt), k);
				neck = lerp(neck, 1, k);
				earTurn = [0, 0];
				ty = [ty[0] + 0.3 * Math.sin(at * 2.2) * k, ty[1] + 0.35 * Math.sin(at * 2.2 - 0.9) * k, ty[2] + 0.3 * Math.sin(at * 2.2 - 1.8) * k];
				lookFree = 0;
				break;
			}
			case 'thornYelp': {
				// Stepped on it: a start and a yelp, a little hop off the paw, the paw snatched up and shaken; the head down to it.
				const Y = THORN.yelp;
				const i = sim.thorn.paw;
				const up = smooth(Y.at, Y.at + 0.1, at) * (1 - smooth(this.actDur - 0.35, this.actDur, at));
				const shake = span(at, Y.shake, Y.shake + Y.shakeDur, 0.1);
				rise += 0.04 * Math.sin(Math.PI * clamp((at - Y.at) / (2 * (Y.hop - Y.at))));
				hunker += 0.2 * bump(at, Y.at + 0.03, 0.08);
				if (standing) paws = this.heldPaw(feet, i, -0.03 + 0.022 * Math.sin(at * Y.shakeHz) * shake, 0.09 + 0.018 * Math.sin(at * Y.shakeHz + 1.3) * shake, up);
				const look = smooth(Y.at + 0.15, Y.at + 0.45, at);
				hy = lerp(hy, i === 0 ? 0.55 : -0.55, look);
				hp = lerp(hp, -0.45, look);
				neck = lerp(neck, 0.55, look);
				jaw = 0.32 * bump(at, Y.at + 0.07, 0.09);
				shut = 0.8 * bump(at, Y.at + 0.07, 0.1);
				earBack = 0.75 * smooth(Y.at, Y.at + 0.08, at) * (1 - 0.4 * smooth(1.0, this.actDur, at));
				tu = [lerp(tu[0], -0.75, up), 0.15, 0.1];
				wag = 0;
				lookFree = 0;
				break;
			}
			case 'lickPaw': {
				// Sat, the sore paw up to its muzzle, the head down over it, licking at the pad.
				const L = THORN.lick;
				const i = sim.thorn.paw;
				const k = span(at, 0, this.actDur, 0.4);
				paws = this.heldPaw(feet, i, 0.1, 0.1, k, 0.5);
				hy = lerp(hy, i === 0 ? 0.3 : -0.3, k);
				hp = lerp(hp, -0.62, k);
				neck = lerp(neck, 0.35, k);
				jaw = 0.13 * Math.max(0, Math.sin((at - L.at) * L.hz)) * span(at, L.at, L.at + L.long, 0.1);
				shut = 0.55 * k;
				earBack = 0.35 * k;
				lookFree = 0;
				break;
			}
			case 'pawOut': {
				// Sat before the robot, the sore paw held out to it as far as it goes, ears back, looking up at it from under
				// its brows, the head a little on one side; the tail flat. Once the robot has the paw it turns its head right
				// away from it, up and round over its far shoulder, the side away from the eye (as a dog does while its paw is
				// seen to, wincing; and so from the eye, which the robot faces over the paw, nothing is before the paw, the
				// robot's fingers at it or the thorn coming out: turned to the eye instead, its face would be right over
				// them). At the tug a flinch: eyes shut tight, ears flat, the head further round (the paw kept where it is); then it settles, eyes soft.
				const i = sim.thorn.paw;
				const k = smooth(0, 0.9, at);
				paws = this.heldPaw(feet, i, THORN_PAW[0] - FX.feet[i][0], THORN_PAW[1] - FX.ankle, k, 0.4);
				// (The paw held out gives way to the robot's arms and barrel, where they do not have it in hand: it walking off
				// past it once it has let go swept an elbow through it. It is let down toward where it stood, by as much as
				// keeps it a little off them.)
				const holds = sim.robot.act;
				if (holds !== 'pawTake' && holds !== 'thornPull' && holds !== 'bandageWrap' && holds !== 'pawLet' && sim.robot.mover.level === m.level) {
					const held = this.heldPaw(feet, i, THORN_PAW[0] - FX.feet[i][0], THORN_PAW[1] - FX.ankle, 1, 0.4)[i];
					const py = groundAt(held.x, held.z, m.level) + held.y + 0.03;
					let room = Infinity;
					for (const b of sim.robot.limbs.concat(sim.robot.barrel)) room = Math.min(room, Math.hypot(b.p[0] - held.x, b.p[1] - py, b.p[2] - held.z) - b.r - 0.03);
					const give = clamp((room - 0.015) / 0.06);
					if (give < 1) paws = this.heldPaw(feet, i, THORN_PAW[0] - FX.feet[i][0], THORN_PAW[1] - FX.ankle, k * give, 0.4);
				}
				const since = t - sim.thorn.tugAt;
				const flinch = smooth(0, 0.07, since) * (1 - smooth(0.25, THORN.pull.relax, since));
				const eased = smooth(0.3, THORN.pull.relax, since);
				const ra = sim.robot.act;
				this.averted = ease(this.averted, ra === 'pawTake' || ra === 'thornPull' || ra === 'bandageWrap' || ra === 'pawLet' || sim.robot.pose.lean > 0.3 ? 1 : 0, dt, 0.2);
				const av = smooth(0, 1, this.averted);
				toward(face, k * (1 - av));
				// (Round to its side away from the eye, which looks from +x+z: heading -π/4.)
				const eyeSide = Math.sign(turnTo(m.h, -Math.PI / 4)) || 1;
				hy = lerp(hy, -eyeSide * (THORN_AWAY + 0.2 * flinch), k * av);
				hp = lerp(hp, 0.2, k * av);
				hp += -0.12 * k * (1 - av) - 0.1 * flinch;
				neck = lerp(neck, 0.8, k) + 0.1 * av - 0.12 * flinch;
				hr += 0.2 * k * (1 - eased);
				shut = Math.max(0.15 * k, flinch, 0.35 * eased);
				earBack = Math.min(1, (0.55 - 0.3 * eased) * k + 0.4 * flinch + 0.6 * av);
				earTurn = [0, 0];
				tu = [-0.15, 0.0, 0.02];
				wag = 0.02 + 0.05 * eased;
				lookFree = 0;
				break;
			}
			case 'pawTest': {
				// Stood, it looks down at the paw and sets it down by itself, carefully: touched down at `THORN.test.at`, its
				// weight on it after.
				const i = sim.thorn.paw;
				const down = smooth(0.1, THORN.test.at, at);
				if (standing) paws = this.heldPaw(feet, i, -0.03 * (1 - down), THORN.limp.lift * (1 - down), at < THORN.test.at ? 1 : 0);
				hy = lerp(hy, i === 0 ? 0.35 : -0.35, smooth(0, 0.3, at));
				hp = lerp(hp, -0.4, smooth(0, 0.3, at));
				neck = lerp(neck, 0.6, smooth(0, 0.3, at));
				earBack = 0;
				earTurn = [0, 0];
				tu = [lerp(tu[0], -0.35, 0.5), tu[1], tu[2]];
				lookFree = 0;
				break;
			}
			case 'handLick': {
				// Its tongue to the robot's hand held down to it: twice, eyes half shut, the tail going.
				const rb = robotBones(rp, this.thornBuf);
				const hand = sim.robot.leadR ? rb.handR : rb.handL;
				toward(hand, smooth(0, 0.3, at));
				neck = lerp(neck, 0.45, smooth(0, 0.3, at));
				const lick = Math.max(bump(at, THORN.thanks.at[0], 0.08), 0.8 * bump(at, THORN.thanks.at[1], 0.08));
				jaw = 0.2 * lick;
				hp += 0.08 * lick;
				shut = 0.45;
				earBack = 0.2;
				wag = 0.35;
				wagHz = 2.6;
				lookFree = 0;
				break;
			}
			case 'bandagePull': {
				// Sat, the bandaged paw up to its mouth; it takes the strip in its teeth (`bite`), pulls it off with a toss
				// of its head (`pull`), holds it a moment, and drops it (`drop`), the paw back down.
				const O = THORN.off;
				const i = sim.thorn.paw;
				const k = span(at, 0, O.pull + 0.25, 0.4);
				paws = this.heldPaw(feet, i, 0.1, 0.1, k, 0.5);
				const pulled = smooth(O.pull - 0.1, O.pull + 0.15, at) * (1 - smooth(O.drop, this.actDur, at));
				hy = lerp(lerp(hy, i === 0 ? 0.3 : -0.3, k), i === 0 ? -0.5 : 0.5, pulled);
				hp = lerp(lerp(hp, -0.6, k), 0.15, pulled);
				neck = lerp(lerp(neck, 0.35, k), 0.85, pulled);
				jaw = 0.16 * smooth(0.3, O.bite - 0.15, at) * (1 - smooth(O.bite - 0.15, O.bite, at)) + 0.05 * pulled + 0.22 * bump(at, O.drop + 0.05, 0.1);
				shut = 0.3 * k;
				earBack = 0.2;
				wag = 0.1 * pulled;
				lookFree = 0;
				break;
			}
			case 'stalk':
			case 'freeze': {
				// Stalking a bird on the ground (`stalkPart`): down low on bent legs, chest and hips a quarter lower than
				// stood, the chest a little the lower; the head level and thrust at it, ears forward; the tail low and
				// straight but for its tip twitching. Frozen: stock still mid-step, the fore paw that was coming forward held
				// up (`freezeUp`), not a twitch. (The crouch is timed from `lowFrom`: a freeze or a creep does not begin it again.)
				const fz = a === 'freeze';
				const k = smooth(0, 0.35, t - this.lowFrom);
				hunker = 1 * k;
				bow = 0.45 * k;
				toward(sim.birdHead(this.birdAt), k);
				hp = lerp(hp, -0.05, 0.5 * k);
				neck = lerp(neck, 0.3, k);
				earBack = 0;
				earTurn = [0, 0];
				tu = [lerp(tu[0], -0.02, k), 0, 0.03];
				ty = [0, 0, fz ? 0 : 0.35 * Math.sin(at * 11) * Math.max(0, Math.sin(at * 1.7))];
				wag = 0;
				lookFree = 0;
				break;
			}
			case 'shimmy': {
				// Before the dash: from the stalk's crouch the chest goes lower still and the haunches up, wiggling side to
				// side, the head level and still on it; the tail low and twitching.
				const k = smooth(0, 0.25, at);
				bow = lerp(0.45, 0.8, k);
				hunker = lerp(1, 0.6, k);
				bend += 0.12 * Math.sin(at * 22) * smooth(0.15, 0.4, at);
				toward(sim.birdHead(this.birdAt), 1);
				neck = lerp(neck, 0.2, k);
				earBack = 0;
				earTurn = [0, 0];
				tu = [0.02, 0.02, 0.05];
				ty = [0.2 * Math.sin(at * 22), 0.1 * Math.sin(at * 22 - 1), 0.3 * Math.sin(at * 13)];
				wag = 0;
				lookFree = 0;
				break;
			}
			case 'dash': {
				// Bounding at it: up and stretched out in the air, gathered as it comes down; ears back, the tail out behind.
				const v = clamp(at / this.airDur);
				rise = 0.1 * Math.sin(Math.PI * v);
				bow = -0.35 * Math.sin(Math.PI * v) + 0.2 * smooth(0.7, 1, v);
				toward(sim.birdHead(this.birdAt), 1);
				neck = 0.45;
				earBack = 0.5;
				tu = [0.25, 0.1, 0.05];
				ty = [0, 0, 0];
				wag = 0;
				lookFree = 0;
				break;
			}
			case 'snap': {
				// At it as it goes up: the jaws snapped up after it and a fore paw swiped, half up off the ground.
				const up = Math.sin(Math.PI * clamp(at / this.actDur));
				rear = 0.35 * up;
				paw = at * REAR.batHz;
				upTo(sim.birdHead(this.birdAt), 1);
				hp += 0.25 * up;
				neck = 1;
				jaw = 0.5 * Math.max(0, Math.sin(Math.PI * clamp(at / 0.25)));
				earBack = 0;
				earTurn = [0, 0];
				tu = [0.3, 0.15, 0.1];
				wag = 0;
				lookFree = 0;
				break;
			}
			case 'skid': {
				// Pulled up: braced back on its fore legs, the head coming up after it.
				const k = 1 - smooth(0.2, this.actDur, at);
				bow = -0.3 * k;
				hunker = 0.3 * k;
				upTo(sim.birdHead(this.birdAt), smooth(0, 0.3, at));
				neck = lerp(neck, 0.9, smooth(0, 0.3, at));
				earBack = 0.2 * k;
				tu = [0.35, 0.2, 0.1];
				lookFree = 0;
				break;
			}
			case 'huff': {
				// A huff: a short snort and a shake of the head, ears back a moment, the tail flicked down.
				const k = span(at, 0, this.actDur, 0.15);
				hp += -0.15 * k;
				hr += 0.25 * Math.sin(at * 20) * (1 - smooth(0.1, this.actDur, at)) * k;
				jaw = 0.08 * Math.sin(Math.PI * clamp(at / 0.2));
				earBack = 0.45 * k;
				tu = [lerp(tu[0], 0.05, k), 0.05, 0];
				wag = 0;
				lookFree = 1 - k;
				break;
			}
			case 'crouch': {
				// The wind-up: chest low, haunches up and wriggling, eyes on it.
				const k = smooth(0, 0.3, at);
				bow = 0.75 * k;
				hunker = 0.25 * k;
				bend += 0.14 * Math.sin(at * 30) * smooth(0.25, 0.6, at);
				neck = lerp(neck, 0.25, k);
				hp += 0.2 * k;
				tu = [0.1, 0.1, 0.1];
				ty = [0.25 * Math.sin(at * 30), 0, 0];
				earTurn = [0, 0];
				lookFree = 1;
				break;
			}
			case 'gather': {
				// The gathering before a jump up or down the machine (`jump`): low on its haunches and still, its head
				// held on where it will land (`gaze`), whatever else would have its eye.
				const k = smooth(0, 0.3, at);
				bow = 0.6 * k;
				hunker = 0.3 * k;
				neck = lerp(neck, 0.4, k);
				const g = this.gaze;
				if (g) {
					const dx = g[0] - m.x;
					const dz = g[2] - m.z;
					hy = lerp(hy, clamp(turnTo(m.h, headingOf(dx, dz)), -0.4, 0.4), k);
					hp = lerp(hp, clamp(Math.atan2(g[1] - raised(m.level, m.x, m.z) - 0.45, Math.hypot(dx, dz)), -0.5, 0.7), k);
				}
				tu = [0.1, 0.1, 0.1];
				earTurn = [0, 0];
				lookFree = 0;
				break;
			}
			case 'jump': {
				// Up and down the machine (`jump`): stretched out off the hind legs, gathered over the top, reaching down to land.
				const v = m.flight ? m.flight.t / m.flight.dur : 1;
				bow = -0.35 * Math.sin(Math.PI * Math.min(1, v * 1.5)) + 0.45 * smooth(0.7, 1, v);
				neck = 0.5;
				hp += 0.15 - 0.45 * smooth(0.55, 1, v);
				tu = [0.45, 0.2, 0.1];
				earBack = 0.5;
				lookFree = 0;
				break;
			}
			case 'leap': {
				const v = clamp(at / 0.4);
				rise = 0.24 * Math.sin(Math.PI * v);
				bow = -0.5 * Math.sin(Math.PI * Math.min(1, v * 1.4)) + 0.55 * smooth(0.6, 1, v);
				neck = 0.55;
				hp += 0.1 - 0.5 * smooth(0.5, 1, v);
				tu = [0.5, 0.2, 0.1];
				earBack = 0.6;
				lookFree = 0;
				break;
			}
			case 'land': {
				// Down on the fore paws, then up, looking for where it went.
				const k = 1 - smooth(0, 0.5, at);
				bow = 0.7 * k;
				neck = lerp(neck, 0.1, k);
				hp += -0.5 * k;
				tu = [0.6, 0.3, 0.2];
				lookFree = 1 - k;
				break;
			}
			case 'watchKeys': {
				neck = 1;
				earTurn = [0, 0];
				hr += 0.14 * Math.sin(at * 1.4);
				lookFree = 1;
				break;
			}
			case 'tailTouch': {
				// Up; a look back over its shoulder; the tail lifts, hangs, and flicks back onto the terminal.
				const s = sim.story.s;
				const up = smooth(S.stand + 0.25, S.touch - 0.3, s);
				// Poised over the button, then onto it in a tenth of a second, a moment's rest there, and off.
				const hit = smooth(S.touch - 0.1, S.touch, s) * (1 - smooth(S.touch + 0.14, S.touch + 0.3, s));
				const down = smooth(S.touch + 0.2, S.touch + 0.9, s);
				const k = up * (1 - down);
				tu = [lerp(-0.4, 0.62, k), 0.3 * k, 0.2 * k];
				ty = [0, 0, 0];
				wag = 0;
				aim = [TAIL_TOUCH[0] + 0.02 * (1 - hit), TAIL_TOUCH[1] + 0.13 * (1 - hit), TAIL_TOUCH[2] + 0.13 * (1 - hit)];
				aimW = k;
				hy += -1.25 * k;
				hp += 0.15 * k;
				neck = 0.9;
				bow = 0.2 * hit;
				hunker = -0.25 * hit;
				earTurn = [0, 0];
				earBack = 0.3 * hit;
				fluff = 1 + 0.25 * hit;
				lookFree = 0;
				break;
			}
			case 'watchFire': {
				const d = PLACES.door;
				neck = 1;
				earTurn = [0, 0];
				tu = [0.1, 0.25, 0.2];
				hy += clamp(turnTo(m.h, headingOf(d[0] - m.x, d[2] - m.z)), -1.2, 1.2) * 0.9;
				hp += 0.1;
				lookFree = 0;
				break;
			}
			case 'fluff': {
				// The fire catches: a start, ears flat then high, the tail straight up and twice its size.
				const st = bump(at, 0.12, 0.12);
				const k = smooth(0, 0.25, at);
				rise = 0.07 * st;
				hunker = 0.5 * st;
				earBack = 0.8 * st;
				fluff = 1 + 0.62 * k * (1 - 0.35 * smooth(1, 1.9, at));
				tu = [1.05 * k, 0.3 * k, -0.35 * k];
				ty = [0.08 * Math.sin(at * 24) * k, 0.1 * Math.sin(at * 24 - 1), 0.1 * Math.sin(at * 24 - 2)];
				wag = 0;
				neck = 1;
				hy += clamp(turnTo(m.h, headingOf(PLACES.door[0] - m.x, PLACES.door[2] - m.z)), -1.2, 1.2) * 0.9;
				hp += 0.2;
				lookFree = 0;
				break;
			}
			case 'happy': {
				// A bow, a bounce, the tail going like a flag.
				const k = span(at, 0, this.actDur, HAPPY.ease);
				bow = 0.5 * k * (0.5 + 0.5 * Math.sin(at * 5));
				rise = 0.035 * k * Math.abs(Math.sin(at * HAPPY.bounce));
				tu = [0.85, 0.2, 0.15];
				wag = 0.4 * k;
				wagHz = 2.6;
				neck = 0.95;
				hy += clamp(turnTo(m.h, headingOf(sim.robot.mover.x - m.x, sim.robot.mover.z - m.z)), -1.2, 1.2) * 0.9;
				hp += 0.3;
				hr += 0.18 * Math.sin(at * 3);
				earTurn = [0, 0];
				fluff = 1.15;
				lookFree = 0;
				break;
			}
		}
		// ---- a stalk's freeze (`stalkPart`): the fore paw that was coming forward held up, eased up as it freezes and down
		// again as it goes on (a step of its own after), never dropped in one frame ----
		this.freezeUp = clamp(this.freezeUp + ((a === 'freeze' && standing ? dt : -dt) / 0.15));
		if (this.freezeUp > 0 && standing && paws === feet) {
			const lift = smooth(0, 1, this.freezeUp);
			const i = this.freezePaw;
			paws = feet.map((f, j) => (j === i ? { ...f, x: f.x - Math.cos(m.h) * 0.03 * lift, z: f.z + Math.sin(m.h) * 0.03 * lift, y: f.y + 0.05 * lift, planted: false } : f));
		}
		// ---- the thorn: the sore fore paw held up and tucked as it goes on three legs; the head nods as the sound fore
		// paw takes its weight, the chest leant over it ----
		if (this.sore !== null) this.soreWas = this.sore;
		this.limpK = ease(this.limpK, this.sore !== null && standing ? this.limpTo : 0, dt, 0.1);
		if (this.limpK > 0.002 && paws === feet && standing) {
			const i = this.soreWas;
			const k = this.limpK;
			paws = this.heldPaw(feet, i, -0.035, THORN.limp.lift * k + 0.008 * Math.sin(t * 4.2) * k, 1);
			const nod = bump(t - this.soundDown, 0.09, 0.1) * moving * k;
			hp -= THORN.limp.dip * 2.2 * nod;
			neck -= THORN.limp.dip * 2.5 * nod;
			roll += (i === 0 ? 1 : -1) * THORN.limp.lean * k * (0.5 + 0.5 * moving);
			earBack += 0.15 * k;
		}
		if (this.inScene && t - sc.poked[0] < 1.8) {
			const k = span(t - sc.poked[0], 0, 1.8, 0.35);
			hy = lerp(hy, clamp(turnTo(m.h, -Math.PI / 4), -1.3, 1.3), 0.7 * k);
			hp += 0.15 * k;
			earTurn = [0, 0];
			wag = Math.max(wag, 0.3 * k);
			wagHz = Math.max(wagHz, 2.2);
		}
		// ---- gait: the body rides its feet ----
		const fl = (lift[0] + lift[1]) * moving;
		const hl = (lift[2] + lift[3]) * moving;
		this.bobF = ease(this.bobF, -0.012 * fl + 0.018 * trot * (lift[0] + lift[1] > 0.6 ? 1 : -0.3), dt, 0.05);
		this.bobH = ease(this.bobH, -0.012 * hl + 0.018 * trot * (lift[2] + lift[3] > 0.6 ? 1 : -0.3), dt, 0.05);
		// Each girdle tips over the leg that carries it: shoulders and hips rise and fall by themselves.
		this.roll = ease(this.roll, 0.11 * (lift[0] - lift[1]) * moving * (1 - 0.6 * trot), dt, 0.07);
		this.rollH = ease(this.rollH, 0.11 * (lift[2] - lift[3]) * moving * (1 - 0.6 * trot), dt, 0.07);
		this.rise0 = ease(this.rise0, rise, dt, 0.03);
		this.rear0 = ease(this.rear0, rear, dt, 0.05);
		// ---- breath: quicker after a run, slow and deep asleep ----
		this.effort = ease(this.effort, m.v > 0.95 ? 1 : 0, dt, m.v > 0.95 ? 1.2 : 3.5);
		const rate = this.asleep ? SLEEP_BREATH : 0.45 + 1.3 * this.effort;
		this.breathT += dt * rate;
		const breath = 1 + (this.asleep ? 0.055 : 0.02 + 0.02 * this.effort) * Math.sin(this.breathT * Math.PI * 2);
		if (this.asleep) earTurn = [0.5 * e0, 0];

		// ---- the look: the pointer, or whatever has its eye ----
		const hC = m.h + bend / 2;
		if (!this.gaze && t > this.glanceAt && lookFree > 0.5 && !this.act) {
			// Left to itself it glances about: at the robot, at the butterfly, at nothing.
			const k = this.r();
			const rm = sim.robot.mover;
			this.look(k < 0.4 ? [rm.x, 0.85, rm.z] : k < 0.6 && sim.night < 0.3 ? [sim.fly.x, sim.fly.y, sim.fly.z] : sim.randomSight(m), 0.8 + 1.6 * this.r());
			this.glanceAt = t + 1.6 + 3 * this.r();
		}
		const sight = sim.attend > 0.3 && lookFree > 0 ? sim.pointer : this.gaze;
		if (sight && lookFree > 0) {
			const dx = sight[0] - m.x;
			const dz = sight[2] - m.z;
			const yaw = turnTo(hC, headingOf(dx, dz));
			const w = lookFree * (sight === sim.pointer ? sim.attend : 1);
			hy = lerp(hy, clamp(yaw, -1.45, 1.45), w);
			// (From its head's height over what it stands on, up on the machine too: `raised`.)
			hp = lerp(hp, clamp(Math.atan2(sight[1] - raised(m.level, m.x, m.z) - 0.45, Math.hypot(dx, dz)), -0.5, 0.7), w * 0.8);
			// The ears get there first.
			earTurn = [clamp(yaw, -0.2, 0.8) * w, clamp(-yaw, -0.2, 0.8) * w];
		}
		const sp = this.sp;
		// ---- wind and thunder: ears flatten into a wind, the tail streams down it; a flash makes it duck ----
		// (And the splice's fizz, when it is near it: `Sim.fizzAt`.)
		const zap = bump(t - sim.fizzAt, 0.1, 0.14) * (1 - smooth(1.2, 3, Math.hypot(m.x - PLACES.splice[0], m.z - PLACES.splice[2])));
		const flash = Math.max(bump(t - sim.flashAt, 0.12, 0.12), 0.8 * zap) * (this.asleep ? 0.4 : 1);
		// (The wind where it stands, in fronts, as the grass round it shows: `Sim.windOn`.)
		const wind = sim.windOn(m.x, m.z);
		const W = wind.dir;
		const wf = (W[0] * Math.cos(hC) - W[1] * Math.sin(hC)) * wind.gust;
		const wr = (W[0] * Math.sin(m.h) + W[1] * Math.cos(m.h)) * wind.gust;
		// A hard gust (a fair one's push and up): it squints, lays its ears flat and tucks its tail, its fur ruffled.
		const hard = this.awake ? smooth(0.9, 1.6, wind.push) : 0;
		// (In a storm the gusts lay them flat.)
		earBack += 0.45 * Math.max(0, -wf) + 0.08 * wind.gust * Math.sin(t * 17) + 0.9 * flash + (sim.storm ? 0.6 * wind.gust : 0) + 0.5 * hard;
		fluff += 0.05 * hard * (1 + Math.sin(t * 11));
		hunker += 0.6 * flash * (standing ? 1 : 0);
		// ---- tail: each length lags the body's turn a little more than the one before ----
		const lagT = [0.1, 0.2, 0.32];
		const tailYaw: [number, number, number] = [0, 0, 0];
		const tailUp: [number, number, number] = [0, 0, 0];
		const ph = standing && moving > 0.2 ? this.stepper.phase * Math.PI * 2 : t * Math.PI * 2 * wagHz;
		let prevLag = 0;
		for (let i = 0; i < 3; i++) {
			this.lagH[i] = easeAngle(this.lagH[i], m.h, dt, lagT[i] * (standing ? 1 : 0.3));
			const lag = clamp(turnTo(m.h, this.lagH[i]), -0.9, 0.9);
			const sway = wag * Math.sin(ph * (standing && moving > 0.2 ? 1 : 1) - i * 0.9) * (0.6 + 0.4 * i);
			const blown = standing ? wr * (0.22 + 0.1 * i) + 0.05 * wind.gust * Math.sin(t * 9 - i) : 0;
			tailYaw[i] = sp.ty[i].to(ty[i] + (lag - prevLag) * 1.6 + sway + blown + (i === 2 ? 0.3 * tw * (standing ? 0 : 1) : 0), dt);
			// (A wave runs down it from the hips' bounce, each length later than the one before.)
			tailUp[i] = sp.tu[i].to(tu[i] + (standing ? 0.14 * moving * Math.sin(2 * ph - 0.6 - i * 1.1) - 0.2 * hard : 0) + (i === 2 ? 0.25 * tw : 0), dt);
			prevLag = lag;
		}
		this.hackles0 += clamp((this.hackled ? 1 : 0) - this.hackles0, -dt / HACKLES.fall, dt / HACKLES.rise);
		// ---- the lids: shut asleep; half down against rain; a little down, soft, sitting by the robot ----
		if (this.asleep) shut = 1;
		shut = Math.max(shut, 0.5 * clamp(sim.wx.rain * 2.5), 0.45 * hard);
		const robot = sim.robot.mover;
		if (!standing && !this.act && Math.hypot(robot.x - m.x, robot.z - m.z) < 1.1) shut = Math.max(shut, 0.3);
		const ears = [sp.ear[0].to(earTurn[0], dt), sp.ear[1].to(earTurn[1], dt), sp.ear[2].to(earBack + 0.3 * shut * (curl ? 0 : 0.3), dt), sp.ear[3].to(earBack, dt)];
		const pose: FoxPose = {
			x: m.x,
			z: m.z,
			h: m.h,
			ground: (m.flight ? this.footing.set(this.flightGround(m.flight)) : this.footing.update(feet, dt, m.level)) as [number, number, number, number],
			feet: paws,
			bend: sp.bend.to(bend, dt),
			sit: sp.sit.to(sit, dt),
			lie: sp.lie.to(lie, dt),
			bow: sp.bow.to(bow, dt),
			hunker: sp.hunker.to(hunker, dt),
			rise: this.rise0,
			rear: this.rear0,
			paw,
			bobF: this.bobF,
			bobH: this.bobH,
			roll: this.roll + roll,
			rollH: this.rollH + roll * 0.7,
			headYaw: sp.hy.to(hy, dt),
			headPitch: sp.hp.to(hp, dt),
			headRoll: sp.hr.to(hr, dt),
			neck: sp.neck.to(neck, dt),
			jaw: sp.jaw.to(jaw, dt),
			blink: Math.max(this.blink, shut),
			earL: [ears[0], ears[2]],
			earR: [ears[1], ears[3]],
			tailYaw,
			tailUp,
			fluff: sp.fluff.to(fluff + (HACKLES.fluff - 1) * this.hackles0, dt),
			breath,
			hackles: this.hackles0,
			lift: [this.lift0[0], this.lift0[1]],
		};
		pose.breath += 0.075 * heave;
		if (aim) this.aim = aim;
		this.aimW = ease(this.aimW, aimW, dt, 0.06);
		if (this.aimW > 0.002) {
			// The tail's tip is wanted at a place: the angles that put it there, from where the body really is.
			// (The pull is let go of over a moment, whatever calls the fox away.)
			const b = foxBones(pose, SCRATCH);
			const to = tailTo(b.tailBase, b.hipsH, this.aim);
			for (let i = 0; i < 3; i++) {
				tailUp[i] = lerp(tailUp[i], to.up[i], this.aimW);
				tailYaw[i] = lerp(tailYaw[i], to.yaw[i], this.aimW);
			}
		}
		this.fitBody(pose, dt);
		this.fitTail(pose, dt);
		return pose;
	}
}


// ---------------------------------------------------------------- the places

/**
 * The tail as its solver holds it (`Fox.fitTail`): rig.ts `tailPoints`' seven places and one between each two. Seven
 * balls leave a waist between each two that a shoe or a crate's edge slips into, in the tail as drawn; thirteen
 * leave none worth the name.
 */
function tailFitPoints(p: readonly V3[]): V3[] {
	const out: V3[] = [p[0]];
	for (let i = 1; i < p.length; i++) out.push([(p[i - 1][0] + p[i][0]) / 2, (p[i - 1][1] + p[i][1]) / 2, (p[i - 1][2] + p[i][2]) / 2], p[i]);
	return out;
}
/** The tail's bones, root to tip, in the order rig.ts `tailFrames` gives their frames. */
const TAIL_BONES = [ABONE.foxTail1, ABONE.foxTailA, ABONE.foxTail2, ABONE.foxTailB, ABONE.foxTail3] as const;
/** How many of `tailHull`'s balls each tail bone has (hull.ts `boneBalls`). */
const tailBallCount = (() => {
	let n: number[] | null = null;
	return (): number[] => (n ??= TAIL_BONES.map((b) => boneBalls(b, IDENT, []).length / 4));
})();
/** `tailHull`'s balls from here on are kept out of its own body: those past its root's length and the link after it. */
const tailOwnFrom = () => tailBallCount()[0] + tailBallCount()[1];
/** `tailHull`'s balls from the middle of its second length on (`Fox.tailLies`). */
const tailLiesFrom = () => tailOwnFrom() + Math.floor(tailBallCount()[2] / 2);
/**
 * The tail as drawn, for a tail base, the hips' heading, the tail's angles and its fluff: the balls that hold each of
 * its bones' mesh (hull.ts `boneBalls`, the ones the check measures the drawn tail by), root to tip, their middles
 * and their radii. What its solver keeps out of things (`Fox.fitTail`). `buf` is scratch.
 */
const TAIL_MUL = new Float32Array(16);
function tailHullAt(tb: V3, hH: number, yaw: readonly number[], up: readonly number[], fluff: number, buf: number[]): V3[] {
	const fr = tailFrames(tb, hH, yaw, up);
	buf.length = 0;
	for (let i = 0; i < TAIL_BONES.length; i++) {
		const m = fr[i];
		if (fluff === 1) {
			boneBalls(TAIL_BONES[i], m, buf);
		} else {
			// Scale local Y and Z columns by `fluff` in place into `TAIL_MUL` (zero Float32Array allocation).
			TAIL_MUL[0] = m[0]; TAIL_MUL[1] = m[1]; TAIL_MUL[2] = m[2]; TAIL_MUL[3] = m[3];
			TAIL_MUL[4] = m[4] * fluff; TAIL_MUL[5] = m[5] * fluff; TAIL_MUL[6] = m[6] * fluff; TAIL_MUL[7] = m[7] * fluff;
			TAIL_MUL[8] = m[8] * fluff; TAIL_MUL[9] = m[9] * fluff; TAIL_MUL[10] = m[10] * fluff; TAIL_MUL[11] = m[11] * fluff;
			TAIL_MUL[12] = m[12]; TAIL_MUL[13] = m[13]; TAIL_MUL[14] = m[14]; TAIL_MUL[15] = m[15];
			boneBalls(TAIL_BONES[i], TAIL_MUL, buf);
		}
	}
	const n = buf.length >> 2;
	const at = new Array<V3>(n);
	for (let i = 0, k = 0; i < n; i++, k += 4) at[i] = [buf[k], buf[k + 1], buf[k + 2]];
	return at;
}
export function tailHull(tb: V3, hH: number, yaw: readonly number[], up: readonly number[], fluff: number, buf: number[]): { at: V3[]; radii: number[] } {
	const at = tailHullAt(tb, hH, yaw, up, fluff, buf);
	const n = at.length;
	const radii = new Array<number>(n);
	for (let i = 0, k = 3; i < n; i++, k += 4) radii[i] = buf[k];
	return { at, radii };
}
/**
 * How high over the floor each of `tailFitPoints`' balls keeps its middle (before the fluff): the deepest the brush is
 * drawn below its middle line (rig.ts `TAIL_THICK` by its cross-section's height, `TAIL_SECTION`) anywhere from the
 * ball before it to the ball after it (the first, from the root). Over flat ground two balls that high keep all of the
 * brush between them over it, its thick root of the last length too, which no ball sits on. What the tail keeps over
 * the floor (`Fox.fitTail`).
 */
const TAIL_LOW_RS = (() => {
	const [l1, l2, l3] = FX.tail;
	const k = TAIL_LINK;
	// The brush's pieces along the straight tail: where each starts, how long it is and how thick.
	const pieces: [number, number, (t: number) => number][] = [[0, l1 - k, TAIL_THICK.one], [l1 - k, 2 * k, TAIL_THICK.linkA], [l1 + k, l2 - 2 * k, TAIL_THICK.two], [l1 + l2 - k, 2 * k, TAIL_THICK.linkB], [l1 + l2 + k, l3 - k, TAIL_THICK.three]];
	const deep = (a: number) => {
		const [s0, len, f] = pieces.findLast(([s0]) => a >= s0) ?? pieces[0];
		return TAIL_SECTION.height * f(Math.min(1, (a - s0) / len));
	};
	// (`tailPoints`' seven places along it, and one between each two.)
	const at7 = [(l1 - k) / 2, l1 - k, l1 + k + (l2 - 2 * k) / 2, l1 + l2 - k, l1 + l2 + k + (l3 - k) / 2, l1 + l2 + k + 0.75 * (l3 - k), l1 + l2 + l3];
	const at = at7.flatMap((a, i) => (i ? [(at7[i - 1] + a) / 2, a] : [a]));
	return at.map((a, j) => {
		const lo = j ? at[j - 1] : 0;
		const hi = at[Math.min(j + 1, at.length - 1)];
		let d = 0;
		for (let i = 0; i <= 64; i++) d = Math.max(d, deep(lo + ((hi - lo) * i) / 64));
		return d;
	});
})();

/**
 * A tail's lifts (`up`, rig.ts `tailFrames`) raised so that each of `tailFitPoints`' balls is at least `least(p, j)`
 * high: each of the three (at the root, at the two joints) takes what the balls between it and the next need, and its
 * share of what those beyond need (a third at the root, half at the first joint), so the bend is spread up the chain
 * and not one kink at the last joint. Never lowered; within the lifts' limit.
 */
function liftTail(tb: V3, hH: number, yaw: readonly number[], up: readonly number[], least: (p: V3, j: number) => number): [number, number, number] {
	const u: [number, number, number] = [up[0], up[1], up[2]];
	// (Each lift's first ball: `tailFitPoints` puts the joints at 2 and 6.)
	const FROM = [0, 3, 7];
	for (let pass = 0; pass < 3; pass++) {
		let moved = false;
		for (let k = 0; k < 3; k++) {
			const pts = tailFitPoints(tailPoints(tb, hH, yaw, u));
			const piv = k === 0 ? tb : pts[k === 1 ? 2 : 6];
			let need = 0;
			for (let j = FROM[k]; j < pts.length; j++) {
				const q = pts[j];
				const want = least(q, j);
				if (q[1] >= want) continue;
				const hd = Math.hypot(q[0] - piv[0], q[2] - piv[2]);
				const dist = Math.hypot(hd, q[1] - piv[1]);
				if (dist < 1e-4) continue;
				const d = Math.asin(clamp((want - piv[1]) / dist, -1, 1)) - Math.atan2(q[1] - piv[1], hd);
				need = Math.max(need, k < 2 && j >= FROM[k + 1] ? d / (3 - k) : d);
			}
			const d = Math.min(need, 1.45 - u[k]);
			if (d > 1e-4) {
				u[k] += d;
				moved = true;
			}
		}
		if (!moved) break;
	}
	return u;
}

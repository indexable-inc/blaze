/**
 * The robot actor: acts (`ROBOT_ACTS`), quiet spells (`SPELL`, `CRUMB`), posing (`makePose`), arm collision solver
 * (`giveWay`), and thorn grip geometry. Scene routines live in `robot-scenes.ts`.
 */
import { Math } from './dmath';
import { type M4, type V3, chain, clamp, lerp, lerp3, mul, rng, rotX, rotY, rotZ, smooth, sub, translate, xform } from './math';
import { type Disc, type P2, clear, dirOf, headingOf, pathLength, solidDist, turnTo } from './nav';
import { ABONE, type Arm, FX, POLE, RB, type Reach, type RobotPose, armAngles, armPlaces, elbowAt, foxBones, robotArm, robotBody, robotBones, robotHead } from './rig';
import { Spring, Stepper, WADDLE, ease } from './gait';
import { THORN, VISITOR } from './foxacts';
import { TRUST, birdAbout, birdFid, robotVisitClear, robotVisitFlight } from './birds';
import { WHO_HULL, boneBalls } from './hull';
import { WORKS_ACTS, worksArms, worksBeat, worksCarry, worksDue, worksHeld, worksSoft } from './projects';
import { inWater } from './water';
import { ARM_BALLS, ARM_RS, type Around, BARREL_R, type Ball, Give, HEAD_AT, HEAD_HALF, HEAD_RS, SELF_GAP, armClear, armRoom, barrelDist, pushOut, selfPush, solidDist3, toLocal } from './body';
import { hidesFire } from './place';
import { DESK_YAW, FLOOR, PLACES, SCREEN, STOVE, type Solid, drawnGroundAt, onDesk } from './world';
import {
	ARM_BACK_STEP,
	ARM_EASE,
	ARM_EASE_MOST,
	ARM_KEEP,
	ARM_KETTLE,
	ARM_LIFT_AHEAD,
	ARM_LIFT_AFTER,
	ARM_LIFT_OFF,
	ARMS_OUT,
	CARRY,
	DT,
	FOX_BALL,
	FOX_BY,
	GRIP,
	HAND_FROM,
	HAND_ON,
	IDENT,
	KETTLE_GRIP,
	KEY_BALL,
	KNOB,
	LEADS,
	OFF_KETTLE,
	ON_FOX,
	PAT_ARC,
	PEER_HANDS,
	PET_HAND,
	PLANT_REACH,
	ROBOT_ACTS,
	type Rehearsed,
	type Run,
	S,
	SCRATCH,
	SPOTS,
	STEP_TURN_MOST,
	SWEEP_ROOM,
	type SceneName,
	type Spot,
	THORN_ARMS_AHEAD,
	THORN_ARMS_OUT,
	THORN_BOW,
	THORN_CLEAR,
	THORN_GRIP,
	THORN_HANDS,
	THORN_LEG,
	THORN_OFF,
	THORN_PAD,
	THORN_PAW,
	THORN_REACH,
	THORN_RIM,
	THORN_SIDE,
	THORN_SQUAT,
	THORN_UNDER,
	THORN_WAY,
	THORN_WORK,
	THORN_WORK_POLE,
	TOUCH_BACK,
	TOUCH_DROP,
	TOUCH_PRESS,
	TOUCH_STEP,
	TOUCH_WAY,
	arm,
	armGivesTo,
	bump,
	clearOfBarrel,
	eyeSideRight,
	handSide,
	mixArm,
	reach,
	seenTurned,
	showTwist,
	span,
} from './sim-types';
import { Footing, Walker, landing, raised } from './locomotion';
import { robotErrand, robotNightPart, robotRainStart, robotReturnKettle, robotScenePart, robotShelterPart, robotStormPart, robotStoryPart } from './robot-scenes';
import type { Sim } from './sim';

export { ROBOT_ACTS, handSide, seenTurned };

/** The robot's arm poses, as places in its body's frame */

/**
 * A laying arm's pieces as drawn that keep out of the fox (`Robot.giveWay`): hull.ts `boneBalls` of its upper arm and of
 * its forearm short of the hand (`HAND_FROM`: the hand's lie on the coat, `onFur`), as [bone (0 upper, 1 fore), x, y, z, r,
 * how far off it keeps] in the bone's frame.
 */
const ARM_KEPT: { balls: number[][] | null } = { balls: null };
function armKept(): readonly number[][] {
	if (!ARM_KEPT.balls) {
		const out: number[][] = [];
		const up = boneBalls(ABONE.robotArmR, IDENT, []);
		for (let o = 0; o < up.length; o += 4) out.push([0, up[o], up[o + 1], up[o + 2], up[o + 3], ARM_KEEP]);
		const fo = boneBalls(ABONE.robotForeR, IDENT, []);
		for (let o = 0; o < fo.length; o += 4) if (-fo[o + 1] < HAND_FROM) out.push([1, fo[o], fo[o + 1], fo[o + 2], fo[o + 3], ARM_KEEP]);
		ARM_KEPT.balls = out;
	}
	return ARM_KEPT.balls;
}
/** The way out a laying arm's piece has from the fox (`Hull.room`'s `out`), written by `Robot.giveWay`. */
const ARM_WAY = new Float64Array(4);
const HAND_DRAWN: { balls: (readonly [number, number])[] | null } = { balls: null };
/**
 * The hand as drawn (hull.ts `boneBalls` of the forearm, past `HAND_FROM`): each ball's distance down the forearm
 * from the elbow, and its radius. (On the forearm's line: the mesh's balls are within a centimetre of it.)
 */
function handDrawn(): readonly (readonly [number, number])[] {
	if (!HAND_DRAWN.balls) {
		const b = boneBalls(ABONE.robotForeR, IDENT, []);
		const out: (readonly [number, number])[] = [];
		for (let o = 0; o < b.length; o += 4) if (-b[o + 1] >= HAND_FROM) out.push([-b[o + 1], b[o + 3]]);
		HAND_DRAWN.balls = out;
	}
	return HAND_DRAWN.balls;
}
/**
 * Of the ways one arm is written by its angles (`armAngles`' own; its twin, the pitch and the twist on a half turn and
 * the spread over its quarter turn; either on whole turns), the one nearest `like`: the same arm, the same hand.
 */
function armNear(a: readonly number[], like: readonly number[]): number[] {
	const at = (v: number, to: number) => to + Math.atan2(Math.sin(v - to), Math.cos(v - to));
	const one = [at(a[0], like[0]), at(a[1], like[1]), a[2], at(a[3], like[3])];
	const two = [at(a[0] + Math.PI, like[0]), at(Math.PI - a[1], like[1]), a[2], at(a[3] + Math.PI, like[3])];
	const far = (b: readonly number[]) => Math.abs(b[0] - like[0]) + Math.abs(b[1] - like[1]) + Math.abs(b[3] - like[3]);
	return far(two) < far(one) ? two : one;
}
/**
 * An arm's solver (`Give`) eased toward its pose by its places, not by its angles: the elbow and the hand go a share of
 * the straight way to the pose's (`ARM_EASE`), the arm's lengths kept, and are written as the angles nearest the ones
 * it had (`armNear`). By its angles, an arm near its spread's quarter turn (the upper arm out level at its side, a hand
 * bowed to a paw), where the pitch and the twist turn about one line, swung the long way round: the pose's angles there
 * go two radians for a centimetre of hand, the solver's went after them a tenth of a radian a step through arms that
 * are neither, and the thorn's holding hand went 0.28 m off at the bow for a third of a second (hero-reach-check).
 */
const armToward =
	(side: number) =>
	(from: readonly number[], to: readonly number[]): number[] => {
		const of = (a: readonly number[]) => {
			const r = robotArm(IDENT, side, { pitch: a[0], spread: a[1], bend: a[2], twist: a[3] });
			return { hand: r.hand, elbow: [r.fore[12], r.fore[13], r.fore[14]] as V3 };
		};
		const a = of(from);
		const b = of(to);
		const far = Math.max(Math.hypot(b.elbow[0] - a.elbow[0], b.elbow[1] - a.elbow[1], b.elbow[2] - a.elbow[2]), Math.hypot(b.hand[0] - a.hand[0], b.hand[1] - a.hand[1], b.hand[2] - a.hand[2]));
		if (far < 1e-6) return armNear(to, from);
		const k = Math.min(ARM_EASE, ARM_EASE_MOST / far);
		const sh: V3 = [RB.shoulder[0], RB.shoulder[1], side * RB.shoulder[2]];
		const on = (from: V3, p: V3, len: number): V3 => {
			const v = sub(p, from);
			const l = Math.hypot(v[0], v[1], v[2]) || 1;
			return [from[0] + (v[0] * len) / l, from[1] + (v[1] * len) / l, from[2] + (v[2] * len) / l];
		};
		const elbow = on(sh, lerp3(a.elbow, b.elbow, k), RB.upper);
		const hand = on(elbow, lerp3(a.hand, b.hand, k), RB.fore);
		const w = armAngles(side, { hand, elbow }, { pitch: from[0], spread: from[1], bend: from[2], twist: from[3] });
		return armNear([w.pitch, w.spread, w.bend, w.twist], from);
	};
/** The left arm's and the right's `armToward`, handed to their `Give.fit` each step (a Give keeps no function: state.ts). */
const ARM_TOWARD = [armToward(-1), armToward(1)] as const;


/**
 * The robot's arm poses, as places in its body's frame (forward, up from the barrel's foot, out to the right), for
 * the right arm. Its head is as wide as its shoulders and stands on them, and its arms are short: a hand cannot get
 * over its head, so an arm that goes up goes up and OUT, clear of the head's side and its ear, where it shows from
 * any side. (body.ts `armClear` keeps every pose and every way from one to another out of the body besides; these
 * are written to be clear as they stand.)
 */
const ARM_HANG = arm(0.06, 0.1, 0.3);
/** Both hands on the key tops before it, elbows out (with the typing lean). */
const ARM_KEYS = reach(0.37, 0.5, 0.19);
/** How far round from facing its keys (radians) its hands start down off them, and are down. */
const DESK_TURN = [0.5, 0.9] as const;
/**
 * What it types, as a typist types: words of two to nine keys at six to eight a second, the hands mostly taking
 * turns; a short pause at each space, a longer one at each line's end (after its Enter), and now and then a
 * hesitation mid-word. Laid once, from its own seed, for `TYPE_LOOP` seconds, which then come round again: each
 * hand's keys as the instants it lands on them (`at`), each with the time its hand is up before it (`up`) and
 * whether it is the line's Enter (`enter`).
 */
const TYPE_LOOP = 240;
const TYPED = (() => {
	const r = rng(0x7e9);
	const keys = [
		{ at: [] as number[], up: [] as number[], enter: [] as boolean[] },
		{ at: [] as number[], up: [] as number[], enter: [] as boolean[] },
	];
	const press = (hand: number, at: number, enter = false) => {
		const k = keys[hand];
		const last = k.at.length ? k.at[k.at.length - 1] : -1;
		k.at.push(at);
		k.up.push(Math.min(0.13, at - last - 0.01));
		k.enter.push(enter);
	};
	let t = 0.4;
	let hand = 0;
	while (t < TYPE_LOOP - 2) {
		const words = 4 + Math.floor(r() * 5);
		for (let w = 0; w < words; w++) {
			const len = 2 + Math.floor(r() * 8);
			for (let k = 0; k < len; k++) {
				if (r() < 0.65) hand = 1 - hand;
				press(hand, t);
				t += r.in(0.12, 0.17) + (r() < 0.04 ? r.in(0.35, 0.8) : 0);
			}
			// The space (a thumb), then the word's pause.
			press(r() < 0.7 ? 1 : 0, t);
			t += r.in(0.2, 0.32);
		}
		// Enter, with the right little finger; then the line's pause.
		press(1, t, true);
		t += r.in(0.7, 1.2);
	}
	return keys;
})();
/**
 * The key a hand of the robot's typing is going for at second `t`: `id` (one per key, round after round), `land`
 * (the second it lands) and `lift` (how far the hand is up off the keys now: `sin²` over the time it is up, 0 as
 * it lands); null between keys. The hands' taps (`tapAt`) and the keys' sounds (`key` events) are both this.
 */
function typedKey(hand: number, t: number): { id: number; land: number; lift: number; enter: boolean } | null {
	const round = Math.floor(t / TYPE_LOOP);
	const u = t - round * TYPE_LOOP;
	const { at, up, enter } = TYPED[hand];
	let lo = 0;
	let hi = at.length;
	while (lo < hi) {
		const mid = (lo + hi) >> 1;
		if (at[mid] < u) lo = mid + 1;
		else hi = mid;
	}
	if (lo === at.length || at[lo] - u > up[lo]) return null;
	return { id: round * at.length + lo, land: t + (at[lo] - u), lift: Math.sin((Math.PI * (u - at[lo] + up[lo])) / up[lo]) ** 2, enter: enter[lo] };
}
/** Hands come up before the chest: startled, or in wonder. */
const ARM_UP = reach(0.36, 0.58, 0.34);
/** Its arms brought up and in to its chest for a turn on the spot (`Robot.turnClear`), over `dur` seconds: `reach` where the hands are. */
const ARMS_IN = { reach: reach(0.2, 0.68, 0.22), dur: 0.35, down: 0.6, settle: 0.01, most: 0.8 } as const;
/** Thrown up and out to its side, palm to what startled it (the hand on the eye's side; the other clutches at its chest). */
const ARM_FLINCH = reach(0.3, 0.7, 0.54);
/** How far round from the eye (radians) a robot with both hands up may stand: its barrel's turn (`show`, 0.7) brings it the rest of the way to where both hands are clear of its head. */
const TURN_TO_SHOW = 0.75;
/** Up and out, a V: the cheer. And wider and a little back: the stretch. */
const ARM_V = reach(0.04, 0.87, 0.62);
const ARM_Y = reach(-0.03, 0.8, 0.71);
/** A hand lifted off the keys, out to the side where it shows past the head from behind: over the last key. */
const ARM_OVER = reach(0.3, 0.76, 0.56);
/** Stretched up to the glass of a gauge, out past the head's side. */
const ARM_GLASS = reach(0.21, 0.83, 0.6);
/** A hand under the face plate's front edge: thinking. */
const ARM_CHIN = reach(0.33, 0.6, 0.15, [0.2, -1, 0.8]);
/**
 * A hand at the side of its head, the elbow out: thinking with its back to the eye, where a hand under the face plate
 * is hidden by the head whichever hand it is (`think`, by `BACK_TO_EYE`).
 */
const ARM_TEMPLE = reach(0.2, 0.74, 0.46, [0, -0.6, 1]);
/** How far round from the eye (radians) the robot faces where an act before its face goes to its head's side instead: from turned away to its back squarely to the eye. */
const BACK_TO_EYE = [2, 2.7] as const;
/** A hand flat at the brow's side, as high as it goes: shading its eyes. */
const ARM_BROW = reach(0.28, 0.8, 0.5, [0, -0.6, 1]);
/** A hand out before it, palm up: is it raining? */
const ARM_PALM = reach(0.43, 0.5, 0.35);
/**
 * Every act of the robot's (`Robot.makePose`'s cases), how long it is usually played, and which hands act in it and
 * so must show from the eye: `lead` the one on the eye's side (`Robot.leadR`), `right` the right one always, `both`,
 * or `none` (hands on the keys or at its sides); and `spot`, for an act only ever played at one place (`SPOTS`), facing
 * as it is there. scripts/hero-nav-check.ts plays each after each (the arms against the robot's own body in every
 * blend), and each with acting hands at eight facings, or at its spot: an acting hand must not be behind its head or
 * barrel from the eye. `turned`, for an act a scene places (`Sim.sceneSpot`, `Robot.comfortPart`): the turns from
 * facing the eye, in degrees the way its heading turns, at which it is ever played (`seenTurned`); the check plays it
 * at the facings in them.
 */
/**
 * A quiet spell (`Robot.spellPart`): at least `gap` seconds after the last, then `odds` a chance each time
 * `Sim.direct` asks (twice a second); held `hold` seconds (a range), settled into and out of over `settle`; the head a
 * little down. Begun only with the fox `clear` metres off and not after a bird; called
 * off, as gently, if it comes within `stay` or goes after one.
 */
/**
 * A quiet spell planned whole as it begins (`Sim.robotSpell`): settled at `from`, moving again from `to`, done at
 * `end`; for `palm`, the perch on its hand where the crumb is, this step (`Sim.palmOut`).
 */
/**
 * A quiet spell under way (`Robot.spellPart`). `plan` (a palm): where `Robot.palmAt` planned the crumb, and the second
 * it planned the tit could come to it (hero-palm-check `--why` sets it beside `perch`, the palm as it is).
 */
export type RobotSpell = { kind: 'still' | 'palm'; from: number; to: number; end: number; perch: { at: V3; up: V3 } | null; plan: PalmPlan | null };
/** Where `Robot.palmAt` planned the crumb (`at`) and the second the tit could come to it there (`tit`). */
export type PalmPlan = { at: V3; tit: number };
/** A quiet spell wanted (`Robot.spellWanted`), as `Robot.spellPart` takes it. */
export type SpellWant = { kind: 'still' | 'palm'; dur: number; to: { x: number; z: number } | null; plan: PalmPlan | null };
/**
 * The seconds a visit to the palm needs after its flight, before the robot moves again: `TRUST.margin`, the pecks and
 * the crumb taken (`Sim.stepTrust` refuses one with less: `late`).
 */
export const PALM_AFTER = TRUST.margin + TRUST.pecks + 0.6;
/** How often `Sim.stepTrust` asks whether a bird may come now (seconds): a way that opens is seen up to this late. */
export const TRUST_ASK = 0.5;
/** How far across from the hand's middle `Hull.perch` looks for the top of the hand (the mitten's mesh is coarse). */
export const CRUMB_REACH = 0.04;
export const SPELL = { gap: 600, odds: 0.01, hold: [9, 15], settle: 1.2, clear: 1.5, stay: 0.8 } as const;
/**
 * The crumb held out for a bird (`Robot.spellPart` kind `palm`, the act `crumb`), where it stands (a step back from
 * the desk if it is within `desk` metres of it), or, if the tit's way down to it is not clear there, at the nearest
 * open spot within `near[0]` metres of that (on a `near[1]` grid) from which it is: the lead hand out before it at
 * `hand` (its body's frame, as for the right arm: forward, up, out), the elbow toward `pole`, raised over `out`
 * seconds and lowered over `lower`, slowly; held `hold` seconds in all (a range, longer if the tit would come later:
 * its flight down and its pecks take `come`); the head turned to it and tipped `tilt`; the palm (the cup the crumb
 * lies in, actors.ts) rolled `roll` radians in toward it. Held out only when the grey tit could come
 * (`Robot.palmAt`): the fox asleep, roaming or `fox` metres past the tit's flight distance at ease, and, at some
 * second once the robot has walked there and settled with it out, the tit about (sat, not off on its daily trip,
 * which a visit then gives up) and its way down clear to about where the crumb will be, with `arm` metres' room
 * round it and the arm's middle (`reach`, as measured: out from the robot's middle, its bearing off the robot's
 * heading with the right hand leading and the barrel not turned, the hand being out to its side (the left's the other
 * way: the hand on the eye's side leads, `eyeSideRight`; and the barrel's turn toward the eye, `showTwist`, added),
 * and up, the robot having turned to face the tit's perch). Such
 * moments are few (a few an hour, and only short ones), so it is held out in every one from `first` seconds in
 * (the opening story first) and `SPELL.gap` past the last crumb the tit took (not past a still spell, a walk to
 * hold one out that was cut short, nor a crumb it did not come to, the fox come near or the tit gone: `retry`
 * seconds after that, at the next chance): rare enough, seen early, and the tit comes.
 */
export const CRUMB: { hand: V3; pole: V3; out: number; lower: number; hold: readonly [number, number]; desk: number; tilt: number; roll: number; fox: number; come: number; first: number; retry: number; reach: readonly [number, number, number]; arm: number; near: readonly [number, number] } = {
	hand: [0.38, 0.5, 0.5],
	pole: [-0.3, -1, 0.4],
	out: 1.6,
	lower: 1.8,
	hold: [12, 17],
	desk: 1.5,
	tilt: 0.16,
	roll: 0.35,
	fox: 0.7,
	come: 4,
	reach: [0.64, -0.91, 0.77],
	arm: 0.1,
	near: [3.5, 0.5],
	first: 180,
	retry: 20,
};
/**
 * Why a bird that may come to the robot in a quiet spell did not, the last time it was asked (`Sim.stepTrust`): the
 * fox awake within its flight distance or after a bird, no perch on the hand as drawn, its way down not clear
 * (birds.ts `robotVisitFlight`), too little of the spell left, its wings not clear of the robot or the threats
 * about (`robotVisitClear`); or it came and was put up (`flushed`: the robot moved, the fox came near or after a bird).
 */
export type TrustNo = 'fox' | 'perch' | 'way' | 'late' | 'wings' | 'flushed';
/**
 * Why no crumb is held out now, unasked (`Robot.palmNo`, in `Robot.spellWanted`'s order): `busy` (a spell under way or
 * on its way, the robot held, in a scene or down, a scene of the day), `night`, `rain`, `fox` (stalking, or no spot
 * within `CRUMB.near` clear of it, `Robot.palmAt`), `late` (no time for the shortest before the gathering), `gap`
 * (before `CRUMB.first`, within `SPELL.gap` of the last crumb, or `CRUMB.retry` of any spell), `tit` (not about at any
 * second the crumb could be out from a spot clear of the fox), `way` (about, but its way down clear to no such spot).
 */
export type PalmNo = 'busy' | 'night' | 'rain' | 'fox' | 'late' | 'gap' | 'tit' | 'way';

export class Robot extends Walker {
	/** Powered down: squatting on its feet, eyes low. */
	down = false;
	pose: RobotPose;
	/** How bright its eyes are: 1 awake. */
	eyes = 1;
	/** What its hands are doing at the keys: 0 away, 1 typing. */
	typing = 0;
	/** A key went down just now (0..1, fading): the screen answers. */
	struck = 0;
	/** Its works: round the parts laid out and wide of the standing feeder (projects.ts `worksSoft`). */
	override soft(): Disc[] {
		return worksSoft(this.sim);
	}
	private sp = {
		lean: new Spring(0, 2.6, 0.6),
		squat: new Spring(0, 1.3, 0.85),
		twist: new Spring(0, 2.5, 0.75),
		hy: new Spring(0, 2.6, 0.72),
		hp: new Spring(0, 2.8, 0.7),
		hr: new Spring(0, 2.6, 0.6),
		/** The arms' places: the left hand, the left elbow, the right hand, the right elbow, three numbers each. */
		a: Array.from({ length: 12 }, () => new Spring(0, 1.7, 0.68)),
		aer0: new Spring(0, 2.3, 0.16),
		aer1: new Spring(0, 2.0, 0.16),
		hop: new Spring(0, 3.2, 0.4),
	};
	private sway = 0;
	private roll = 0;
	private bob = 0;
	/** The act its one-handed pose was last chosen for, and whether the right hand does it. */
	private actWas = '';
	leadR = true;
	private prevV = 0;
	/** How long it has been at the thorn's acts (pawTake to pawLet), over 0.8 s: how far into their pose it may go. */
	private tended = 0;
	/** Where its hand is held down to the fox (act `handLow`), fixed as the act begins (`start`, the act's first moment). */
	private lowHand: { start: number; p: V3 } | null = null;
	private acc = 0;
	private key = 0;
	/** For the ear (SOUND lane): the last key each hand was told to land on (`typedKey`'s `id`). */
	private beatWas = [-1, -1];
	private prevHp = 0;
	/** In this rain it has gone to stand in the dry (it does not always). */
	sheltering = false;
	private wasDown = [true, true];
	/**
	 * The kettle in its right hand by the bail (the tail fire): where the kettle is now (world.ts `BONE.kettle`, the
	 * kettle moved from where it stands on the stove), and its turn about the up axis and its tip toward the spout.
	 */
	holding = false;
	kettle: M4 | null = null;
	private kettleYaw = 0;
	private kettleTilt = 0;
	/** How hard it pours (0..1): the water story.ts draws from the spout. */
	pouring = 0;
	/** The crumb on its palm (`palmOut`): where it lies, as drawn (world.ts `BONE.crumb`), or null. */
	crumb: M4 | null = null;
	/** How far into a quiet spell it is (0..1, eased): its breath and the sway of its weight slow and shrink with it. */
	private stillK = 0;
	/**
	 * How far its idle breath and sway have fallen behind the Sim's clock: they keep `t - calmLag`, slower in a quiet
	 * spell, so their phase never jumps; out of one, the Sim's own time, as before there were spells.
	 */
	private calmLag = 0;
	/** When its last quiet spell began. */
	private spellLast = Number.NEGATIVE_INFINITY;
	/** Which quiet spell it is walking or turning to (`spellPart`), if one: `Sim.direct` starts nothing then either. */
	spellComing: 'still' | 'palm' | null = null;
	/**
	 * When the last crumb the tit took was held out: the next is `SPELL.gap` after it (`spellWanted`, `spellOver`).
	 * One it did not come to (the fox came near, the tit went off on its way, its way down shut) is not spent: the
	 * crumb is tried again at the next chance from `CRUMB.retry` seconds after it was put away (`palmTried`).
	 */
	private palmLast = Number.NEGATIVE_INFINITY;
	/** When the last crumb the tit did not take was put away (`spellOver`). */
	private palmTried = Number.NEGATIVE_INFINITY;
	/** The hand a scene's touch is made with: its right if the fox is on its right (`foxRight`), chosen as it turns to it. */
	leadFox: boolean | null = null;
	/**
	 * The hand `turnFor` is turning it to lay on the fox (1 its right; -1, none): not carried up before its chest
	 * (`CARRY`) while it turns, so that the carry has eased off by the act's first frame and the hand starts where the
	 * act asks it, not up at its chest (comfort's hand started 40 cm off the fox's back, eased down over its first
	 * half second).
	 */
	laysNext = -1;
	/** Which of `THORN_LEG` its holding hand has the sore leg at (`thornHold`): kept while it does. */
	thornAt = 0;
	thornOff = 0;
	readonly foxBuf: M4[] = [];
	private readonly boneBuf: M4[] = [];

	constructor(sim: Sim, at: Spot) {
		super(sim, { r: RB.radius, top: 0.62, accel: 0.9, decel: 1.3, omega: 2.3, alpha: 9 }, at, RB.feet, 11);
		// Let every spring come to rest in the pose it starts in.
		this.pose = this.makePose(DT);
		for (let i = 0; i < 120; i++) this.pose = this.makePose(DT);
	}
	other(): Walker {
		return this.sim.fox;
	}
	get awake() {
		return !this.down;
	}

	*rise(): Run {
		if (!this.down) return;
		yield* this.play('powerUp', 2.3);
		this.down = false;
	}

	*life(): Run {
		const sim = this.sim;
		for (;;) {
			// (Called away with the kettle in its hand, even by the story: it goes back on the stove first.)
			if (this.holding) {
				yield* this.returnKettle();
				yield;
				continue;
			}
			// (So with a part of what it builds: it takes it to its place and lays it down, projects.ts. Back here, no beat
			// of it is under way: one the story or a scene cut short is over.)
			sim.works.busy = false;
			if (sim.works.held >= 0) {
				yield* worksCarry(this);
				yield;
				continue;
			}
			if (sim.story.phase !== 'none' && !sim.story.robotDone) {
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
			yield* this.rise();
			if (sim.raining && this.sheltering) {
				yield* this.shelterPart();
				yield;
				continue;
			}
			// A beat of what it builds, when one is due and the day has room for it (projects.ts).
			const work = worksBeat(this);
			if (work) {
				yield* work;
				yield;
				continue;
			}
			const left = sim.untilGather;
			const here = Math.hypot(this.mover.x - SPOTS.terminal.x, this.mover.z - SPOTS.terminal.z) < 0.1;
			// Away from the terminal it goes back to it; at it, it works, and once in a while goes to see to something.
			// (The kettle is two steps away, and on the way back from the firebox of a morning; the rest want time.)
			const pick = this.r();
			const near = this.last === '' && left > (here ? 10 : 14) && pick < (here ? 0.35 : 0.55);
			if (!sim.raining && (near || (here && left > 17 && pick < 0.6))) {
				const which = near ? 'kettle' : this.r.pick(['gauge', 'puddle', 'gauge', 'edge'] as const);
				this.last = which;
				yield* this.errand(which);
				yield;
				continue;
			}
			if (here) this.last = '';
			if (sim.mirror && hidesFire(SPOTS.terminal.x, SPOTS.terminal.z, RB.radius, this.tall)) {
				// At the keys it would stand in the fire's image in the pool: while the fire burns over standing
				// water it keeps a step back from the desk and watches it, and the work waits.
				const b = SPOTS.back;
				const door = PLACES.door;
				if (Math.hypot(this.mover.x - b.x, this.mover.z - b.z) > 0.1 && this.open(b)) yield* this.goTo(b.x, b.z, headingOf(door[0] - b.x, door[2] - b.z) - 0.55, 0.5);
				if (!this.gaze) this.look(this.r() < 0.7 ? [door[0], door[1], door[2] + 0.5] : [sim.fox.mover.x, 0.4, sim.fox.mover.z], 2 + this.r());
				yield* this.idle(1.5 + this.r());
				continue;
			}
			if (!here) {
				if (!this.open(SPOTS.terminal) || !(yield* this.goTo(SPOTS.terminal.x, SPOTS.terminal.z, SPOTS.terminal.face, 0.52))) {
					// The way to the desk is shut for now: look about, and try again.
					yield* this.idle(1.2 + this.r());
					continue;
				}
			}
			yield* this.typeFor(Math.min(Math.max(left - 0.5, 1.5), 5 + 7 * this.r()), () => !this.calm);
			yield;
		}
	}
	/** No part in a fire story is waiting for it. */
	get calm() {
		return this.sim.story.phase === 'none' || this.sim.story.robotDone;
	}

	/** Works at the keys for `sec` seconds: lines typed in bursts, a look at the screen, a think. */
	*typeFor(sec: number, stop: () => boolean): Run {
		const until = this.sim.time + sec;
		this.count('type');
		while (this.sim.time < until && !stop()) {
			const bird = this.sim.birdSight();
			if (bird) {
				// A bird goes up off the wire: it stops and watches it go.
				this.hold('read');
				this.look(bird, 0.4);
				yield;
				continue;
			}
			const k = this.r();
			if (k < 0.62) {
				this.hold('type');
				yield* this.wait(1.1 + 1.6 * this.r());
				yield* this.play('enter', 0.5);
				this.sim.newLine();
				this.hold('read');
				yield* this.wait(0.5 + 0.7 * this.r());
			} else if (k < 0.74) yield* this.play('think', 1.6 + this.r());
			else if (k < 0.94) yield* this.glance();
			else {
				this.hold('read');
				yield* this.wait(0.8 + this.r());
			}
		}
		this.rest();
	}
	/**
	 * A pause at the keys: the hands rest, the head comes round to something (the fox, whoever watches, the fire if
	 * it burns, the kettle; the pointer if it is about), tips to one side, and goes back to the screen. Its back is
	 * part turned to the eye as it types, so this is when its face shows.
	 */
	*glance(): Run {
		const sim = this.sim;
		const m = this.mover;
		const f = sim.fox.mover;
		const door = PLACES.door;
		const k = this.r();
		const at: V3 = sim.attend > 0.3 ? sim.pointer : k < 0.42 ? [f.x, 0.35, f.z] : k < 0.72 ? [m.x + 3 + this.r(), 0.9, m.z + 1 + 2 * this.r()] : k < 0.87 && sim.fireLit ? [door[0], door[1], door[2] + 0.5] : [STOVE[0], 0.8, STOVE[2]];
		const sec = 1.5 + 0.9 * this.r();
		this.tilt = this.r() < 0.5 ? 1 : -1;
		this.look(at, sec - 0.35);
		yield* this.play('glance', sec);
	}
	private tilt = 1;
	/**
	 * Keeps still while the fox is at bird `i` (`Sim.birdHold`): where it stands, the hands at rest, the head on the
	 * fox now and then, and round to the bird, tipped, the moment it stirs (`Sim.birdStirAt`).
	 */
	*watchBird(i: 0 | 1): Run {
		const sim = this.sim;
		this.rest();
		this.count('watchBird');
		let seen = sim.birdStirAt;
		while (sim.time < sim.birdHold) {
			if (sim.birdStirAt !== seen) {
				seen = sim.birdStirAt;
				this.tilt = this.r() < 0.5 ? 1 : -1;
				this.look(sim.birdHead(i), 1.8 + 0.6 * this.r());
			} else if (!this.gaze && this.r() < 0.02) {
				const f = sim.fox.mover;
				this.look([f.x, raised(f.level, f.x, f.z) + 0.4, f.z], 1.2 + this.r());
			}
			yield;
		}
	}
	/**
	 * A quiet spell now? (`Sim.direct` asks twice a second, as for a scene.) `still`: it holds still where it stands;
	 * `palm`: it holds a crumb out on its palm for a bird (`CRUMB`), there or a few steps off (`palmAt`). Rare (`SPELL`), by day
	 * and dry, the robot free, the fox well off and not after a bird, and time for the shortest before the story's
	 * gathering (the chance is not spent on a moment too late); the crumb only when the grey tit could come
	 * (`palmAt`), and then likely. One asked for (`still@second`, `palm@second`) at the first moment it may. Its
	 * length is chosen now, and the whole of it ends before the gathering (cut short to fit).
	 */
	spellWanted(palmOnly = false): SpellWant | null {
		const sim = this.sim;
		const asked = sim.spellAsked && sim.spellAsked.at <= sim.time ? sim.spellAsked.kind : null;
		if (this.spellNo(0)) return null;
		// (The seconds a spell may last and be over 3 s before the gathering. A still spell is where it stands, so not
		// with the fox within `SPELL.clear`; the crumb's spot is chosen clear of the fox, `palmAt`.)
		const left = sim.untilGather - 3;
		const fits = { still: left >= SPELL.hold[0] && !this.spellNo(SPELL.clear), palm: left >= CRUMB.hold[0] };
		if (asked ? !fits[asked] : !fits.still && !fits.palm) return null;
		// (The crumb only when the tit could come to it, `palmAt`: one asked for waits till then. One not asked for
		// as `palmGap` lets it.)
		const palmMay = asked ? asked === 'palm' : !this.palmGap();
		const spot = fits.palm && palmMay ? this.palmAt(left) : null;
		const palm = typeof spot === 'object' ? spot : null;
		// (`palmOnly`: the crumb or nothing, and no draw spent on a still spell, `Sim.direct` asking while a beat of the
		// works is due.)
		if (palmOnly && !palm) return null;
		let kind: 'still' | 'palm' | null = palmOnly ? 'palm' : asked;
		if (!kind) {
			// (The moments the tit could come are few, so in each the crumb is held out. Else a still spell, past the
			// gap after any: its own draws, `Sim.spellR`, so asking twice a second leaves the robot's other chances as
			// they were.)
			if (palm) kind = 'palm';
			else if (sim.time - this.spellLast < SPELL.gap) return null;
			else if (fits.still && sim.spellR() < SPELL.odds) kind = 'still';
			else return null;
		} else if (kind === 'palm' && !palm) return null;
		const [lo, hi] = kind === 'palm' ? CRUMB.hold : SPELL.hold;
		const walk = kind === 'palm' && palm ? palm.walk : 0;
		// (A crumb held till the tit could have come, at least.)
		const dur = Math.min(Math.max(lo + (hi - lo) * sim.spellR(), kind === 'palm' && palm ? palm.hold : 0), left - walk);
		return { kind, dur, to: kind === 'palm' && palm && palm.walk > 0 ? palm.to : null, plan: kind === 'palm' && palm ? palm.plan : null };
	}
	/** The crumb not yet, unasked: before `CRUMB.first` seconds in, within `SPELL.gap` of the last crumb the tit took (a still spell does not put it off), or within `CRUMB.retry` of any spell's start (a walk to one cut short tries again then) or of a crumb put away untaken. */
	private palmGap(): boolean {
		const t = this.sim.time;
		return t < CRUMB.first || t - this.palmLast < SPELL.gap || t - this.spellLast < CRUMB.retry || t - this.palmTried < CRUMB.retry;
	}
	/** A quiet spell over, at its end or called off (`spellPart`, `interrupt`): a crumb the tit took spends the gap; one it did not is tried again (`palmLast`). */
	private spellOver(s: RobotSpell) {
		if (s.kind !== 'palm') return;
		if (this.sim.crumbTaken === s) this.palmLast = s.from - CRUMB.out;
		else this.palmTried = this.sim.time;
	}
	/** Why no crumb would be held out now, unasked (`PalmNo`, `spellWanted`'s tests in its order), or null if one would: hero-palm-check's reasons. Draws nothing. */
	palmNo(): PalmNo | null {
		const sim = this.sim;
		if (sim.robotSpell || this.spellComing) return 'busy';
		const no = this.spellNo(0);
		if (no) return no;
		const left = sim.untilGather - 3;
		if (left < CRUMB.hold[0]) return 'late';
		if (this.palmGap()) return 'gap';
		const spot = this.palmAt(left);
		return typeof spot === 'string' ? spot : null;
	}
	/**
	 * Where the crumb may be held out now (the one home for it, `CRUMB`), the seconds' walk there, and how long it
	 * must be held for the tit to have come (with `left` seconds for the walk and the spell); or why not (`PalmNo`).
	 * Nearest first, where it stands (at the desk, a step back from it) or one of the spots near that, `CRUMB.near`:
	 * clear of the fox (`SPELL.clear` from it, and awake and not off roaming, out past the grey tit's flight distance
	 * at ease by `CRUMB.fox`, from where it is and where its way ends: the robot steps away from a fox lying by it to
	 * feed the bird, and an awake one keeps back that far while it does, `Sim.palmKeep`), open, to which the tit
	 * could come while the crumb is out: at a second (a whole one from the robot's walking there, by the way round
	 * what stands, and settling on) when it is about (birds.ts `birdAbout`: sat, not off on its daily trip, which
	 * the visit gives up) and its way down from where it is then clear (birds.ts `robotVisitFlight`) to about
	 * where the crumb will be, `CRUMB.reach` out to the side of the robot facing its perch, with room for the arm.
	 */
	private palmAt(left: number): { to: { x: number; z: number }; walk: number; hold: number; plan: PalmPlan } | 'fox' | 'tit' | 'way' {
		const sim = this.sim;
		const f = sim.fox;
		const m = this.mover;
		const fm = f.mover;
		const foxAt: P2[] = [[fm.x, fm.z]];
		if (fm.path?.length) foxAt.push(fm.path[fm.path.length - 1]);
		const foxOff = !f.asleep && !f.roaming ? birdFid(1, 0) + CRUMB.fox : SPELL.clear;
		// (Why not, the furthest any spot got: clear of the fox, then the tit about, then its way down.)
		let no: 'fox' | 'tit' | 'way' = 'fox';
		const back = SPOTS.back;
		const o = Math.hypot(m.x - back.x, m.z - back.z) < CRUMB.desk ? back : m;
		// (Where it stands, then the spots of a `CRUMB.near[1]` grid within `CRUMB.near[0]` metres of it, nearest first.)
		const [near, step] = CRUMB.near;
		const n = Math.floor(near / step);
		const spots = [{ x: o.x, z: o.z }];
		for (let i = -n; i <= n; i++) for (let j = -n; j <= n; j++) if ((i || j) && Math.hypot(i, j) * step <= near) spots.push({ x: o.x + i * step, z: o.z + j * step });
		spots.sort((a, b) => Math.hypot(a.x - o.x, a.z - o.z) - Math.hypot(b.x - o.x, b.z - o.z));
		const h = PLACES.perches[1]?.at ?? [0, 0, 0];
		const armBy = sim.bodySolids.filter(armGivesTo);
		const soft = this.soft();
		// (Whether the tit is about at each whole second from now, asked once whatever the spot.)
		const about = new Map<number, boolean>();
		const aboutAt = (k: number) => {
			let a = about.get(k);
			if (a === undefined) about.set(k, (a = birdAbout(1, sim.time + k, 0, sim.wx.wetAt, sim.birdMoves)));
			return a;
		};
		// (The seconds' walk to a spot at the robot's pace, about, `far` metres of it, and turning.)
		const walkOf = (far: number) => (far > 0.05 ? far / 0.45 + 2 : 0);
		const ks = (walk: number, room: number) => {
			const k0 = Math.ceil(walk + CRUMB.out + TRUST.settle);
			return Array.from({ length: Math.max(0, Math.floor(room + walk - CRUMB.come - CRUMB.lower) - k0 + 1) }, (_, j) => k0 + j);
		};
		for (const c of spots) {
			if (!foxAt.every(([x, z]) => Math.hypot(x - c.x, z - c.z) > foxOff)) continue;
			// (Nor where it would rather not walk, `soft`: so near the standing feeder an arm swung on the way takes it.)
			if (soft.some((q) => Math.hypot(q.x - c.x, q.z - c.z) < q.r)) continue;
			// (First as the crow flies, which is never longer: most spots go no further.)
			const d = Math.hypot(c.x - m.x, c.z - m.z);
			if (Math.min(left - walkOf(d), CRUMB.hold[1]) < CRUMB.hold[0] || (d > 0.05 && !this.open(c))) {
				no = 'way';
				continue;
			}
			if (!ks(walkOf(d), Math.min(left - walkOf(d), CRUMB.hold[1])).some(aboutAt)) {
				if (no === 'fox') no = 'tit';
				continue;
			}
			no = 'way';
			const way = d > 0.05 ? this.grid.path([m.x, m.z], [c.x, c.z], []) : [[m.x, m.z] as const];
			if (!way) continue;
			const walk = walkOf(way.reduce((a, p, j) => a + (j ? Math.hypot(p[0] - way[j - 1][0], p[1] - way[j - 1][1]) : 0), 0));
			const room = Math.min(left - walk, CRUMB.hold[1]);
			if (room < CRUMB.hold[0]) continue;
			const hd = Math.hypot(h[0] - c.x, h[2] - c.z) || 1;
			const out = [(h[0] - c.x) / hd, (h[2] - c.z) / hd] as const;
			// (Facing the perch, the palm out on the side of the hand that leads there.)
			const [r, b, up] = CRUMB.reach;
			const face = headingOf(out[0], out[1]);
			const right = eyeSideRight(face);
			const bear = face + (right ? b : -b) + showTwist(face, right ? 1 : -1, false);
			const dir = [Math.cos(bear), -Math.sin(bear)] as const;
			const to: V3 = [c.x + r * dir[0], up, c.z + r * dir[1]];
			// (Out of what its arm gives way to, `Robot.giveWay`: else the palm would be folded in, nearer the robot.)
			if (![to, [c.x + (r / 2) * dir[0], up, c.z + (r / 2) * dir[1]] as V3].every((p) => armBy.every((q) => solidDist3(q, p) > CRUMB.arm))) continue;
			for (const k of ks(walk, room)) {
				if (!aboutAt(k)) continue;
				// (Not the robot as it stands now: it will have turned.)
				// (Held till then, the flight and the visit: the hold is made good on the perch as it is, `Sim.palmTitBy`.)
				const fl = robotVisitFlight(1, sim.time + k, sim.wx.wetAt, sim.birdMoves, to, Math.atan2(dir[1], -dir[0]), (p, q) => sim.visitRoom(p, q, false));
				if (fl !== null) return { to: c, walk, hold: k - walk + fl + PALM_AFTER + CRUMB.lower, plan: { at: to, tit: sim.time + k } };
			}
		}
		return no;
	}
	/** Why a quiet spell may not go on, or (`clear` metres from the fox) begin, now (`PalmNo`'s first four); null if it may. */
	private spellNo(clear: number): 'busy' | 'night' | 'rain' | 'fox' | null {
		const sim = this.sim;
		const f = sim.fox;
		if (sim.isNight) return 'night';
		if (sim.raining || sim.storm) return 'rain';
		// (A scene of the day, but for the fox's lie-in after a night's sleep once the robot is up: `Sim.direct`.)
		if (!this.calm || this.holding || this.inScene || (sim.scene.name && sim.scene.name !== 'sleep') || this.down) return 'busy';
		return f.stalking || Math.hypot(f.mover.x - this.mover.x, f.mover.z - this.mover.z) <= clear ? 'fox' : null;
	}
	/**
	 * A quiet spell (`spellWanted`): planned whole as it begins (`Sim.robotSpell`, read by `Sim.robotStill` and
	 * `Sim.palmOut`), so a bird may come to it knowing how long it has. It settles, the hands at rest (or the crumb held
	 * out), the head a little down and the lamps low, its breath slowing; it looks round now and then, slowly. Called off
	 * (the fox near, or after a bird; rain), it comes out of it as slowly as it would have at the end.
	 */
	*spellPart(w: SpellWant): Run {
		const sim = this.sim;
		const palm = w.kind === 'palm';
		sim.spellAsked = null;
		this.spellLast = sim.time;
		this.spellComing = w.kind;
		// (Given up on the way: `Sim.direct` may start other things again.)
		const off = () => void (this.spellComing = null);
		if (w.to) {
			if (!(yield* this.goTo(w.to.x, w.to.z, null, 0.5))) return off();
			if (this.spellNo(SPELL.clear)) return off();
		}
		if (palm) {
			// (It turns first to face the grey tit's perch, the palm out to its side: from behind, the tit's way down
			// would pass over the robot's head.)
			const h = PLACES.perches[1]?.at ?? [0, 0, 0];
			yield* this.turnTo(headingOf(h[0] - this.mover.x, h[2] - this.mover.z));
			if (this.spellNo(SPELL.clear)) return off();
		}
		off();
		this.count(palm ? 'palmOut' : 'stillSpell');
		this.rest();
		const into = palm ? CRUMB.out : SPELL.settle;
		const outOf = palm ? CRUMB.lower : SPELL.settle;
		const spell: RobotSpell = { kind: w.kind, from: sim.time + into, to: sim.time + w.dur - outOf, end: sim.time + w.dur, perch: null, plan: w.plan };
		sim.robotSpell = spell;
		this.act = palm ? 'crumb' : 'still';
		this.actT = 0;
		this.actDur = w.dur;
		// (The crumb out, held till the tit could come to it as it is: the plan was made from where the palm would be,
		// before the walk and the turn, `Sim.palmTitBy`. Not past the gathering.)
		let kept = !palm;
		while (this.actT < this.actDur) {
			if (!kept && spell.perch && sim.time >= spell.from + TRUST.settle) {
				kept = true;
				const by = sim.palmTitBy(sim.time + sim.untilGather - 3 - outOf);
				if (by !== null && by > spell.to) {
					spell.to = by;
					spell.end = by + outOf;
					this.actDur = this.actT + (spell.end - sim.time);
				}
			}
			if (this.actT < this.actDur - outOf && this.spellNo(SPELL.stay)) {
				this.actDur = this.actT + outOf;
				spell.to = Math.min(spell.to, sim.time);
				spell.end = sim.time + outOf;
			} else if (!palm && !this.gaze && !sim.birdOnHead() && this.r() < 0.002) this.look(sim.randomSight(this.mover), 2.5 + 2 * this.r());
			yield;
		}
		this.act = '';
		if (sim.robotSpell === spell) {
			sim.robotSpell = null;
			this.spellOver(spell);
		}
	}
	interrupt(first?: Run) {
		// (Called away in a quiet spell, or on its way to one: it is over from now, the arm down on its springs.)
		this.spellComing = null;
		const s = this.sim.robotSpell;
		if (s) {
			this.spellOver(s);
			s.to = Math.min(s.to, this.sim.time);
			s.end = Math.min(s.end, this.sim.time);
			this.sim.robotSpell = null;
		}
		// (Called away with the fox's paw in its hands: it lets go of it first, rising out of its crouch as it does,
		// from as far as it had let go already; nothing springs up out of the crouch in a step.)
		if (this.tending) {
			const self = this;
			const from = this.act === 'pawLet' ? this.actT : 0;
			const then = first;
			first = (function* (): Run {
				const D = ROBOT_ACTS.pawLet.dur;
				self.act = 'pawLet';
				self.actT = from;
				self.actDur = D;
				while (self.actT < D) yield;
				self.act = '';
				self.leadFox = null;
				if (then) yield* then;
			})();
		}
		super.interrupt(first);
	}
	/**
	 * The crumb on its palm while the palm is out (act `crumb`): on the top of the hand as drawn (hull.ts `Hull.perch`,
	 * as last posed), and the spell's perch with it (`Sim.palmOut`).
	 */
	private placeCrumb() {
		const sim = this.sim;
		const s = sim.robotSpell;
		const out = this.act === 'crumb' && this.actT > 0.8 * CRUMB.out && this.actT < this.actDur - 0.3 * CRUMB.lower;
		let perch: { at: V3; up: V3 } | null = null;
		if (out) {
			const b = robotBones(this.pose, this.boneBuf);
			const hand = this.leadR ? b.handR : b.handL;
			perch = sim.hull.perch(this.leadR ? ABONE.robotForeR : ABONE.robotForeL, hand[0], hand[2], CRUMB_REACH);
		}
		if (s && s.kind === 'palm') s.perch = perch;
		if (!perch || (s && sim.crumbTaken === s)) return void (this.crumb = null);
		// (The palm, and the crumb in it, square to the top of the hand, and rolled in toward the robot: palm up.)
		const h = this.mover.h;
		const fwd = xform(rotY(h), [1, 0, 0]);
		const side = xform(rotY(h), [0, 0, 1]);
		const u = perch.up;
		const uy = Math.max(0.2, u[1]);
		const ux = u[0] * fwd[0] + u[2] * fwd[2];
		const uz = u[0] * side[0] + u[2] * side[2];
		this.crumb = chain(translate(perch.at[0], perch.at[1], perch.at[2]), rotY(h), rotZ(-Math.atan2(ux, uy)), rotX(Math.atan2(uz, uy) - CRUMB.roll * (this.leadR ? 1 : -1)));
	}
	*idle(sec: number): Run {
		this.rest();
		const until = this.sim.time + sec;
		while (this.sim.time < until) {
			if (this.r() < 0.012) this.look(this.sim.randomSight(this.mover), 1 + this.r());
			yield;
		}
	}
	/** The errand it last went on: not the same one twice running. */
	last = '';
	*errand(which: 'gauge' | 'kettle' | 'puddle' | 'edge'): Run { return yield* robotErrand(this, which); }
	/** A rehearsal (`Sim.rehearse`): to each part's place, facing as it says, and its act played, one after another; then its life goes on. */
	*rehearsal(parts: readonly Rehearsed[]): Run {
		for (const p of parts) {
			yield* this.rise();
			if (p.spot) yield* this.goTo(p.spot.x, p.spot.z, p.face ?? p.spot.face, 0.5);
			else if (p.face !== undefined) yield* this.turnTo(p.face);
			while (this.sim.time < (p.at ?? 0)) yield;
			yield* this.play(p.act, p.dur);
		}
		this.sim.rehearsing = false;
	}
	*nightPart(): Run { return yield* robotNightPart(this); }
	*storyPart(): Run { return yield* robotStoryPart(this); }
	*windUp(path: P2[]): Run {
		const m = this.mover;
		const onto = path.length < 2 ? null : headingOf(path[1][0] - m.x, path[1][1] - m.z);
		if (this.sim.story.phase === 'run') {
			if (onto !== null) yield* this.turnClear(onto, true);
			return;
		}
		// A point a metre and a half along the way, at the height of its own eyes.
		let d = 0;
		let to = path[path.length - 1];
		for (let i = 1; i < path.length; i++) {
			d += Math.hypot(path[i][0] - path[i - 1][0], path[i][1] - path[i - 1][1]);
			if (d > 1.5) {
				to = path[i];
				break;
			}
		}
		this.look([to[0], 0.75, to[1]], 1.1);
		this.wind = this.sim.time;
		// Longer when the way is behind it: the head has further to go.
		const round = Math.abs(turnTo(m.h, headingOf(to[0] - m.x, to[1] - m.z)));
		yield* this.wait(0.22 + 0.12 * clamp(round / 2));
		if (onto !== null) yield* this.turnClear(onto, true);
	}
	/** Turns on the spot to face `h`, the way round that sweeps nothing into the fox (`turnClear`). */
	override *turnTo(h: number): Run {
		yield* this.rise();
		yield* this.turnClear(h, false);
	}
	/** Its arms brought up and in for a turn on the spot (`turnClear`): since when, and since when they are going down again. */
	private armsIn: [number, number] = [-1e9, -1e9];
	/** Each hand as drawn (`limbs`) within `by` of where it is asked (`asked`), or nothing drawn yet to tell. */
	private handsSettled(by: number): boolean {
		if (this.asked.length !== 2 || this.limbs.length !== 6) return true;
		return [0, 1].every((i) => {
			const g = this.limbs[i * 3 + 2].p;
			const w = this.asked[i].hand;
			return Math.hypot(g[0] - w[0], g[1] - w[1], g[2] - w[2]) < by;
		});
	}
	/** How far its arms are up and in at `t` (`armsIn`), 0 to 1. */
	private tuck(t: number): number {
		const [up, down] = this.armsIn;
		return Math.min(smooth(up, up + ARMS_IN.dur, t), down === Infinity ? 1 : 1 - smooth(down, down + ARMS_IN.down, t));
	}
	/** When it last gathered itself to set off, and when it last came to a stop. */
	private wind = -1e9;
	private stopped = -1e9;
	private wasMoving = false;
	/**
	 * A storm, and the fire is lit: it is dark but for the fire, so that is where it stands, left of the door and
	 * side on (its night place), wiping the rain off its face now and then, looking up when the sky flashes.
	 */
	*stormPart(): Run { return yield* robotStormPart(this); }
	*rainStart(): Run { return yield* robotRainStart(this); }
	*shelterPart(): Run { return yield* robotShelterPart(this); }
	*ack(): Run {
		this.count('ack');
		const m = this.mover;
		if (!this.open({ x: m.x, z: m.z })) yield* this.clearMirror();
		this.look([m.x + 4, 1.5, m.z + 4], 1.9);
		yield* this.play('ack', 1.0);
		yield* this.play('nod', 0.8);
	}
	*poked(): Run {
		this.count('poked');
		if (this.down) {
			yield* this.play('peek', 2.0);
			return;
		}
		this.mover.halt();
		yield* this.play('startle', 0.45);
		yield* this.play('wave', 1.5);
	}

	// ---- the scenes (`SceneName`, `Sim.direct`): its part in each ----
	*scenePart(name: SceneName): Run { return yield* robotScenePart(this, name); }
	/** Whether the fox is on its right. */
	foxRight(): boolean {
		const m = this.mover;
		const f = this.sim.fox.mover;
		return Math.sin(m.h) * (f.x - m.x) + Math.cos(m.h) * (f.z - m.z) > 0;
	}
	walkerFree(x: number, z: number, h: number): boolean { return super.free(x, z, h); }
	private thornPaw(at: V3 = THORN_PAD): V3 {
		const m = this.mover;
		// (Up the leg is away from it: the paw is held out to it.)
		const d = THORN_REACH + (at[1] - THORN_PAD[1]);
		const gy = this.pose ? (this.pose.ground[0] + this.pose.ground[1]) / 2 : 0;
		if (this.sim.rehearsing) return [m.x + Math.cos(m.h) * d, THORN_PAW[1], m.z - Math.sin(m.h) * d];
		return this.sim.thornPad(at);
	}
	/**
	 * How it bows to the thorn's paw (`pawTake` to `pawLet`), the hand on side `ls` (1: its right) holding the leg:
	 * its body turned on its feet to have the paw before it (`twist`), over toward the holding hand by as much as that
	 * hand is nearer the paw than `THORN_SIDE` (neither arm then reaches further in, where it would be through itself);
	 * the bow that brings the paw to `THORN_WORK`'s height in its body's frame, turned `tw` on its feet and crouched
	 * `sq` (`bowAt`); the most a crouch leaves room for, its barrel's rim over the ground (`bowMax`); and as deep a
	 * crouch as leaves the bow the paw needs within that (`crouch`).
	 */
	private thornAim(ls: number) {
		const m = this.mover;
		const P = this.thornPaw();
		const far = Math.hypot(P[0] - m.x, P[2] - m.z) || 1;
		const twist = clamp(turnTo(m.h, headingOf(P[0] - m.x, P[2] - m.z)) + (ls * (THORN_SIDE - THORN_GRIP * Math.cos(THORN_UNDER))) / far, -0.35, 0.35);
		const gy = this.pose ? (this.pose.ground[0] + this.pose.ground[1]) / 2 : 0;
		const bowAt = (sq: number, tw: number) => {
			const fwd = (P[0] - m.x) * Math.cos(m.h + tw) - (P[2] - m.z) * Math.sin(m.h + tw);
			const up = P[1] - gy - lerp(RB.seat, RB.seatDown, sq);
			return clamp(Math.asin(clamp(THORN_WORK[1] / Math.hypot(fwd, up), -1, 1)) - Math.atan2(up, fwd), 0, THORN_BOW);
		};
		const bowMax = (sq: number) => Math.asin(clamp((lerp(RB.seat, RB.seatDown, sq) - THORN_CLEAR) / THORN_RIM));
		let crouch = THORN_SQUAT;
		while (crouch > 0 && bowAt(crouch, twist) > bowMax(crouch)) crouch = Math.max(0, crouch - 0.1);
		return { P, twist, crouch, bowAt, bowMax };
	}
	/**
	 * The holding hand's places on the sore leg (`THORN_LEG`), in the frame `body`, hand side `ls`: each `THORN_GRIP`
	 * off the leg's line, out square to it to its own side and round under it by `THORN_UNDER` (so the paw is seen
	 * over it). (The leg's lower bone is straight: its places are along the line from its top to the pad.)
	 */
	private thornGrips(body: M4, ls: number): V3[] {
		const a = toLocal(body, this.thornPaw([THORN_PAD[0], 0, 0]));
		const b = toLocal(body, this.thornPaw());
		const l = Math.hypot(b[0] - a[0], b[1] - a[1], b[2] - a[2]) || 1;
		const d: V3 = [(b[0] - a[0]) / l, (b[1] - a[1]) / l, (b[2] - a[2]) / l];
		// (Its side and up, square to the leg.)
		const square = (v: V3): V3 => {
			const k = v[0] * d[0] + v[1] * d[1] + v[2] * d[2];
			const w: V3 = [v[0] - k * d[0], v[1] - k * d[1], v[2] - k * d[2]];
			const n = Math.hypot(w[0], w[1], w[2]) || 1;
			return [w[0] / n, w[1] / n, w[2] / n];
		};
		const out = square([0, 0, ls]);
		const up = square([0, 1, 0]);
		const c = THORN_GRIP * Math.cos(THORN_UNDER);
		const s = THORN_GRIP * Math.sin(THORN_UNDER);
		return THORN_LEG.map((y) => {
			const u = y / THORN_PAD[1];
			return [a[0] + (b[0] - a[0]) * u + c * out[0] - s * up[0], a[1] + (b[1] - a[1]) * u + c * out[1] - s * up[1], a[2] + (b[2] - a[2]) * u + c * out[2] - s * up[2]];
		});
	}
	/**
	 * Where on the sore leg its holding hand (side `ls`) takes it, its body posed `pose`: the place it has (`keep`, of
	 * `THORN_LEG`, set off `keepOff`) while that still does, else the first from the paw that does, set off the leg by
	 * the least of `THORN_OFF`: its arm gets to it with `SELF_GAP` round it from its own barrel and head and none of
	 * it in the fox (as `giveWay` takes it). Where none does, the one in its reach with the most room, which its arm
	 * solver then holds it nearest; and how far its arm falls short of the nearest place clear of it but out of its
	 * reach (`thornPart` steps in by about that).
	 */
	thornHold(ls: number, pose: RobotPose, keep = -1, keepOff = 0): { at: number; off: number; short: number } {
		const body = robotBody(pose);
		const head = robotHead(pose, IDENT);
		const s: V3 = [RB.shoulder[0], RB.shoulder[1], ls * RB.shoulder[2]];
		const fox = this.sim.rehearsing ? [] : this.sim.fox.balls;
		const grips = this.thornGrips(body, ls);
		let short = Infinity;
		let most = -Infinity;
		let best = 0;
		let bestOff = 0;
		const tries: [number, number][] = THORN_OFF.flatMap((o) => [...grips.keys()].map((k): [number, number] => [k, o]));
		for (const [k, o] of keep >= 0 ? [[keep, keepOff] as [number, number], ...tries] : tries) {
			const g = grips[k];
			const h: V3 = [g[0], g[1], g[2] + ls * o];
			const arm = elbowAt(ls, h, [0, -0.25, ls]);
			const fore: V3 = [(arm.elbow[0] + arm.hand[0]) / 2, (arm.elbow[1] + arm.hand[1]) / 2, (arm.elbow[2] + arm.hand[2]) / 2];
			const inFox = ([q, r]: readonly [V3, number]) => {
				const w = xform(body, q);
				return fox.some((b) => Math.hypot(b.p[0] - w[0], b.p[1] - w[1], b.p[2] - w[2]) < b.r + 0.02 + r);
			};
			if (([[h, ARM_RS[2]], [fore, ARM_RS[1]]] as const).some(inFox)) continue;
			if (Math.hypot(arm.hand[0] - h[0], arm.hand[1] - h[1], arm.hand[2] - h[2]) < 0.003) {
				const room = armRoom(ls, arm, head, []);
				if (room >= SELF_GAP) return { at: k, off: o, short: 0 };
				if (room > most) [most, best, bestOff] = [room, k, o];
			} else if (o === 0 && barrelDist(h) >= ARM_RS[2] + SELF_GAP) short = Math.min(short, Math.hypot(h[0] - s[0], h[1] - s[1], h[2] - s[2]) - (RB.upper + RB.fore));
		}
		return { at: best, off: bestOff, short: short === Infinity ? 0 : short };
	}
	/** Its body bowed to the thorn's paw as it will be from where it stands (`thornAim`), the hand on side `ls` holding the leg. */
	thornBowed(ls: number): RobotPose | null {
		if (!this.pose) return null;
		const a = this.thornAim(ls);
		return { ...this.pose, x: this.mover.x, z: this.mover.z, h: this.mover.h, twist: a.twist, squat: a.crouch, lean: Math.min(a.bowAt(a.crouch, a.twist), a.bowMax(a.crouch)) };
	}
	*returnKettle(): Run { return yield* robotReturnKettle(this); }

	update(dt: number) {
		this.upkeep(dt);
		this.advance();
		this.mover.step(dt, (x, z, h) => this.free(x, z, h));
		const m = this.mover;
		this.stepper.update(dt, { x: m.x, z: m.z, h: m.h, vx: m.vx, vz: m.vz, omega: m.omega }, WADDLE, undefined, 0.16, 1.7, 0.03, this.land);
		// A foot set down in a puddle splashes.
		this.stepper.feet.forEach((f, i) => {
			if (f.planted && !this.wasDown[i]) {
				const wet = inWater(f.x, f.z, this.sim.wx.pool);
				this.sim.emit({ kind: wet ? 'splash' : 'step', x: f.x, z: f.z, time: this.sim.time, strength: wet ? 0.4 + 0.6 * this.sim.wx.pool : clamp(0.4 + m.v) });
				if (wet) this.count('splash');
				// (A print where it walks; not for each shuffle of its feet as it stands and turns.)
				else if (m.v > 0.1) this.sim.print(0, f.x, f.z, f.yaw, this.stepper.defs[i].side > 0);
			}
			this.wasDown[i] = f.planted;
		});
		this.pose = this.makePose(dt);
		this.carryKettle(dt);
		worksHeld(this, this.boneBuf);
		this.placeCrumb();
	}
	/**
	 * The kettle, held: it hangs from the hand by its grip, turned with the robot as it walks (its spout ahead; eased
	 * round, so it swings on a little after a turn) and tipped toward its spout to pour. Picked up and put down it is
	 * turned as it stood on the stove; let go, it is back on the stove as it stood.
	 */
	private carryKettle(dt: number) {
		if (!this.holding) {
			this.kettle = null;
			this.kettleYaw = 0;
			return;
		}
		const hand = robotBones(this.pose, this.boneBuf).handR;
		const settling = this.act === 'kettleGrab' || this.act === 'kettlePut';
		const to = settling ? 0 : this.mover.h;
		this.kettleYaw = ease(this.kettleYaw, this.kettleYaw + turnTo(this.kettleYaw, to), dt, 0.35);
		const g = KETTLE_GRIP;
		this.kettle = chain(translate(hand[0], hand[1] - GRIP + 0.02, hand[2]), rotY(this.kettleYaw), rotZ(-this.kettleTilt), translate(-g[0], -g[1], -g[2]));
	}

	private makePose(dt: number): RobotPose {
		const m = this.mover;
		const sim = this.sim;
		const t = sim.time;
		const [L, R] = this.stepper.feet;
		const liftL = L.planted ? 0 : Math.sin(Math.PI * L.swing);
		const liftR = R.planted ? 0 : Math.sin(Math.PI * R.swing);
		const moving = clamp(m.v / 0.3);
		// The waddle: weight over the standing foot, a tip that way, a small rise through each step.
		this.sway = ease(this.sway, 0.034 * (liftL - liftR), dt, 0.07);
		this.roll = ease(this.roll, 0.085 * (liftL - liftR), dt, 0.07);
		this.bob = ease(this.bob, 0.014 * (liftL + liftR) - 0.005 * moving, dt, 0.05);
		this.acc = ease(this.acc, (m.v - this.prevV) / dt, dt, 0.14);
		this.prevV = m.v;
		const f = dirOf(m.h);
		const ahead = ((R.x - L.x) * f[0] + (R.z - L.z) * f[1]) / 0.17;
		const tending = this.act === 'pawTake' || this.act === 'thornPull' || this.act === 'bandageWrap' || this.act === 'pawLet';
		this.tended = tending ? Math.min(1, this.tended + dt / 0.8) : 0;

		// ---- what the act asks for ----
		const a = this.act;
		const u = clamp(this.actT / this.actDur);
		const at = this.actT;
		let lean = 0.05 * moving + clamp(this.acc * 0.11, -0.14, 0.16);
		let squat = this.down ? 1 : 0;
		// Gathering itself before a walk: down a little and back, then into the first step. Coming to a stop: the
		// weight arrives after the feet, so it dips and rocks once.
		if (m.v > 0.12) this.wasMoving = true;
		else if (this.wasMoving && m.v < 0.03) {
			this.wasMoving = false;
			this.stopped = t;
		}
		const gather = bump(t - this.wind, 0.2, 0.2);
		const arrive = t - this.stopped;
		const dip = arrive < 0.9 ? Math.exp(-arrive * 5) * Math.sin(arrive * 11) : 0;
		if (!this.down) {
			squat += 0.11 * gather + 0.09 * dip;
			lean += -0.06 * gather + 0.07 * dip;
		}
		let twist = 0;
		let hy = 0;
		let hp = 0;
		let hr = 0;
		let hop = 0;
		let eyes = this.down ? 0.16 + 0.05 * Math.sin(t * 1.1) : 1;
		// Arms swing against the feet as it walks; they hang, a little bent, when it stands.
		let aL = arm(0.06 + 0.42 * ahead * moving, 0.1, 0.3 + 0.25 * moving);
		let aR = arm(0.06 - 0.42 * ahead * moving, 0.1, 0.3 + 0.25 * moving);
		// At the desk its hands are over it: they come up as it walks to the keys and go down as it leaves, so they
		// never pass through the crate's edge; and down as it turns from the keys (to the fox beside it), so they are
		// not held out over a crate it no longer faces.
		const desk = (1 - smooth(0.2, 0.6, Math.hypot(m.x - SPOTS.terminal.x, m.z - SPOTS.terminal.z))) * (1 - smooth(DESK_TURN[0], DESK_TURN[1], Math.abs(turnTo(m.h, SPOTS.terminal.face))));
		// (Brought up and in to its chest for a turn on the spot that would swing them into the fox, `turnClear`.)
		const tuck = this.tuck(t);
		if (desk > 0) {
			aL = mixArm(aL, ARM_KEYS, 0.9 * desk * (1 - tuck));
			aR = mixArm(aR, ARM_KEYS, 0.9 * desk * (1 - tuck));
		}
		if (tuck > 0) {
			aL = clearOfBarrel(mixArm(aL, ARMS_IN.reach, tuck));
			aR = clearOfBarrel(mixArm(aR, ARMS_IN.reach, tuck));
		}
		let typing = 0;
		let lookFree = 1;
		let shut = 0;
		// Walking, the head goes first into a turn and nods a little with the steps.
		hy += clamp(m.omega * 0.24, -0.6, 0.6) * moving;
		if (m.path && m.v > 0.05) {
			const p = m.pointAhead(0.9);
			hy += 0.5 * clamp(turnTo(m.h, headingOf(p[0] - m.x, p[1] - m.z)), -0.7, 0.7) * moving;
		}
		hp += -0.05 * moving + 0.03 * (liftL + liftR);
		// Standing: a slow breath, the weight easing from foot to foot.
		// (In a quiet spell, `stillK`, slower and smaller.)
		this.stillK = ease(this.stillK, sim.robotSpell && t < sim.robotSpell.end ? 1 : 0, dt, 0.9);
		this.calmLag += dt * 0.6 * this.stillK;
		const calmT = t - this.calmLag;
		const idle = (1 - moving) * (1 - 0.6 * this.stillK);
		lean += 0.012 * Math.sin(calmT * 1.9) * idle;
		hr += 0.02 * Math.sin(calmT * 0.7 + 1) * idle;
		if (this.down) {
			hp = -0.42 + 0.03 * Math.sin(t * 1.1);
			hr = 0.08;
			lean = 0.07;
			aL = arm(0.02, 0.1, 0.1);
			aR = arm(0.02, 0.1, 0.1);
			lookFree = 0;
		}
		// Keys as a typist strikes them (`typedKey`): words, a pause at each space, a longer one at each line's end.
		const tapAt = (hand: number) => typedKey(hand, t)?.lift ?? 0;
		// Hands over the keys, by `k`; `upL` and `upR` lift each off them (0 resting on a key). The lifts are quick and
		// small: they are added after the arms' springs, which would swallow them.
		let tapL = 0;
		let tapR = 0;
		const keys = (k: number, upL: number, upR: number) => {
			aL = mixArm(aL, ARM_KEYS, k);
			aR = mixArm(aR, ARM_KEYS, k);
			tapL = k * upL;
			tapR = k * upR;
			lean += 0.17 * k;
			typing = Math.max(typing, k);
		};
		// Where the screen is from here, and where the one watching the picture is (the camera looks from +x, +z).
		const scr = clamp(turnTo(m.h, headingOf(SCREEN[0] - m.x, SCREEN[2] - m.z)), -1, 1);
		const cam = clamp(turnTo(m.h, -Math.PI / 4), -1.25, 1.25);
		// A one-handed act is done with the hand on the eye's side of it (its right, when it is turned squarely to or
		// from the eye): chosen as the act begins and kept to its end. `ls`: 1 for the right hand, -1 for the left.
		if (a !== this.actWas) {
			this.actWas = a;
			this.leadR = eyeSideRight(m.h);
			// (The lid is to its right at the kettle, and the last key is the right hand's.)
			if (a === 'kettleLid' || a === 'kettlePeer') this.leadR = true;
			// (A hand on the fox is the hand on its side, chosen as it turned to it; the kettle's is the right.)
			if ((ON_FOX[a] || THORN_HANDS.includes(a)) && this.leadFox !== null) this.leadR = this.leadFox;
			if (a === 'kettleGrab' || a === 'douse' || a === 'kettlePut') this.leadR = true;
			// Both hands up (in wonder, a cheer, a stretch) and its back to the eye: its head, as wide as its shoulders,
			// hides one hand from anywhere behind it. Standing, it turns on the spot until it is no further round than its
			// barrel's own turn (`show`) can bring the rest of the way.
			const e = turnTo(m.h, -Math.PI / 4);
			// (Not the works' acts, projects.ts: they face the part they handle.)
			if (ROBOT_ACTS[a]?.hands === 'both' && !(a in WORKS_ACTS) && m.still && Math.abs(e) > TURN_TO_SHOW) m.turn(m.h + e - Math.sign(e) * TURN_TO_SHOW);
		}
		const ls = this.leadR ? 1 : -1;
		// An act done with the hands is done a little toward the eye, so that a hand is not acted behind the head or the
		// barrel: the barrel turns on its feet (`showTwist`). (`k`: how far into the act.)
		const both = ROBOT_ACTS[a]?.hands === 'both';
		const shown = showTwist(m.h, ls, both);
		const show = (k: number) => {
			twist += shown * k;
		};
		const lead = (to: Reach, k: number) => {
			if (this.leadR) aR = mixArm(aR, to, k);
			else aL = mixArm(aL, to, k);
		};
		/** Its body and head as they were posed last step: for a hand that goes to a place in the world, or on its own head. */
		const body = this.pose ? robotBody(this.pose) : IDENT;
		const headIn = this.pose ? robotHead(this.pose, IDENT) : IDENT;
		// ---- the scenes' acts ----
		sim.touch = null;
		/**
		 * Sends the lead hand to a place in the world (kept before its shoulder: played where the place is out of reach, it
		 * reaches toward it), `off` from it in its own frame (forward, up, out to the hand's side).
		 */
		const handTo = (p: V3, k: number, pole: V3 = [-0.2, 0.3, 1], off: V3 = [0, 0, 0]) => {
			const q = toLocal(body, p);
			const r: V3 = [clamp(q[0] + off[0], 0.18, 0.62), clamp(q[1] + off[1], 0.12, 0.85), clamp(q[2] * ls + off[2], 0.22, 0.66)];
			lead(elbowAt(1, r, pole), k);
		};
		/**
		 * A hand laid on the fox: `r` (in the frame of the hand on side `side`, as `handTo` keeps it, its elbow by
		 * `pole`) moved back against `dir` (its way in, a unit, in the world) till the hand as drawn (`handDrawn`) is on the
		 * fox's body as drawn (`Sim.hull`, as it was a step ago), `TOUCH_PRESS` into its coat; with `drop`, first brought
		 * on along `dir` by up to that, to lie on it and not over it (the place is where it rests, from the act's measure
		 * of where the fox is). A hand already clear of it and not dropped is left where it is.
		 * (The authored places were in the fox's coarse balls, a skull's middle and a fixed rest over it: under the coat
		 * where its head is drawn lower, or held off where it is higher; the arm solver then fought the hand to it.)
		 */
		const onFur = (r: V3, dir: V3 | null, side: number, pole: V3, drop = 0): V3 => {
			if (!fox || sim.rehearsing) return r;
			/** Its way out of the fox where it is deepest in at the last place measured (`Hull.room`'s, in the world). */
			const away: V3 = [0, 1, 0];
			/** How far the hand as drawn, at `p` (in its frame), is from the fox's body as drawn, less the press. */
			const roomAt = (p: V3) => {
				const a = elbowAt(1, p, pole);
				const ux = a.hand[0] - a.elbow[0];
				const uy = a.hand[1] - a.elbow[1];
				const uz = a.hand[2] - a.elbow[2];
				const ul = Math.hypot(ux, uy, uz) || 1;
				let least = Infinity;
				for (const [down, rad] of handDrawn()) {
					const t = down / ul;
					const w = xform(body, [a.elbow[0] + ux * t, a.elbow[1] + uy * t, (a.elbow[2] + uz * t) * side]);
					const v = sim.hull.room(WHO_HULL.fox, w[0], w[1], w[2], rad, TOUCH_WAY);
					if (v < least) {
						least = v;
						[away[0], away[1], away[2]] = [TOUCH_WAY[0], TOUCH_WAY[1], TOUCH_WAY[2]];
					}
				}
				return least + TOUCH_PRESS;
			};
			// (No way in given: the way straight out of the coat where it is deepest in, from the place asked for.)
			if (!dir && roomAt(r) >= 0) return r;
			const v = dir ?? [-away[0], -away[1], -away[2]];
			const dl = toLocal(body, [body[12] + v[0], body[13] + v[1], body[14] + v[2]]);
			const d: V3 = [dl[0], dl[1], dl[2] * side];
			const at = (s: number): V3 => [r[0] - d[0] * s, r[1] - d[1] * s, r[2] - d[2] * s];
			/** How far the hand as drawn is from the fox's body as drawn, less the press: placed `s` back along its way. */
			const room = (s: number) => roomAt(at(s));
			/** Between a place clear (`out`) and one in the coat (`hit`), the clear end of the edge between them. */
			const edge = (out: number, hit: number) => {
				for (let i = 0; i < 6; i++) {
					const mid = (out + hit) / 2;
					if (room(mid) < 0) hit = mid;
					else out = mid;
				}
				return out;
			};
			let s = 0;
			if (drop > 0) {
				// (Dropped: in from up to `TOUCH_BACK` back along its way, to the first place it meets the coat, what is behind a part
				// it meets not looked at; meeting none down to `drop` on, where the act put it.)
				let out = TOUCH_BACK;
				for (let u = TOUCH_BACK - TOUCH_STEP; u >= -drop - 1e-9; u -= TOUCH_STEP) {
					if (room(u) < 0) {
						s = room(out) < 0 ? out : edge(out, u);
						break;
					}
					out = u;
				}
			} else if (room(0) < 0) {
				// (In the coat: back out along its way to the nearest place clear of it, `TOUCH_BACK` at most.)
				let hit = 0;
				for (let u = TOUCH_STEP; u <= TOUCH_BACK + 1e-9; u += TOUCH_STEP) {
					if (room(u) >= 0) {
						s = edge(u, hit);
						break;
					}
					hit = u;
					s = u;
				}
			}
			return at(s);
		};
		/**
		 * The lead hand laid on the fox at `p` (`onFox`, with no lift), from above (`onFur`, dropped `drop`), and lifted
		 * `lift` off it: kept before its shoulder as `handTo` keeps it, and then put on the coat.
		 */
		const touchTo = (p: V3, lift: number, k: number, drop: number, pole: V3 = [-0.2, 0.3, 1]) => {
			const q = toLocal(body, p);
			const r: V3 = [clamp(q[0], 0.18, 0.62), clamp(q[1], 0.12, 0.85), clamp(q[2] * ls, 0.22, 0.66)];
			const t = onFur(r, [0, -1, 0], ls, pole, drop);
			// (Lifted straight up in the world, in its frame: its body leans.)
			const up = toLocal(body, [body[12], body[13] + 1, body[14]]);
			lead(elbowAt(1, [t[0] + up[0] * lift, t[1] + up[1] * lift, t[2] + up[2] * ls * lift], pole), k);
		};
		/** Turns its head to look at a place (yaw and pitch from its body), by `k`. */
		const lookAt = (p: V3, k: number) => {
			const dx = p[0] - m.x;
			const dz = p[2] - m.z;
			hy = lerp(hy, clamp(turnTo(m.h, headingOf(dx, dz)), -1.3, 1.3), k);
			// (The head rides the leant body: its pitch is from the body's.)
			hp = lerp(hp, clamp(Math.atan2(p[1] - 1.05, Math.hypot(dx, dz)) + lean, -0.75, 0.45), k);
		};
		const fox = sim.fox;
		/** Its hand is near enough the fox to be on it: the touch is told (`Sim.touch`). */
		const foxNear = !!fox && !sim.rehearsing && Math.hypot(fox.mover.x - m.x, fox.mover.z - m.z) < 1.3;
		/** A place on the fox: on its crown (`head`, `along` forward of the skull's middle, toward its nose) or its back, `lift` over where the hand rests on the fur. */
		const onFox = (where: 'head' | 'back', along: number, lift: number, aside = 0): V3 => {
			let c: V3;
			let fx: number;
			let fz: number;
			const rest = where === 'head' ? HEAD_RS[0] + ARM_RS[2] - 0.045 : 0.1 + ARM_RS[2] - 0.04;
			if (sim.rehearsing) {
				// (A rehearsal plays the act at any facing, whatever the fox is doing meanwhile: the part where the scenes put
				// it, in the robot's own frame (forward, toward the hand's side, up), as measured over them: a crown sat up
				// before it, a back of a fox sat or stood, of one lying.)
				const [fw, sd, up] = where === 'head' ? [0.34, 0.4, 0.45] : a === 'pet' || a === 'pat' ? [0.5, 0.5, 0.36] : [0.52, 0.6, 0.17];
				const k = this.leadR ? 1 : -1;
				c = [m.x + Math.cos(m.h) * fw + Math.sin(m.h) * sd * k, up, m.z - Math.sin(m.h) * fw + Math.cos(m.h) * sd * k];
				fx = Math.cos(m.h);
				fz = -Math.sin(m.h);
			} else {
				const fb = foxBones(fox.pose, this.foxBuf);
				if (where === 'head') {
					c = fb.head;
					fx = fb.nose[0] - fb.head[0];
					fz = fb.nose[2] - fb.head[2];
				} else {
					const p = this.foxBuf[ABONE.foxChest];
					const q = this.foxBuf[ABONE.foxBelly];
					c = [(p[12] + q[12]) / 2, (p[13] + q[13]) / 2, (p[14] + q[14]) / 2];
					fx = p[12] - q[12];
					fz = p[14] - q[14];
				}
			}
			const l = Math.hypot(fx, fz) || 1;
			fx /= l;
			fz /= l;
			// (Aside: toward the robot's side of it.)
			const sx = m.x - c[0];
			const sz = m.z - c[2];
			const sl = Math.hypot(sx, sz) || 1;
			return [c[0] + fx * along + (sx / sl) * aside, c[1] + rest + lift, c[2] + fz * along + (sz / sl) * aside];
		};
		// The kettle: carried in the right hand, its spout turned the way it walks (each act below may take the hand).
		if (this.holding && a !== 'kettleGrab' && a !== 'kettlePut' && a !== 'douse') aR = mixArm(aR, ARM_KETTLE, 1);
		let tilt = 0;
		let pour = 0;
		switch (a) {
			case 'notice': {
				// Stopped where it was (the hands stay on the keys if they were on them); the head turns down to the fox
				// and holds there; a small tilt as it takes it in.
				if (desk > 0.5) keys(1, 0, 0);
				const k = smooth(0, 0.35, at);
				if (fox) lookAt(fox.balls.length ? fox.balls[0].p : [fox.mover.x, 0.4, fox.mover.z], k);
				hr += 0.12 * smooth(0.45, 0.8, at) * Math.sign(clamp(hy, -1, 1) || 1);
				lean -= 0.03 * k;
				lookFree = 0;
				break;
			}
			case 'pet': {
				// Anticipation (up a little, a breath), the lean and the reach; three slow strokes from the brow back over
				// the crown, the hand lifted a little to come back for each; a scratch behind the ear; the hand off.
				const D = this.actDur;
				const k = span(at, 0.45, D - 0.35, 0.65);
				const pre = bump(at, 0.25, 0.16);
				lean += 0.22 * k - 0.04 * pre;
				squat += 0.12 * k;
				twist += 0.1 * ls * k;
				const n = clamp((at - 1.35) / 3.15) * 3;
				const u = n - Math.floor(Math.min(n, 2.999));
				const strokes = at > 1.35 && at < 4.5;
				let along = 0.05;
				// (Up over the head and out to its side till the fox has ducked, `PET_HAND`; then down onto the crown.)
				const over = 1 - smooth(PET_HAND.waits, 1.15, at);
				let lift = PET_HAND.up * over;
				let aside = PET_HAND.out * over;
				if (strokes) {
					along = u < 0.7 ? 0.05 - 0.17 * smooth(0, 0.7, u) : -0.12 + 0.17 * smooth(0.7, 1, u);
					lift = u < 0.7 ? 0 : 0.035 * Math.sin(Math.PI * (u - 0.7) / 0.3);
				}
				if (at >= 4.5) {
					// Behind the ear on its side: a quick small scratch, then off.
					const sc = smooth(4.5, 4.7, at);
					along = lerp(0.05, -0.05, sc);
					aside = 0.06 * sc;
					lift = 0.012 * Math.sin(at * 48) * span(at, 4.6, 5.1, 0.1) + 0.1 * smooth(5.05, 5.5, at);
				}
				if (fox) {
					const p = onFox('head', along, lift, aside);
					touchTo(onFox('head', along, 0, aside), lift, k, TOUCH_DROP);
					lookAt(p, smooth(0, 0.4, at));
					if (foxNear && k > 0.3) sim.touch = { hand: this.leadR ? 1 : 0, on: ON_FOX.pet };
				}
				hr += 0.14 * ls * k;
				lookFree = 0;
				break;
			}
			case 'pat': {
				// A bend, and two pats on the head: up, down, up, down; then up and away.
				const D = this.actDur;
				const k = span(at, 0.3, D - 0.3, 0.55);
				lean += 0.18 * k;
				squat += 0.1 * k;
				const lift = 0.09 * (1 - bump(at, 0.95, 0.14) - bump(at, 1.6, 0.14)) + 0.06 * smooth(1.8, 2.2, at);
				if (fox) {
					const p = onFox('head', 0, lift);
					// (In and out over the head, not through it: the hand is blended from its side to the crown by `k`, a straight
					// way through the side of the head; lifted `PAT_ARC` more there, by (1 - k), it goes up and over. (A rehearsal
					// has no head there to go round.)
					touchTo(onFox('head', 0, 0), lift + (sim.rehearsing ? 0 : 4 * PAT_ARC * (1 - k)), k, TOUCH_DROP);
					lookAt(p, smooth(0, 0.3, at));
					if (foxNear && k > 0.3 && lift < 0.03) sim.touch = { hand: this.leadR ? 1 : 0, on: ON_FOX.pat };
				}
				hr += 0.12 * ls * k;
				lookFree = 0;
				break;
			}
			case 'comfort': {
				// Settled down beside it, bent over it (more in the rain: a roof over it), a hand resting on its back
				// with now and then a slow stroke; the head turned down to it, tipped.
				const D = this.actDur;
				const k = span(at, 0.5, D - 0.6, 0.9);
				squat += 0.42 * k;
				lean += (0.16 + 0.22 * sim.rainy) * k;
				twist += 0.12 * ls * k;
				const stroke = 0.5 - 0.5 * Math.cos(Math.max(0, at - 2.2) * ((2 * Math.PI) / 2.6));
				const pressed = sim.scene.phase === 'press' ? 1 : 0;
				if (fox) {
					// (On the coat as drawn, `touchTo`: lifted off it on the way in and out.)
					const p = onFox('back', 0.04 - 0.08 * stroke, 0);
					touchTo(p, 0.07 * (1 - smooth(0.9, 1.5, at)) + 0.08 * smooth(D - 1.1, D - 0.6, at), k, TOUCH_DROP);
					const head = fox.balls.length ? fox.balls[0].p : p;
					lookAt(head, smooth(0, 0.5, at));
					if (foxNear && k > 0.5 && at > 1.3 && at < D - 0.9) sim.touch = { hand: this.leadR ? 1 : 0, on: ON_FOX.comfort };
				}
				hr += (0.14 + 0.08 * pressed) * ls * k;
				lookFree = 0;
				break;
			}
			case 'goodnight': {
				// A hand down onto the curled fox, held there; the eyes going low.
				const D = this.actDur;
				const k = span(at, 0.4, D - 0.45, 0.75);
				squat += 0.32 * k;
				lean += 0.14 * k;
				if (fox) {
					const p = onFox('back', 0, 0.06 * (1 - smooth(0.9, 1.3, at)) + 0.08 * smooth(D - 0.9, D - 0.45, at));
					handTo(p, k);
					lookAt(p, smooth(0, 0.5, at));
					if (foxNear && k > 0.5 && at > 1.2 && at < D - 0.8) sim.touch = { hand: this.leadR ? 1 : 0, on: ON_FOX.goodnight };
				}
				eyes = 1 - 0.35 * smooth(1.8, D, at);
				hr += 0.1 * ls * k;
				lookFree = 0;
				break;
			}
			case 'pawTake':
			case 'thornPull':
			case 'bandageWrap':
			case 'pawLet': {
				// The thorn. Crouched and bowed over the paw the fox holds out (`THORN_WORK`); the head held up off the bow and
				// turned to the working side, peering down past the fox's head at the paw, its eye a little brighter. One hand at the paw's side, holding it; the other's fingertips to its
				// pad from the other side: a tug, and the thorn flicked out to that side. Then round the paw and round with the
				// strip; then the paw let go, and up again.
				const D = this.actDur;
				// (Into it from wherever it was over `tended`'s while: from the paw's take, in the scene, it is already there.)
				let k = Math.min(smooth(0, 1, this.tended), a === 'pawTake' ? smooth(0, 0.5, at) : 1);
				// (Letting go, it rises out of the crouch over the act's last part, its bow and turn with it: nothing is left
				// for the step after the act to undo at once.)
				const kb = a === 'pawLet' ? k * (1 - smooth(0.4 * D, D, at)) : k;
				// (Turned, crouched and bowed to the paw, `thornAim`; never a bow deeper than the crouch it has on its springs
				// now leaves room for, which lag the bow's.)
				const aim = this.thornAim(ls);
				const P = aim.P;
				twist = lerp(twist, aim.twist, kb);
				squat += aim.crouch * kb;
				const bow = Math.min(aim.bowAt(aim.crouch * kb, twist), aim.bowMax(Math.max(squat, this.pose ? this.pose.squat : 0)));
				lean = lerp(lean, bow, a === 'pawTake' ? smooth(0.3, 1.1, at) : kb);
				// The hands, in its body's frame as it was posed last (the paw's place in it).
				const q = toLocal(body, P);
				// (The holding hand round the lower foreleg, where `thornPart` found its arm gets to (`thornHold`): out to its
				// own side, which is the eye's (the leg held out to it across the gap, `sideOn`), and under it.)
				if (this.pose) ({ at: this.thornAt, off: this.thornOff } = this.thornHold(ls, this.pose, this.thornAt, this.thornOff));
				const g = this.thornGrips(body, ls)[this.thornAt];
				const hold: V3 = [g[0], g[1], g[2] + ls * this.thornOff];
				let work: V3 = [q[0] + 0.015, q[1] + 0.015, q[2] - ls * (2 * THORN_SIDE - THORN_GRIP * Math.cos(THORN_UNDER) + 0.02)];
				// (The free hand comes in after the holding one has the paw, lifting out along `THORN_WAY` before swinging in.)
				let kw = a === 'pawTake' ? smooth(0.4, 0.85, at) : k;
				// (How far along the way in each hand is: out of the way at the start of the take, back along it as it lets go.)
				const go = a === 'pawTake' ? smooth(0.05, D - 0.1, at) : a === 'pawLet' ? 1 - smooth(0, 0.65 * D, at) : 1;
				const goW = a === 'pawTake' ? smooth(0.5, D, at) : go;
				if (a === 'thornPull') {
					const T = THORN.pull;
					const pinch = smooth(0.2, 0.9, at) * (1 - smooth(T.tug, T.tug + 0.12, at));
					// (The tug; then the thorn drawn out of the pad, up and out to its own side, away from the fox, and held up a
					// moment and looked at, against the ground beyond; then flicked off on out that way.)
					const tug = smooth(T.tug, T.tug + 0.1, at) * (1 - smooth(T.tug + 0.15, T.show, at));
					const show = smooth(T.tug + 0.1, T.show, at) * (1 - smooth(T.flick + 0.2, D, at));
					const flick = smooth(T.flick, T.flick + 0.08, at) * (1 - smooth(T.flick + 0.25, D, at));
					work = [work[0] - 0.01 * pinch - 0.03 * tug - 0.03 * show, work[1] + 0.01 * pinch - 0.01 * tug + 0.24 * show + 0.04 * flick, work[2] - ls * (0.05 * tug + 0.2 * show + 0.12 * flick)];
					eyes = Math.max(eyes, 1 + 0.2 * smooth(0, 0.8, at) + 0.15 * show * (1 - flick));
				} else if (a === 'bandageWrap') {
					// (Round and round the paw's sock: tilted along the bow and eased outward at the bottom so hand and elbow stay clear of the barrel.)
					const w = Math.max(0, at - THORN.wrap.at) * 7.5;
					const go = span(at, THORN.wrap.at - 0.2, THORN.wrap.at + THORN.wrap.long + 0.1, 0.2);
					work = [work[0] + (0.015 + 0.025 * Math.cos(w) - 0.025 * Math.sin(w)) * go, work[1] + (0.015 + 0.04 * Math.sin(w)) * go, work[2] - ls * (0.015 + 0.01 * Math.cos(w) - 0.015 * Math.sin(w)) * go];
					eyes = Math.max(eyes, 1.12);
				} else if (a === 'pawLet') kw = 1 - smooth(0.6 * D, D, at);
				if (a === 'pawLet') k = 1 - smooth(0.6 * D, D, at);
				// (Each hand goes in by `THORN_WAY`, out round its own side and in before its chest at the paw's height: from
				// hanging straight to there by its angles it would go through its barrel, the widest of it.)
				const way = (p: V3, u: number): V3 => {
					const w2: V3 = [p[0], p[1] + 0.04, THORN_WAY[1][2]];
					if (u < 0.4) return lerp3(THORN_WAY[0], w2, smooth(0, 0.4, u));
					return lerp3(w2, p, smooth(0.4, 1, u));
				};
				const toArm = (p: V3): Reach => elbowAt(1, p, [0, -0.25, 1]);
				const toWork = (p: V3): Reach => elbowAt(1, p, THORN_WORK_POLE);
				const mirror = (p: V3): V3 => [p[0], p[1], -p[2]];
				const holdR = way(this.leadR ? hold : mirror(hold), go);
				const workW = way(this.leadR ? mirror(work) : work, goW);
				// (Its fingertips to the pad: on the paw as drawn, never in it. Its way in is toward the paw.)
				const workR = ((): V3 => {
					const h = xform(body, [workW[0], workW[1], -ls * workW[2]]);
					const v: V3 = [P[0] - h[0], P[1] - h[1], P[2] - h[2]];
					const l = Math.hypot(v[0], v[1], v[2]);
					return l > 1e-6 ? onFur(workW, null, -ls, THORN_WORK_POLE) : workW;
				})();
				if (this.leadR) {
					aR = mixArm(aR, toArm(holdR), k);
					aL = mixArm(aL, toWork(workR), kw);
				} else {
					aL = mixArm(aL, toArm(holdR), k);
					aR = mixArm(aR, toWork(workR), kw);
				}
				// (Its head is wide: bowed with it, its face would be in the fox's ears, which are over the paw. So it is held
				// back up on its neck as far as it is bowed (its lean eases after the act), and turned aside.)
				lookAt(P, k);
				hy -= ls * 0.35 * k;
				hp = lerp(hp, 1.18, clamp((this.pose ? this.pose.lean : 0) / 0.6));
				hr += 0.2 * ls * k;
				eyes = Math.max(eyes, 1 + 0.1 * k);
				lookFree = 0;
				break;
			}
			case 'handLow': {
				// A hand held down before the fox's face, palm to it, for it to lick; the head down to it. (On the line from the
				// fox's head to the robot, a muzzle and a hand's breadth out, as the act begins: the fox turns its nose to it, the
				// arm comes to it from the robot's side of the fox's face, never over its head, and it stays put as the head turns.)
				const D = this.actDur;
				const k = span(at, 0, D, 0.6);
				squat += 0.1 * k;
				lean += 0.12 * k;
				if (fox && !sim.rehearsing) {
					const fb = foxBones(fox.pose, this.foxBuf);
					const dx = m.x - fb.head[0];
					const dz = m.z - fb.head[2];
					const l = Math.hypot(dx, dz) || 1;
					const out = Math.hypot(fb.nose[0] - fb.head[0], fb.nose[2] - fb.head[2]) + HEAD_RS[2] + ARM_RS[2] + 0.06;
					const start = sim.time - at;
					if (!this.lowHand || Math.abs(this.lowHand.start - start) > 1e-3) this.lowHand = { start, p: [fb.head[0] + (dx / l) * out, fb.nose[1] + 0.01, fb.head[2] + (dz / l) * out] };
					handTo(this.lowHand.p, k);
					lookAt(fb.head, k);
				} else handTo([m.x + Math.cos(m.h) * 0.55, 0.38, m.z - Math.sin(m.h) * 0.55], k);
				hr += 0.12 * ls * k;
				lookFree = 0;
				break;
			}
			case 'alarm': {
				// The head snaps round to the fire; a start, the near hand flung up and the other half way; a beat; then off.
				const st = span(at, 0.05, this.actDur, 0.15);
				const b = sim.blaze;
				lookAt([b.x, 0.25, b.z], smooth(0, 0.12, at));
				lead(reach(0.3, 0.62, 0.55), st);
				if (this.leadR) aL = mixArm(aL, reach(0.3, 0.62, 0.55), 0.45 * st);
				else aR = mixArm(aR, reach(0.3, 0.62, 0.55), 0.45 * st);
				hop = 0.04 * bump(at, 0.15, 0.08);
				lean -= 0.1 * st;
				eyes = 1.25;
				lookFree = 0;
				break;
			}
			case 'lamp': {
				// Its head round to the eyes in the dark and held on them, leant a little toward them, both hands low by
				// its sides; its lamps turned up full (the eyes out there catch them: `Sim.visitor` `lamp`).
				const k = smooth(0, 0.5, at);
				if (sim.visitorHere) lookAt(sim.visitorLook(), k);
				lean += 0.05 * k;
				eyes = 1 + 0.35 * smooth(0, VISITOR.lampUp, at);
				lookFree = 0;
				break;
			}
			case 'kettleGrab': {
				// The right hand to the grip; it closes on it and lifts.
				const out = span(at, 0.0, this.actDur + 0.5, 0.5);
				const up = smooth(0.7, 1.15, at);
				if (at >= 0.7 && !this.holding) {
					this.holding = true;
					this.kettleYaw = 0;
				}
				// (The hand's middle a grip's depth over the grip's middle: there the kettle hangs as it stood. It comes in
				// over the kettle and down onto the grip as it closes, not up from beside it through the kettle.)
				const over = 0.13 * (1 - smooth(0.5, 0.7, at));
				handTo([KETTLE_GRIP[0], KETTLE_GRIP[1] + GRIP - 0.02 + over + 0.14 * up, KETTLE_GRIP[2]], out);
				// (Leant well in: it stands a hand's breadth back from the stove, `SPOTS.kettle`.)
				lean += 0.34 * out - 0.1 * up;
				hp += -0.3 * out;
				lookFree = 0;
				break;
			}
			case 'kettlePut': {
				// Down on the stove where it stood, and the hand off it: up and out past the rim (`OFF_KETTLE`) as it goes back
				// to hang, not down through the kettle.
				// (Let go at 0.75 s, it goes up and out by D - 0.25, and only then back to hang.)
				const D = this.actDur;
				const k = smooth(0, 0.4, at) * (1 - smooth(D - 0.25, D, at));
				const off = Math.max(1 - smooth(0.15, 0.4, at), smooth(0.75, D - 0.25, at));
				handTo([KETTLE_GRIP[0], KETTLE_GRIP[1] + GRIP - 0.02 + 0.14 * (1 - smooth(0.1, 0.7, at)) + 0.1 * smooth(0.8, D, at), KETTLE_GRIP[2]], k, undefined, [0, OFF_KETTLE.up * off, OFF_KETTLE.out * off]);
				if (at >= 0.75) this.holding = false;
				lean += 0.34 * k;
				hp += -0.3 * k;
				lookFree = 0;
				break;
			}
			case 'douse': {
				// Up and out over the fire, and tipped: the water goes on it; held till it is out; a shake of the last drops.
				const D = this.actDur;
				const k = span(at, 0.0, D, 0.45);
				tilt = 1.25 * span(at, 0.55, D - 0.35, 0.35) + 0.15 * Math.sin(at * 18) * span(at, D - 0.7, D - 0.3, 0.1);
				pour = span(at, 0.8, D - 0.45, 0.15);
				aR = mixArm(aR, reach(0.5, 0.62, 0.32), k);
				aL = mixArm(aL, reach(0.42, 0.5, 0.25), 0.7 * k);
				lean += 0.12 * k;
				const b = sim.blaze;
				lookAt([b.x, 0.1, b.z], smooth(0, 0.3, at));
				if (at >= 0.9 && b.out < b.lit) b.out = sim.time;
				lookFree = 0;
				break;
			}
			case 'type': {
				const k = smooth(0, 0.35, at);
				keys(k, tapAt(0), tapAt(1));
				hy += k * (0.5 * scr + 0.1 * Math.sin(t * 0.9));
				// In the rain it hunches over the keys.
				hp += k * (-0.3 + 0.05 * Math.sin(t * 2.3) - 0.12 * sim.rainy);
				lean += 0.07 * sim.rainy * k;
				hr += 0.04 * Math.sin(t * 3.1) * k;
				lookFree = 0.25;
				break;
			}
			case 'enter': {
				// The right hand lifts, hangs a moment, and comes down on the last key.
				const up = span(at, 0.0, 0.3, 0.12);
				keys(1, 0, 0);
				lead(ARM_OVER, up);
				hp += -0.22 + 0.2 * up;
				hy += scr * smooth(0.25, 0.5, at);
				hop = -0.012 * bump(at, 0.36, 0.05);
				lookFree = 0;
				break;
			}
			case 'glance': {
				// The hands stay on the keys; the head is the gaze's, tipped a little, and comes back to the screen.
				const k = span(at, 0.15, this.actDur - 0.3, 0.3);
				keys(0.9, 0, 0);
				hy += scr * (1 - k);
				hr += 0.17 * this.tilt * k;
				hp += 0.08 * k;
				twist += clamp(this.sp.hy.x, -1, 1) * 0.16 * k;
				lookFree = 1;
				break;
			}
			case 'read': {
				keys(0.85, 0, 0);
				hy += scr * smooth(0, 0.3, at);
				hp += 0.1;
				hr += 0.1 * Math.sin(at * 1.3);
				lookFree = this.gaze ? 1 : 0.15;
				break;
			}
			case 'think': {
				// A hand to its chin, head on one side, the aerial nodding. (Its back to the eye, to its head's side.)
				const k = span(at, 0, this.actDur, 0.35);
				keys(1 - k, 0, 0);
				const back = smooth(BACK_TO_EYE[0], BACK_TO_EYE[1], Math.abs(turnTo(m.h, -Math.PI / 4)));
				lead(mixArm(ARM_CHIN, ARM_TEMPLE, back), k);
				show(k);
				hr += 0.24 * k * ls;
				hy += (0.8 * cam + 0.2 * Math.sin(at * 2.2)) * k;
				hp += 0.16 * k;
				lean += -0.04 * k;
				lookFree = 0.3;
				break;
			}
			case 'gaugeLook': {
				hp += 0.5 * smooth(0, 0.5, at);
				hy += 0.3 * Math.sin(at * 2.1) * smooth(0.3, 0.8, at);
				lean += -0.07 * smooth(0, 0.5, at);
				lead(ARM_GLASS, smooth(0.5, 1.2, at));
				twist += 0.3 * ls * smooth(0.5, 1.2, at);
				lookFree = 0;
				break;
			}
			case 'gaugeTap': {
				// Up on its toes, an arm stretched to the glass: tap, tap.
				const tap = Math.max(0, Math.sin(at * 11)) * span(at, 0.15, 1.2, 0.15);
				hp += 0.5;
				lean += -0.07;
				lead(reach(0.21 + 0.06 * tap, 0.83 + 0.04 * tap, 0.6 - 0.03 * tap), 1);
				twist += 0.3 * ls;
				hop = 0.035 * span(at, 0.05, 1.3, 0.2);
				this.sim.kick = tap;
				lookFree = 0;
				break;
			}
			case 'ack': {
				// The head is the gaze's, a little on one side.
				hr += 0.12 * span(at, 0, this.actDur, 0.3);
				lookFree = 1;
				break;
			}
			case 'nod': {
				hp += -0.3 * Math.sin(Math.PI * u) * Math.abs(Math.cos(u * Math.PI * 2));
				lookFree = 0.3;
				break;
			}
			case 'kettlePeer': {
				const k = span(at, 0, this.actDur + 0.5, 0.45);
				lean += 0.24 * k;
				hp += -0.36 * k;
				hr += 0.14 * Math.sin(at * 2.4) * k;
				aL = mixArm(aL, PEER_HANDS, k);
				aR = mixArm(aR, PEER_HANDS, k);
				lookFree = 0;
				break;
			}
			case 'kettleLid': {
				// A hand out to the lid, and it is lifted: steam, the lid rattles, the robot rocks back; then down again.
				// (The lid down by D - 0.6, the hand goes up and out by D - 0.4, and only then back to hang.)
				const D = this.actDur;
				const out = smooth(0, 0.45, at) * (1 - smooth(D - 0.4, D - 0.1, at));
				const up = span(at, 0.55, this.actDur - 0.6, 0.2);
				this.sim.lid = 0.9 * up;
				const back = bump(at, 0.95, 0.22);
				lean += 0.36 - 0.2 * back;
				hp += -0.3 + 0.34 * back;
				aL = mixArm(aL, mixArm(PEER_HANDS, reach(0.3, 0.66, 0.5), back), clamp(out + back));
				// The right hand goes to the knob itself, wherever the lean has put the shoulder, and lifts the lid with it.
				// (Kept in front of the right shoulder: played anywhere but at the stove, or before the robot has come
				// round to it, the knob may be behind it, and a hand sent there goes through its own barrel.)
				// It comes to the knob and goes from it up and out past the rim (`OFF_KETTLE`): blended back to hang from over
				// the lid, the hand would drop through it.
				const knob = toLocal(body, [KNOB[0], KNOB[1] + GRIP + 0.07 * up, KNOB[2]]);
				const off = Math.max(1 - smooth(0.25, 0.55, at), smooth(D - 0.6, D - 0.4, at));
				const lid: V3 = [Math.max(0.35, knob[0]), clamp(knob[1] + OFF_KETTLE.up * off, 0.35, 0.9), clamp(knob[2] + OFF_KETTLE.out * off, 0.2, 0.66)];
				aR = mixArm(aR, elbowAt(1, lid, [-0.2, 0.3, 1]), out);
				lookFree = 0;
				break;
			}
			case 'peer': {
				const k = span(at, 0, this.actDur, 0.5);
				lean += 0.22 * k;
				hp += -0.42 * k;
				hr += 0.18 * Math.sin(at * 1.7) * k;
				aL = mixArm(aL, arm(-0.3, 0.2, 0.2), k);
				aR = mixArm(aR, arm(-0.3, 0.2, 0.2), k);
				lookFree = 0;
				break;
			}
			case 'lookUp': {
				// A hand shading its eyes, head back, following something over the trees.
				const k = span(at, 0, this.actDur, 0.4);
				hp += 0.55 * k;
				hy += 0.5 * Math.sin(at * 0.9) * k;
				lean += -0.1 * k;
				lead(ARM_BROW, k);
				show(k);
				lookFree = 0;
				break;
			}
			case 'wave': {
				const k = span(at, 0, this.actDur, 0.25);
				lead(reach(0.06, 0.83, 0.65 + 0.1 * Math.sin(at * 12), [-0.2, -1, 0.4]), k);
				show(k);
				hr += 0.14 * k * ls;
				hop = 0.02 * k * Math.abs(Math.sin(at * 6));
				lookFree = 1;
				break;
			}
			case 'startle': {
				const k = Math.sin(Math.PI * u);
				// (Too quick to turn round for: the hand on the eye's side is the one that flies up.)
				lead(ARM_FLINCH, k);
				if (this.leadR) aL = mixArm(aL, ARM_UP, 0.6 * k);
				else aR = mixArm(aR, ARM_UP, 0.6 * k);
				show(k);
				lean += -0.16 * k;
				hp += 0.18 * k;
				hop = 0.05 * k;
				lookFree = 0;
				break;
			}
			case 'storyKey': {
				// Fast keys, then the hand high over the last one, a held breath, and down.
				const s = sim.story.s;
				const up = span(s, 0.8, S.key, 0.18);
				const hit = bump(s, S.key + 0.06, 0.06);
				keys(1, tapAt(0) * (1 - up), tapAt(1) * (1 - up));
				lead(ARM_OVER, up);
				lean += -0.05 * up + 0.08 * hit;
				hp += -0.3 + 0.36 * up - 0.2 * hit;
				hy += scr * up;
				hop = -0.016 * hit;
				this.struck = Math.max(this.struck, hit);
				lookFree = 0;
				break;
			}
			case 'toFox': {
				const fx = sim.fox.mover;
				const k = smooth(0, 0.4, at);
				keys(1 - 0.6 * k, 0, 0);
				hy += turnTo(m.h, headingOf(fx.x - m.x, fx.z - m.z)) * 0.8 * k;
				twist += clamp(turnTo(m.h, headingOf(fx.x - m.x, fx.z - m.z)), -1, 1) * 0.22 * k;
				hp += -0.12 * k;
				hr += 0.12 * k;
				lookFree = 0;
				break;
			}
			case 'watch': {
				const d = PLACES.door;
				hy += clamp(turnTo(m.h, headingOf(d[0] - m.x, d[2] - m.z)), -1.3, 1.3) * 0.85;
				hp += 0.14;
				aL = mixArm(aL, arm(0.3, 0.12, 0.7), 1);
				aR = mixArm(aR, arm(0.3, 0.12, 0.7), 1);
				lookFree = 0;
				break;
			}
			case 'awe': {
				// The fire catches: it rocks back on its heels, hands coming up.
				const k = smooth(0, 0.5, at);
				lean += -0.14 * k;
				hp += 0.2;
				aL = mixArm(arm(0.3, 0.12, 0.7), ARM_UP, k);
				aR = mixArm(arm(0.3, 0.12, 0.7), ARM_UP, k);
				show(k);
				lookFree = 0;
				break;
			}
			case 'cheer': {
				// Arms up and out, a V, bouncing on its feet.
				const k = smooth(0, 0.3, at);
				show(k);
				const b = Math.abs(Math.sin(at * 7.5)) * (1 - 0.6 * smooth(1.5, 3, at));
				// (Up and out, a V: there is no room for a hand over a head as wide as the shoulders.)
				aL = mixArm(ARM_UP, reach(ARM_V.hand[0], ARM_V.hand[1] + 0.03 * b, ARM_V.hand[2] + 0.04 * Math.sin(at * 9)), k);
				aR = mixArm(ARM_UP, reach(ARM_V.hand[0], ARM_V.hand[1] + 0.03 * b, ARM_V.hand[2] + 0.04 * Math.sin(at * 9 + 1.4)), k);
				lean += -0.08;
				hp += 0.22 - 0.06 * b;
				hr += 0.1 * Math.sin(at * 3.7);
				hop = 0.05 * b * k;
				lookFree = 0;
				break;
			}
			case 'powerDown': {
				// It settles onto its feet with a sigh; the head sinks a little after, and the eyes go low.
				squat = smooth(0.3, 1.5, at);
				const k = smooth(0.9, 2.4, at);
				hp += -0.42 * k + 0.1 * bump(at, 0.5, 0.25);
				hr += 0.08 * k;
				lean += 0.07 * k;
				eyes = 1 - 0.84 * smooth(1.2, 2.5, at) - 0.5 * bump(at, 1.0, 0.07);
				shut = 0.5 * k;
				lookFree = 0;
				break;
			}
			case 'powerUp': {
				// A flicker, the head comes up, a look left and right, and it stands.
				const k = smooth(0.2, 1.1, at);
				squat = 1 - smooth(1.2, 2.2, at);
				hp += -0.42 * (1 - k);
				hy += 0.5 * Math.sin((at - 0.9) * 4.2) * span(at, 0.9, 2.2, 0.3);
				eyes = clamp(0.2 + 0.8 * k + 0.5 * Math.sin(at * 40) * span(at, 0.1, 0.6, 0.1));
				shut = 0.5 * (1 - k);
				aL = arm(0.02, 0.1, 0.1);
				aR = arm(0.02, 0.1, 0.1);
				lookFree = 0;
				break;
			}
			case 'stretch': {
				const k = Math.pow(Math.sin(Math.PI * u), 0.7);
				// (Out and up and a little back, a wide Y. The fault the check plants: straight up, into the head's sides.)
				const high = sim.plant.self ? reach(0.1, 0.9, 0.4) : ARM_Y;
				aL = mixArm(aL, high, k);
				aR = mixArm(aR, high, k);
				show(k);
				lean += -0.12 * k;
				hp += 0.25 * k;
				hop = 0.03 * k;
				lookFree = 0.2;
				break;
			}
			case 'rainLook': {
				// A drop on the dome: it looks up, puts a hand out flat, looks at the hand, and gives a small shrug.
				const upk = span(at, 0.1, 1.5, 0.35);
				const hand = span(at, 0.7, 2.4, 0.3);
				const down = span(at, 1.6, 2.5, 0.3);
				hp += 0.55 * upk - 0.3 * down;
				hy += -0.35 * down * ls;
				lean += -0.07 * upk;
				lead(ARM_PALM, hand);
				show(hand);
				hop = 0.015 * bump(at, 2.35, 0.1);
				lookFree = 0;
				break;
			}
			case 'wipe': {
				// Rain off the face plate: the head down and round to the hand, two passes across.
				const k = span(at, 0, this.actDur, 0.35);
				const pass = 0.5 - 0.5 * Math.cos(at * 7.5);
				hp += -0.42 * k;
				hy += -0.6 * k * ls;
				lean += 0.08 * k;
				// The hand on the plate itself, from its near end toward its middle and back: a place on the head, as the
				// head is now, a hand's thickness off the glass.
				const round = 1.15 - 0.75 * pass;
				const on = xform(headIn, [(HEAD_HALF[0] + 0.085) * Math.cos(round), HEAD_AT[1] - 0.03, ls * (HEAD_HALF[2] + 0.085) * Math.sin(round)]);
				lead(elbowAt(1, [on[0], on[1], ls * on[2]], [0, -1, 0.7]), k);
				show(k);
				lookFree = 0;
				break;
			}
			case 'handOut': {
				// A hand out from under cover, to feel whether it still rains.
				const k = span(at, 0, this.actDur, 0.4);
				lead(reach(0.44, 0.5, 0.34), k);
				show(k);
				lean += 0.08 * k;
				hp += 0.3 * k;
				hy += -0.25 * k * ls;
				lookFree = 0;
				break;
			}
			case 'still': {
				// A quiet spell (`spellPart`): the hands at rest, the head a little down.
				const k = span(at, 0, this.actDur, SPELL.settle);
				hp -= 0.08 * k;
				break;
			}
			case 'crumb': {
				// A crumb held out on its palm for a bird: the hand out before it, slowly, and still; the head turned to it
				// and tipped; down as slowly at the end.
				const k = smooth(0, CRUMB.out, at) * (1 - smooth(this.actDur - CRUMB.lower, this.actDur, at));
				const h = CRUMB.hand;
				lead(reach(h[0], h[1], h[2], CRUMB.pole), k);
				show(k);
				lookAt(xform(body, [h[0], h[1] + 0.3, ls * h[2]]), 0.85 * k);
				hr += CRUMB.tilt * ls * k;
				lookFree = 1 - k;
				break;
			}
			case 'peek': {
				// Woken in the night: the head lifts, the eyes come up half way, a small wave, and down again.
				const k = span(at, 0, this.actDur, 0.4);
				hp += 0.5 * k;
				eyes = 0.2 + 0.55 * k;
				lead(reach(0.2, 0.66, 0.6 + 0.07 * Math.sin(at * 10), [-0.2, -1, 0.4]), span(at, 0.4, 1.6, 0.25));
				show(k);
				lookFree = k;
				break;
			}
		}
		// What it builds (projects.ts): a part in its hands, or an act of the works.
		const works = worksArms(this, a, at, this.actDur);
		if (works) {
			if (works.L) aL = mixArm(aL, works.L, works.k);
			if (works.R) aR = mixArm(aR, works.R, works.k);
			lean += works.lean;
			squat += works.squat;
			if (works.look) {
				lookAt(works.look, 0.85);
				lookFree = 0;
			}
		}
		// A press during a scene: its head turns out to the one pressing, a tilt, eyes up; the scene goes on.
		if (this.inScene && t - sim.scene.poked[1] < 1.8) {
			const k = span(t - sim.scene.poked[1], 0, 1.8, 0.4);
			hy = lerp(hy, cam, 0.65 * k);
			hp += 0.1 * k;
			hr += 0.12 * k;
			eyes = Math.max(eyes, 1 + 0.2 * k);
		}
		// ---- where it looks when its head is its own: the pointer, a thing that caught its eye ----
		const sight = this.gaze ?? (sim.attend > 0.3 ? sim.pointer : null);
		const want = sight ? clamp(lookFree * (this.gaze ? 1 : sim.attend)) : 0;
		if (sight && want > 0) {
			const dx = sight[0] - m.x;
			const dz = sight[2] - m.z;
			const yaw = clamp(turnTo(m.h, headingOf(dx, dz)), -1.35, 1.35);
			const pit = clamp(Math.atan2(sight[1] - 1.1, Math.hypot(dx, dz)), -0.5, 0.6);
			hy = lerp(hy, yaw, want);
			hp = lerp(hp, pit, want * 0.8);
		}
		const sp = this.sp;
		const headPitch = sp.hp.to(hp, dt);
		const eased = [...aL.hand, ...aL.elbow, ...aR.hand, ...aR.elbow].map((x, i) => sp.a[i].to(x, dt));
		// (Reading, its hands over the keys: its arms come there from wherever they were, hand and elbow eased apart, and
		// on the way the forearm cut through its barrel's bulge, the arm then solved clear of it off its places.)
		const arms =
			a === 'read'
				? [eased.slice(0, 6), eased.slice(6)].flatMap((q) => {
						const r = clearOfBarrel({ hand: [q[0], q[1], q[2]], elbow: [q[3], q[4], q[5]] });
						return [...r.hand, ...r.elbow];
					})
				: eased;
		this.eyes = ease(this.eyes, eyes, dt, 0.05);
		this.typing = typing;
		// The line on the screen grows while the hands are on the keys.
		if (a === 'type' || a === 'storyKey') sim.screen.typed = Math.min(1, sim.screen.typed + dt / 2.4);
		// For the ear (SOUND lane), told ahead like the Enter above (the page hears a step late otherwise): a hand
		// that starts to rise for its next key (`typedKey`, as `tapAt`) lands on it at that key's instant, as hard as
		// it rose (`k`: the lift over the key's own `sin²`); the story's held key comes down at `S.key + 0.06` (the
		// `hit` bump above), told 0.1 s ahead. (A line's Enter goes without a hand: `SimEvent.hand`.)
		const lifts = [tapL, tapR];
		for (const hand of [0, 1] as const) {
			const key = typedKey(hand, t);
			if (key && key.id !== this.beatWas[hand]) {
				this.beatWas[hand] = key.id;
				if ((a === 'type' || a === 'storyKey') && lifts[hand] > 0 && key.lift > 0) sim.emit({ kind: 'key', x: m.x, z: m.z, time: key.land, strength: clamp(lifts[hand] / key.lift), ...(key.enter ? {} : { hand }) });
			}
		}
		const ks = sim.story.s + 0.1 - (S.key + 0.06);
		if (a === 'storyKey' && ks >= 0 && ks < dt) sim.emit({ kind: 'key', x: m.x, z: m.z, time: t + 0.1 - ks, strength: 1 });
		this.struck = Math.max(0, this.struck - dt * 3);
		this.key += dt * (0.7 + 4.5 * m.v + 1.8 * typing) * (this.down ? 0.08 : 1);
		// The aerial lags what the head does, and nods on after it has stopped.
		// A flash: it ducks.
		const flash = bump(t - sim.flashAt, 0.12, 0.12);
		// It leans with the wind too (tipped back is positive, and to the right): the wind where it stands, which comes
		// in fronts, as the grass round it shows (`Sim.windOn`). The aerial bobs on in a gust, and the body leans into one.
		const hh = m.h + sp.hy.x;
		const wind = sim.windOn(m.x, m.z);
		const W = wind.dir;
		const wf = (W[0] * Math.cos(hh) - W[1] * Math.sin(hh)) * wind.gust;
		const wr = (W[0] * Math.sin(hh) + W[1] * Math.cos(hh)) * wind.gust;
		const aer0 = sp.aer0.to(clamp(this.acc * 0.22 - (headPitch - this.prevHp) * 9, -0.7, 0.7) - 0.55 * wf + 0.06 * wind.gust * Math.sin(t * 7.5) + (this.down ? 0.5 : 0) + 0.3 * flash, dt);
		const aer1 = sp.aer1.to(clamp(m.omega * 0.12 - this.roll * 0.8, -0.6, 0.6) + 0.55 * wr + 0.04 * wind.gust * Math.sin(t * 13), dt);
		if (!this.down) lean -= 0.08 * wf;
		this.prevHp = headPitch;
		this.kettleTilt = ease(this.kettleTilt, tilt, dt, 0.22);
		this.pouring = pour;
		return this.giveWay({
			x: m.x,
			z: m.z,
			h: m.h,
			ground: this.footing.update(this.stepper.feet, dt) as [number, number],
			feet: this.stepper.feet,
			sway: this.sway,
			bob: this.bob + sp.hop.to(hop, dt) + 0.004 * Math.sin(calmT * 1.9) * idle,
			squat: sp.squat.to(squat + 0.25 * flash * (this.down ? 0 : 1), dt),
			lean: sp.lean.to(lean, dt),
			roll: this.roll,
			twist: sp.twist.to(twist, dt),
			headYaw: sp.hy.to(hy, dt),
			headPitch,
			headRoll: sp.hr.to(hr - this.roll * 0.6, dt),
			armL: this.was[0],
			armR: this.was[1],
			blink: Math.max(this.blink, shut),
			aerial: [aer0, aer1],
			key: this.key,
		}, dt, [{ hand: [arms[0], arms[1], arms[2]], elbow: [arms[3], arms[4], arms[5]] }, { hand: [arms[6], arms[7], arms[8]], elbow: [arms[9], arms[10], arms[11]] }], [tapL, tapR]);
	}
	/** Its elbows, forearms and hands as of its last pose, as balls. */
	limbs: Ball[] = [];
	/**
	 * Its arms as its act asked for them in its last pose (left, right; in the world, its body where its lean was let
	 * go to): where `limbs` would have them had nothing given way. hero-reach-check holds the drawn hands to them.
	 */
	asked: Reach[] = [];
	/** Its barrel where its lean and sway have it, as balls. */
	barrel: Ball[] = [];
	/** Its wind-up key as of its last pose, as a ball (`KEY_BALL`). */
	keyBall: Ball = { p: [0, 0, 0], r: 0 };
	/** Its shoes and legs as drawn this step (hull.ts `boneBalls`; set by the Sim once it is posed). */
	shoes: Ball[] = [];
	private readonly lean = new Give([0.0005, 0.002], 0.05);
	private readonly arms = [new Give([0.001, 0.001, 0.001, 0.001], 0.04), new Give([0.001, 0.001, 0.001, 0.001], 0.04)];
	/** How far each hand is carried up before its chest, 0 to 1 (no room for it at its side). */
	private readonly carry = [0, 0];
	/** For how long each hand has hung off its pose (seconds), and whether it is being brought back to it (`ARM_LIFT_OFF`). */
	private readonly hungFor = [0, 0];
	private readonly lifting = [false, false];
	/** The two arms' solvers, for the check's trace. */
	get armGives(): readonly Give[] {
		return this.arms;
	}
	/** Whether its hands are at the fox's held-out paw (scene `thorn`), or letting it go. */
	private get tending(): boolean {
		return this.act === 'pawTake' || this.act === 'thornPull' || this.act === 'bandageWrap' || this.act === 'pawLet';
	}
	/**
	 * Its body and its arms meet things (body.ts `Give`). Leaning to its work, its barrel stops at the edge of what
	 * it leans over; an arm that would be in a solid, in the fox or in its own barrel lifts or folds out of it, by
	 * whichever joints do it with the least bending, and goes back when there is room again: so a hand comes up off
	 * the keys before it is drawn back over the desk's edge. (Not the stove or the machine: it reaches into those.)
	 */
	private giveWay(pose: RobotPose, dt: number, want: readonly [Reach, Reach], taps: readonly [number, number]): RobotPose {
		const m = this.mover;
		const f = this.sim.fox;
		// (The first pose is made before there is a fox.)
		const alone = !f || this.sim.plant.tail;
		const near = alone ? [] : this.sim.bodySolids.filter((s) => solidDist(s, m.x, m.z) < 0.75);
		const shift = (Math.hypot(m.vx, m.vz) + Math.abs(m.omega) * 0.6) * dt + 0.02;
		if (!alone) {
			const walls: Around = { solids: near.filter((s) => s.h > 0.3), balls: [], posts: [] };
			const b = this.lean.fit(
				[pose.lean, pose.sway],
				[-0.4, -0.06],
				[0.4, 0.06],
				(a) => {
					const body = robotBody({ ...pose, lean: a[0], sway: a[1] });
					return [xform(body, [0, 0.22, 0]), xform(body, [0, 0.36, 0])];
				},
				(p, _j, slack) => pushOut(p, BARREL_R + 0.005 + slack, walls, null),
				walls.solids.length > 0,
				shift,
			);
			if (b) [pose.lean, pose.sway] = b;
		}
		const body = robotBody(pose);
		// (Its head in its body's frame: what an arm is kept out of, with the barrel.)
		const headIn = robotHead(pose, IDENT);
		const fox = !alone && Math.hypot(f.mover.x - m.x, f.mover.z - m.z) < 1.9;
		const around: Around = {
			// (What it builds too, but at a beat of the works, whose hands are on it: turning away after one, a hand
			// blending out of it is not swept through the post, projects.ts.)
			solids: near.filter((s) => armGivesTo(s) || (s.name.startsWith('works') && !(this.act in WORKS_ACTS) && !this.sim.works.busy)),
			// (The fox as it was a step ago: taken a little big, for where it has got to since.)
			balls: fox ? f.balls.map((b) => ({ p: b.p, r: b.r + 0.02 })).concat(f.tailBalls) : [],
			posts: [],
		};
		// (A hand laid on the fox in a scene (`Sim.touch`) is not pushed off the parts it rests on: the rest of the arm is.)
		const touch = fox ? this.sim.touch : null;
		const resting = touch ? new Set(touch.on.map((n) => FOX_BALL.indexOf(n))) : null;
		const onFox: Around = resting ? { ...around, balls: f.balls.filter((_, k) => !resting.has(k)).map((b) => ({ p: b.p, r: b.r + 0.02 })).concat(f.tailBalls) } : around;
		// (The laid hand itself lands on the parts it rests on, on the fur and not into it: `HAND_ON` off them, for the
		// fox leans up into it after the arm is solved, a step later.)
		const laid: Around = resting ? { ...onFox, balls: onFox.balls.concat(f.balls.filter((_, k) => resting.has(k)).map((b) => ({ p: b.p, r: b.r + HAND_ON }))) } : around;
		const limbs: Ball[] = [];
		/** The arm solved before this one (the left), in the body's frame: the right is kept out of it. */
		const others: Ball[] = [];
		const unclear = !!this.sim.plant.self;
		/** The hand going to lay itself on the fox in a scene (`ON_FOX`'s acts, from their start: `Sim.touch` is laid partway), 1 its right. */
		const layer = fox && ON_FOX[this.act] && !this.sim.rehearsing ? (this.leadR ? 1 : 0) : -1;
		for (let i = 0; i < 2; i++) {
			const side = i ? 1 : -1;
			const mine = (r: Reach): Reach => (i ? r : { hand: [r.hand[0], r.hand[1], -r.hand[2]], elbow: [r.elbow[0], r.elbow[1], -r.elbow[2]] });
			const solve = (r: Reach) => (unclear ? { reach: elbowAt(side, r.hand, [r.elbow[0] - RB.shoulder[0], r.elbow[1] - RB.shoulder[1], r.elbow[2] - side * RB.shoulder[2]]), moved: 0 } : armClear(side, r, headIn, others));
			// (A key's tap is quick and small: it is added after the springs, which would swallow it, and before the arm
			// is put clear of itself, as a place: a hand dropped onto the key, not a wrist curled into the barrel.)
			const w = want[i];
			let asked = mine(taps[i] ? { hand: [w.hand[0] + 0.012 * taps[i], w.hand[1] - 0.045 * taps[i], w.hand[2]], elbow: w.elbow } : w);
			if (i && this.sim.plant.reach) {
				const k = Math.max(0, 1 - PLANT_REACH / (Math.hypot(asked.hand[0], asked.hand[2]) || 1));
				asked = { hand: [asked.hand[0] * k, asked.hand[1], asked.hand[2] * k], elbow: asked.elbow };
			}
			this.asked[i] = { hand: xform(body, asked.hand), elbow: xform(body, asked.elbow) };
			let posed = solve(asked);
			if (!alone) {
				// An arm hanging at its side needs the width of a hand between its barrel and whatever it passes. Where
				// there is not that (walking in along the desk's front), it carries the hand up before its chest, clear of
				// the desk's top, from a step or two before the pinch: nobody trails a hand along a table's edge.
				const el = xform(body, posed.reach.elbow);
				const hd = xform(body, posed.reach.hand);
				const hang: V3[] = [el, [(el[0] + hd[0]) / 2, (el[1] + hd[1]) / 2, (el[2] + hd[2]) / 2], hd];
				// (Nor lets a fox pressed in against its side push its hand into its barrel: that hand comes up too.)
				const pinched = (dx: number, dz: number) =>
					hang.some((p, j) => {
						const q: V3 = [p[0] + dx, p[1], p[2] + dz];
						return around.solids.some((s) => s.h > 0.3 && solidDist3(s, q) < ARM_RS[j] + 0.035) || (touch?.hand === i ? onFox : around).balls.some((b) => Math.hypot(b.p[0] - q[0], b.p[1] - q[1], b.p[2] - q[2]) < ARM_RS[j] + b.r + 0.035);
					});
				const turned = (a: number) => hang.some((p, j) => {
					const rx = p[0] - m.x;
					const rz = p[2] - m.z;
					const q: V3 = [m.x + rx * Math.cos(a) + rz * Math.sin(a), p[1], m.z - rx * Math.sin(a) + rz * Math.cos(a)];
					return around.solids.some((s) => s.h > 0.3 && solidDist3(s, q) < ARM_RS[j] + 0.035);
				});
				// (Not its hands at the fox's held-out paw: they are meant to be there, before the fox's chest; nor the hand
				// laying itself on the fox (`layer`): it is meant to go to it, round what is in the way by its act's own way
				// (greet's pat over the head, `PAT_ARC`), and carried it was held up before the chest off the fox's back all
				// through comfort, and off the head in the pat's ways in and out; nor that hand while it turns to it,
				// `laysNext`. Nor a hand
				// asked higher than it carries one (`CARRY`): the carry is a lift, and up in a cheer's V as it turns round by
				// the desk the hand was pulled down to its chest, half a metre off.)
				const pinch = !this.tending && layer !== i && this.laysNext !== i && w.hand[1] < CARRY.hand[1] && (pinched(0, 0) || pinched(m.vx * 0.4, m.vz * 0.4) || (Math.abs(m.omega) > 0.2 && turned(m.omega * 0.35)));
				this.carry[i] = ease(this.carry[i], pinch ? 1 : 0, dt, pinch ? 0.07 : 0.3);
				if (this.carry[i] > 0.005) posed = solve(mine(mixArm(want[i], CARRY, smooth(0, 1, this.carry[i]))));
			}
			this.cleared[i] = posed.moved;
			// (The angles are followed from step to step, so that one pose is not written two ways in two steps.)
			const arm = armAngles(side, posed.reach, this.was[i]);
			// (So followed, the twist can wind on by whole turns over a long run, out past `Give.fit`'s limits, which then
			// hold the arm somewhere else: it is brought back to within a half turn of none. The arm is the same.)
			arm.twist -= 2 * Math.PI * Math.round(arm.twist / (2 * Math.PI));
			this.was[i] = { ...arm };
			// (All four angles are solved together: three eased back toward the pose under a fourth that has already gone
			// somewhere else make another arm, which may swing its forearm through the barrel in a step.)
			// (Its elbow, its forearm's middle and its hand, by `ARM_RS`: what is kept out of the world, the fox's balls and
			// itself. Then, the same many every step for the solver, its pieces as drawn short of the hand (`armKept`): the
			// arm laying its hand on the fox keeps them out of the fox as drawn, `Sim.hull`, so that a forearm or an upper arm
			// brought in over the head to the crown does not go through it; the hand lies on the coat, `onFur`.)
			const kept = armKept();
			const laying = layer === i;
			const at = (a: readonly number[]): V3[] => {
				const r = robotArm(body, side, { pitch: a[0], spread: a[1], bend: a[2], twist: a[3] });
				const el: V3 = [r.fore[12], r.fore[13], r.fore[14]];
				const pts: V3[] = [el, [(el[0] + r.hand[0]) / 2, (el[1] + r.hand[1]) / 2, (el[2] + r.hand[2]) / 2], r.hand];
				// (Not laying a hand, each is at the elbow: nothing to the solver, whose step is held to how far its points go.)
				for (const [bone, x, y, z] of kept) pts.push(laying ? xform(bone ? r.fore : r.upper, [x, y, z * side]) : el);
				return pts;
			};
			// (The pose as the solver is to go to it: written the way nearest the angles it has, the same arm (`armNear`), so
			// it eases to it the short way (`armToward`). Its own twist kept within a half turn of none, by whole turns, the
			// same arm, so it does not wind on out past `Give.fit`'s limits over a long run.)
			const had = this.arms[i].ang;
			if (had) had[3] -= 2 * Math.PI * Math.round(had[3] / (2 * Math.PI));
			const start = had ? armNear([arm.pitch, arm.spread, arm.bend, arm.twist], had) : [arm.pitch, arm.spread, arm.bend, arm.twist];
			if (!alone) {
				// Out of the world and the fox, and not into itself on the way: the body's own parts push too.
				const out = (p: V3, j: number, slack: number): V3 | null => {
					if (j >= 3) {
						if (!laying) return null;
						const v = this.sim.hull.room(WHO_HULL.fox, p[0], p[1], p[2], kept[j - 3][4] + kept[j - 3][5] + slack, ARM_WAY);
						return v < 0 ? [-ARM_WAY[0] * v, -ARM_WAY[1] * v, -ARM_WAY[2] * v] : null;
					}
					const w = pushOut(p, ARM_RS[j] + slack, j === 2 && touch?.hand === i ? laid : around, null);
					if (unclear) return w;
					const q: V3 = w ? [p[0] + w[0], p[1] + w[1], p[2] + w[2]] : p;
					const own = selfPush(toLocal(body, q), ARM_RS[j] + slack, headIn, others);
					if (!own) return w;
					const o: V3 = [body[0] * own[0] + body[4] * own[1] + body[8] * own[2], body[1] * own[0] + body[5] * own[1] + body[9] * own[2], body[2] * own[0] + body[6] * own[1] + body[10] * own[2]];
					return w ? [w[0] + o[0], w[1] + o[1], w[2] + o[2]] : o;
				};
				const give = this.arms[i];
				// At the thorn's paw (`LEADS`), an arm the solver leaves hanging off its pose, clear of everything, for
				// `ARM_LIFT_AFTER`: it eases back by its angles, and their way may run up into its barrel's shoulder, whose push
				// then holds it under it (both hands 0.2 m low for good once the bow had come). So it is led back by its places:
				// each step the solver goes toward a place `ARM_LIFT_AHEAD` along the way to the pose, the elbow swung round the
				// barrel where the way runs into it (`armClear`), clear of the world and of itself (`Give.take`), and gives way as
				// ever on its way there; till it is near the pose, or no such place is clear.
				const lead = ((): number[] | null => {
					if (unclear || !give.ang || !(this.act in LEADS)) {
						this.hungFor[i] = 0;
						this.lifting[i] = false;
						return null;
					}
					const g = give.ang;
					const had = robotArm(IDENT, side, { pitch: g[0], spread: g[1], bend: g[2], twist: g[3] });
					const got: Reach = { hand: had.hand, elbow: [had.fore[12], had.fore[13], had.fore[14]] };
					const to = posed.reach;
					const off = Math.hypot(got.hand[0] - to.hand[0], got.hand[1] - to.hand[1], got.hand[2] - to.hand[2]);
					this.hungFor[i] = off > ARM_LIFT_OFF ? this.hungFor[i] + dt : 0;
					const was = this.lifting[i];
					this.lifting[i] = false;
					if (!(was ? off > ARM_LIFT_OFF / 2 : this.hungFor[i] >= ARM_LIFT_AFTER) || armRoom(side, got, headIn, others) < -0.002) return null;
					const k = Math.min(1, ARM_LIFT_AHEAD / off);
					for (const by of [k, k / 2]) {
						const c = armClear(side, mixArm(got, to, by), headIn, others).reach;
						const step = Math.max(Math.hypot(c.hand[0] - got.hand[0], c.hand[1] - got.hand[1], c.hand[2] - got.hand[2]), Math.hypot(c.elbow[0] - got.elbow[0], c.elbow[1] - got.elbow[1], c.elbow[2] - got.elbow[2]));
						if (Math.hypot(c.hand[0] - to.hand[0], c.hand[1] - to.hand[1], c.hand[2] - to.hand[2]) > off - 0.001 || step > ARM_BACK_STEP || armRoom(side, c, headIn, others) < 0) continue;
						const ca = armAngles(side, c, arm);
						const ang = [ca.pitch, ca.spread, ca.bend, ca.twist];
						if (at(ang).some((p, j) => out(p, j, 0))) continue;
						this.lifting[i] = true;
						return ang;
					}
					return null;
				})();
				if (lead) give.take(lead, 2);
				const a = give.fit(start, [-1.2, -0.2, 0, -20], [2.8, 1.6, 2.6, 20], at, out, around.solids.length > 0 || fox, shift, [], ARM_TOWARD[i]);
				if (a) {
					arm.pitch = a[0];
					arm.spread = a[1];
					arm.bend = a[2];
					arm.twist = a[3];
					// What the world gave way by is eased back to the pose by its angles, and the world's pushes are
					// felt by them: either may take the arm through its own barrel or head (a hand pushed up over the
					// shoulder drops in behind it, between the barrel's top and the head, where neither push gets it
					// out). So last of all, by its places: an arm in itself is put back toward the pose, which is clear
					// of itself, by as little as frees it, and the solver goes on from there.
					if (!unclear) {
						const own = robotArm(IDENT, side, arm);
						const got: Reach = { hand: own.hand, elbow: [own.fore[12], own.fore[13], own.fore[14]] };
						if (armRoom(side, got, headIn, others) < -0.002) {
							// (A way out found by swinging the elbow round the line to the hand (body.ts `armSwivel`) is taken
							// only where it is near (`ARM_BACK_STEP`): further, it would throw the forearm across in a step,
							// and the arm is put back toward the pose without it.)
							const far = (c: Reach) => Math.max(Math.hypot(c.hand[0] - got.hand[0], c.hand[1] - got.hand[1], c.hand[2] - got.hand[2]), Math.hypot(c.elbow[0] - got.elbow[0], c.elbow[1] - got.elbow[1], c.elbow[2] - got.elbow[2]));
							let back = posed.reach;
							find: for (const swivel of [true, false])
								for (const k of [0, 0.25, 0.5, 0.75]) {
									const c = armClear(side, mixArm(got, posed.reach, k), headIn, others, swivel).reach;
									if (armRoom(side, c, headIn, others) >= -0.002 && (!swivel || far(c) < ARM_BACK_STEP)) {
										back = c;
										break find;
									}
								}
							const c = armAngles(side, back, arm);
							arm.pitch = c.pitch;
							arm.spread = c.spread;
							arm.bend = c.bend;
							arm.twist = c.twist;
							give.ang = [c.pitch, c.spread, c.bend, c.twist];
							give.pts = at(give.ang);
						}
					}
				}
			}
			if (i) pose.armR = arm;
			else pose.armL = arm;
			const pts = (!alone && this.arms[i].pts) || at([arm.pitch, arm.spread, arm.bend, arm.twist]);
			for (let j = 0; j < 3; j++) limbs.push({ p: pts[j], r: ARM_RS[j] });
			if (!i) for (let j = 0; j < 3; j++) others.push({ p: toLocal(body, pts[j]), r: ARM_RS[j] });
		}
		this.limbs = limbs;
		// (Its barrel, its head and its ears: what a tail lifted behind a fox is up against when it comes up close.)
		const head = robotHead(pose, body);
		this.keyBall = { p: xform(body, [RB.key[0] + KEY_BALL.along, RB.key[1], RB.key[2]]), r: KEY_BALL.r };
		this.barrel = [
			{ p: xform(body, [0, 0.22, 0]), r: BARREL_R - 0.005 },
			{ p: xform(body, [0, 0.36, 0]), r: BARREL_R - 0.005 },
			{ p: xform(head, [0, 0.24, 0]), r: BARREL_R },
			{ p: xform(head, [0, 0.22, -0.37]), r: 0.07 },
			{ p: xform(head, [0, 0.22, 0.37]), r: 0.07 },
		];
		return pose;
	}
	/** The angles each arm was last posed at (before a key's tap and before the world moved it), for the next step's to follow. */
	private was: [Arm, Arm] = [{ pitch: 0.06, spread: 0.1, bend: 0.3, twist: 0 }, { pitch: 0.06, spread: 0.1, bend: 0.3, twist: 0 }];
	/** How far each hand was moved from the place its pose asked for to be clear of its own body, this step (0: the pose was clear as written). */
	cleared = [0, 0];
	override free(x: number, z: number, h: number): boolean {
		if (!super.free(x, z, h)) return false;
		const f = this.sim.fox;
		if (this.sim.plant.narrow || !f) return true;
		const room = (px: number, pz: number) => this.foxGap(px, pz);
		const will = room(x, z);
		// (Turning where it stands its round barrel sweeps nothing: a fox come up close to be fussed does not pin it. What
		// does sweep, its wind-up key out behind and its hanging arms, is kept out of the fox by which way it turns onto a
		// walk, `turnClear`.)
		const turning = x === this.mover.x && z === this.mover.z;
		if (!(will >= 0.05 || turning || will > room(this.mover.x, this.mover.z) + 1e-5)) return false;
		// (Nor on into a tail that is squeezed against it with nowhere to go: it waits the moment the tail takes to
		// lift out of its way, as the fox itself does not back onto it.)
		if (f.tail.deep > 0.002 && this.mover.blocked < 0.8) {
			const tail = (px: number, pz: number) => f.tailBalls.reduce((least, b) => Math.min(least, Math.hypot(px - b.p[0], pz - b.p[2]) - b.r - BARREL_R), Infinity);
			const t = tail(x, z);
			if (t < 0.02 && t < tail(this.mover.x, this.mover.z) - 1e-5) return false;
		}
		return true;
	}
	/**
	 * Its room from the fox standing at (x, z): its barrel from any part of the fox, wherever the fox's head has got
	 * to; its arms, which hang wider than its barrel, from the fox's trunk (it passes a fox as one passes a dog, with
	 * room for its hands). `free` holds its steps to 0.05 m of it; a scene's place for it is chosen by it.
	 */
	/** Its barrel's room from the fox standing at (x, z), every part of it (`foxGap` without the arms' allowance). */
	barrelGap(x: number, z: number): number {
		if (this.sim.fox.mover.level !== this.mover.level) return Infinity;
		return this.sim.fox.balls.reduce((least, b) => Math.min(least, Math.hypot(x - b.p[0], z - b.p[2]) - b.r - BARREL_R), Infinity);
	}
	foxGap(x: number, z: number): number {
		if (this.sim.fox.mover.level !== this.mover.level) return Infinity;
		return this.sim.fox.balls.reduce((least, b, i) => Math.min(least, Math.hypot(x - b.p[0], z - b.p[2]) - b.r - (i >= 3 ? ARMS_OUT : BARREL_R)), Infinity);
	}
	/**
	 * Every turn it makes on the spot, to face `to` (`turnTo`), and its turn onto a walk (the end of `windUp`,
	 * `onWalk`). Its wind-up key stands out behind its barrel at the height of a fox's head, and its arms as posed (on
	 * the keys at the desk, hanging, held out) reach past the barrel; a turn on the spot swings them round (`sweepGap`):
	 * so it turns the way whose arc keeps them out of the fox (and the key out of the desk and the rest), the short way
	 * if that does, else the long way round. Where both would hit, it first brings its arms up and in to its chest
	 * (`ARMS_IN`, down again once it has turned); where they still would, it steps back (as it faces, straight back or
	 * as near that as the desk and the rest leave it), the shortest step from which one way clears. Onto a walk, the
	 * plain short way is the walk's own, taken as it sets off. Turning to `pet` the fox it comes round as it steps
	 * (a pet is a beat in a scene, and step then turn took it 2.5 s), and its hands go on from the tuck without a wait.
	 */
	*turnClear(to: number, onWalk: boolean, pet = false): Run {
		const m = this.mover;
		const sim = this.sim;
		const short = turnTo(m.h, to);
		const ways = [short, short - Math.sign(short) * 2 * Math.PI];
		const near = sim.solids.filter((q) => q.h > 0.3 && solidDist(q, m.x, m.z) < 1.2);
		const arc = (x: number, z: number, turn: number) => {
			let least = Infinity;
			for (let k = 0; k <= 16; k++) least = Math.min(least, this.sweepGap(x, z, m.h + (turn * k) / 16, near));
			return least;
		};
		// (A part already short of room where it stands, a fox's ear at its hand: a way that keeps that room will do.
		// Asked again once its arms are in: they are swept as posed.)
		const clears = (x: number, z: number) => {
			const need = Math.min(SWEEP_ROOM, this.sweepGap(m.x, m.z, m.h, near) - 0.005);
			return ways.find((w) => arc(x, z, w) >= need);
		};
		const sweeps = sim.fox.balls.length > 0 && Math.abs(short) > 1e-3;
		let way = sweeps ? clears(m.x, m.z) : short;
		let tucked = false;
		// (Only a fox in its arms' reach is what brings them in: against the desk or the stove, tucked arms fight it.)
		const foxBy = this.foxGap(m.x, m.z) < FOX_BY;
		if (way === undefined && foxBy) {
			// (From as far up as they are: a turn just made may be bringing them down still.)
			this.armsIn = [sim.time - ARMS_IN.dur * this.tuck(sim.time), Infinity];
			tucked = true;
			yield* this.wait(ARMS_IN.dur);
			way = clears(m.x, m.z);
		}
		if (way === undefined) {
			const fm = sim.fox.mover;
			const away = foxBy ? headingOf(m.x - fm.x, m.z - fm.z) : m.h + Math.PI;
			search: for (const out of [0.1, 0.2, 0.3, 0.4, 0.5])
				for (const dir of [away, away + 0.5, away - 0.5, away + 1, away - 1, m.h + Math.PI]) {
					const [dx, dz] = dirOf(dir);
					const x = m.x + dx * out;
					const z = m.z + dz * out;
					if (!this.free(x, z, m.h) || !this.free(m.x + dx * out * 0.5, m.z + dz * out * 0.5, m.h)) continue;
					way = clears(x, z);
					if (way === undefined) continue;
					// (To pet, it comes round as it steps, as far as the room where it is lets it: from (x, z) the whole turn
					// clears, so by the time it stands there the turn is done, or the rest of it is made there.)
					const need = Math.min(SWEEP_ROOM, this.sweepGap(m.x, m.z, m.h, near) - 0.005);
					const h0 = m.h;
					const w = way;
					const set = sim.time;
					m.sidle([x, z], h0, 0.4);
					while (!m.arrived && m.blocked < 0.6 && sim.time - set < STEP_TURN_MOST) {
						if (pet) {
							let k = 0;
							while (k < 16 && this.sweepGap(m.x, m.z, h0 + (w * (k + 1)) / 16, near) >= need) k++;
							m.face = h0 + (w * k) / 16;
						}
						yield;
					}
					m.halt();
					break search;
				}
		}
		// (Onto a walk, the short way it takes as it sets off; the long way round, or its arms in, it turns where it
		// stands first.)
		const long = way !== undefined && way !== short;
		if (onWalk && !long && !tucked) return;
		m.turn(to, long ? Math.sign(way as number) : 0);
		while (m.face !== null && m.blocked < 0.6) yield;
		m.halt();
		if (!tucked) return;
		// (Its arms down again, and its hands back on them, before what follows asks them anywhere: an act begun on arms
		// still coming out of the tuck has its hands off its places that while. The arm solver eases by places, so the hands
		// lag the tuck going down: it waits on them, not on a while. Not to `pet`: the pet starts from them.)
		this.armsIn = [this.armsIn[0], sim.time];
		if (pet) return;
		yield* this.wait(ARMS_IN.down);
		yield* this.until(() => this.handsSettled(ARMS_IN.settle), ARMS_IN.most);
	}
	/**
	 * The room of what a turn on the spot sweeps round, were it at (x, z) heading `h`, each part as it is posed now
	 * carried round its middle with it: its wind-up key (`keyBall`) and its arms (`limbs`) from the fox's head and body
	 * (not its tail: that gives way, body.ts `Give`) and from `solids`. (Its arms are solved round the solids as they
	 * go, `giveWay`, but an arm turned into the desk is held off it a long way from its pose, fighting it.)
	 */
	sweepGap(x: number, z: number, h: number, solids: readonly Solid[]): number {
		const f = this.sim.fox;
		const m = this.mover;
		const c = Math.cos(h - m.h);
		const sn = Math.sin(h - m.h);
		const at = (p: V3): V3 => [x + (p[0] - m.x) * c + (p[2] - m.z) * sn, p[1], z - (p[0] - m.x) * sn + (p[2] - m.z) * c];
		const fox = f.mover.level === m.level ? f.balls : [];
		const fromFox = (p: V3, r: number) => fox.reduce((least, b) => Math.min(least, Math.hypot(p[0] - b.p[0], p[1] - b.p[1], p[2] - b.p[2]) - b.r - r), Infinity);
		const k = at(this.keyBall.p);
		let room = solids.reduce((least, q) => Math.min(least, solidDist3(q, k) - KEY_BALL.r), fromFox(k, KEY_BALL.r));
		for (const b of this.limbs) {
			const p = at(b.p);
			room = solids.reduce((least, q) => Math.min(least, solidDist3(q, p) - b.r), Math.min(room, fromFox(p, b.r)));
		}
		return room;
	}
	override planDiscs(): Disc[] {
		const d = super.planDiscs();
		const f = this.sim.fox;
		// (The fox's head is out ahead of its circle, or laid to one side: that is gone round as well.)
		if (f && f.balls.length && !this.sim.plant.narrow && f.mover.level === this.mover.level) d.push({ x: f.balls[1].p[0], z: f.balls[1].p[2], r: this.cfg.r + 0.25 });
		return d;
	}
}

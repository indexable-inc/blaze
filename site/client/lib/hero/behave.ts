/**
 * What the robot and the fox of "First fire" do, and how they get about: a small simulation stepped at `DT`.
 *
 * `Sim` holds the two of them. Each has a `Mover` (a body circle that follows a path from nav.ts: it turns before it
 * sets off, eases in and out of its walk, slows for corners, creeps the last hand's breadth onto its mark, and takes
 * no step that the exact test `clear` refuses or that would touch the other), a `Stepper` (feet that stay where they
 * are put down, gait.ts), and a routine: a generator that reads like a script (`yield* this.goTo(spot)`, `yield*
 * this.play('yawn', 1.8)`). `life()` picks the next thing to do from the hour and from chance, so no two days are the
 * same; the fire story, the night and a poke interrupt it.
 *
 * The day (`DAY` seconds, sky.ts): the robot works at the terminal and, once or twice, walks off to check a gauge,
 * tend the kettle or look out from the puddle's edge; the fox follows it, naps on a warm slab, watches a butterfly
 * (and pounces now and then), noses about. Toward dusk both come to their marks (`GATHER_AT`) and at `STORY_AT` the
 * fire story runs on its own clock (`S`): the robot strikes a key, the fox stands and flicks its tail back onto the
 * terminal, the spark runs, both turn to see the firebox catch, arms up, tail fluffed. Then the robot powers down in
 * the firebox's glow and the fox curls up beside it until dawn. A press of the terminal, the firebox or the fox
 * starts the story at any hour: both walk to their marks first.
 *
 * The weather (sky.ts `Weather`, in the input): when rain starts the fox trots to the dry place in
 * the machine's lee, shakes itself and lies curled watching it, its tail flame small and hissing; the robot looks up
 * and holds a hand out, then either hunches and types on or goes to stand in the dry too. When it stops they come out:
 * the fox stretches, shakes, plans its ways round the full puddles and stops at one to look at itself; the robot wades
 * through them (`Sim.events` says where a foot splashed). In wind, ears, tail and aerial lean with it.
 *
 * Everything here is a function of the seed and the inputs, in fixed steps: the same second gives the same picture.
 * No DOM and no GPU: scripts/hero-nav-check.ts runs it for hours and asserts that nobody walks through anything.
 */
import { Spring, Stepper, WADDLE, ease, easeAngle, foxGait, placeOf } from './gait';
import { type M4, type Rng, type V3, clamp, lerp, lerp3, rng, smooth, translate, xform } from './math';
import { type Disc, Field, Grid, type P2, type Pose, clear, dirOf, headingOf, turnTo, pathLength, poseSearch, solidDist } from './nav';
import { ABONE, type Arm, FX, type FoxPose, POLE, RB, type Reach, type RobotPose, TAIL_RS, armAngles, armPlaces, elbowAt, foxBones, foxHead, robotArm, robotBody, robotHead, tailPoints, tailTo } from './rig';
import { CLEAR, DAY, type Weather } from './sky';
import { windHere } from './wind';
import { fillOf, inWater, shelterAt } from './water';
import { HAPPY, SHAKE, SHIVER, SNIFF, YAWN } from './foxacts';
import { ARM_RS, type Around, BARREL_R, type Ball, FOX_FEET, FOX_SPINE, Give, HEAD_AT, HEAD_HALF, HEAD_RS, armClear, armRoom, bodySolids, foxRoom, pushOut, selfPush, solidDist3, toLocal } from './body';
import { DESK, DESK_YAW, FLOOR, FOX, FOX_PRINT, M, PLACES, POOLS, PRINTS, ROBOT, SCREEN, SOLIDS, STOVE, type Solid, heightAt, onDesk, printTake, slabAt } from './world';

export const DT = 1 / 60;
/** The fire story's beats, in seconds of its own clock. */
/** How long the firebox burns low once it has caught, seconds, before it starts to die down (story.ts draws it). */
export const BURNS = 24;
export const S = { key: 1.5, stand: 1.7, touch: 2.75, catch: 4.4, run: 4.9, cheer: 5.7, work: 9.6, settle: 12.4, end: 16 } as const;
/** The second of the day the story starts by itself: dusk. And when the two set out for their marks. */
export const STORY_AT = 31;
export const GATHER_AT = 20.5;
const DAWN = 58.5;
const NIGHT_FROM = 40;

export type SimInput = {
	/** Where the pointer touches the ground, and how much it is there (0 away). */
	pointer: V3;
	push: number;
	/** When the terminal, the firebox or the fox was last pressed (the clock's second), or a time long ago. */
	pressed: number;
	/** When the fox and the robot were last poked. */
	poked: [number, number];
	/** A press on open ground: x, z and when. The fox goes to look. */
	sent?: [number, number, number];
	/** When the page's Copy button was last pressed: the robot types the line and the fire story plays (if none runs and the fire is out). */
	copied?: number;
	/** The weather now; clear when left out. */
	weather?: Weather;
};
/**
 * The fox's moments that have a voice (sound.ts): each starts when its act does (`Fox.play`, `Fox.hold`), so the ear
 * plays it on the act's own clock. `yawn`, `shake`, `shiver`, `sniff`, `alert` (sent to look: ears up), `happy` (the
 * bow and bounce after a press), `sleepyLook` (pressed asleep: the head comes up), the acts of those names; `chirp`, a
 * press noticed (`poked`); `flinch`, the sky's flash or the fire catching (the pose's start); `breath`, one breath
 * asleep, from the chest's lowest (the pose's `breath`), `dur` its length.
 */
export type FoxAct = 'yawn' | 'shake' | 'shiver' | 'sniff' | 'alert' | 'happy' | 'sleepyLook' | 'chirp' | 'flinch' | 'breath';
const FOX_ACTS: ReadonlySet<string> = new Set<FoxAct>(['yawn', 'shake', 'shiver', 'sniff', 'alert', 'happy', 'sleepyLook']);
/**
 * Something that happened, for the picture and the ear: a foot set down (`step`; `splash` in a puddle), a fox's paw
 * (`paw`), a key struck (`key`: which hand landed on it, 0 left, 1 right; none for a line's last key, Enter), a fox's
 * moment (`fox`: which, and for how long its act runs).
 */
export type SimEvent = { x: number; z: number; time: number; strength: number } & ({ kind: 'step' | 'paw' | 'splash' } | { kind: 'key'; hand?: 0 | 1 } | { kind: 'fox'; act: FoxAct; dur: number });
/** Whether (x, z) is in a puddle, grown by `by` metres. */
/**
 * Whether a body standing at (x, z), `r` wide and `h` tall, is in the way of the fire's mirror image. From this
 * camera (looking down at `TILT` along -x -z) a thing's reflection in standing water lies straight below it on the
 * picture: the firebox door's lies on the stone `rise / tan(TILT)` toward the eye from the door's foot, and a body
 * hides the ground behind it for `h / tan(TILT)`. So: in the door's column, from just behind the image to as far
 * before it as the body is tall.
 */
const TILT = Math.PI / 6;
export function hidesFire(x: number, z: number, r: number, h: number): boolean {
	const door = PLACES.door;
	const across = (x - door[0] - (z - door[2])) / Math.SQRT2;
	const toward = (x - door[0] + (z - door[2])) / Math.SQRT2;
	const image = door[1] / Math.tan(TILT);
	return Math.abs(across) < 0.4 + r && toward > image - 0.9 - r && toward < image + 0.5 + h / Math.tan(TILT);
}

/** The ground's height under a foot: the slabs' top, or the earth. */
export const groundAt = (x: number, z: number) => (slabAt(x, z, -0.06) ? FLOOR : Math.max(heightAt(x, z), -0.02));

/**
 * The ground under each foot. A planted foot stands on the ground that is under it: on the slab's top, in the
 * pool's floor, on the path, to the millimetre. A foot in the air goes from the height it left to the height it
 * is coming down on over its swing (the slabs stand a step above the earth: swung over a slab's edge it climbs or
 * drops that step in the air, not in one frame and not after it has landed), so it arrives on the ground and not
 * above or in it. The body above takes its height from these.
 */
class Footing {
	y: number[];
	/** The ground each foot left, and the ground under it as it flies, eased over a frame or two. */
	private from: number[];
	private under: number[];
	private swung: number[];
	constructor(feet: { x: number; z: number }[]) {
		this.y = feet.map((f) => groundAt(f.x, f.z));
		this.from = this.y.slice();
		this.under = this.y.slice();
		this.swung = this.y.map(() => 0);
	}
	update(feet: { x: number; z: number; planted?: boolean; swing?: number; tx?: number; tz?: number; left?: number }[], dt: number): number[] {
		feet.forEach((f, i) => {
			const g = groundAt(f.x, f.z);
			if (f.planted !== false) {
				// (Come down a hair off it, or lying with no step taken: the last of the way in a frame or two.)
				this.y[i] = Math.abs(g - this.y[i]) < 0.004 ? g : ease(this.y[i], g, dt, 0.03);
				this.from[i] = this.y[i];
				this.under[i] = this.y[i];
				this.swung[i] = 0;
				return;
			}
			// (Off again the step it came down, at a run: it leaves from where it is, not from where it left before.)
			const sw = f.swing ?? 1;
			if (sw < this.swung[i] - 0.3) this.from[i] = this.y[i];
			this.swung[i] = sw;
			// (The ground where it is making for, which it knows from the moment it lifts: eased, for a landing place
			// that shifts across a slab's edge as the body changes its pace.)
			// (A short step, three frames up onto a slab, knows its ground the sooner.)
			const tau = Math.min(0.025, (f.left ?? 0) * 0.3);
			const to = groundAt(f.tx ?? f.x, f.tz ?? f.z);
			this.under[i] = tau > 1e-4 ? ease(this.under[i], to, dt, tau) : to;
			// (There by the time it lands, whenever that is: a step cut short comes down as true as a whole one.)
			this.y[i] += (this.under[i] - this.y[i]) * Math.min(1, dt / Math.max((f.left ?? 0) * 0.7, dt));
		});
		return this.y;
	}
}

/**
 * A place to put a foot down near (x, z), stepping along (ux, uz): there, if the ground is level for the foot's
 * half-length all round it; else a little further on or short of it, or to a side, at the first place where it is.
 * No foot comes down astride a slab's edge, toes on the stone and heel over the drop.
 */
const landing =
	(half: number, low: (x: number, z: number) => number) =>
	(x: number, z: number, ux: number, uz: number): P2 => {
		const level = (px: number, pz: number) => {
			const g = groundAt(px, pz);
			// (Nor on a lump of slag, or with its edge under the foot.)
			if (low(px, pz) < half + 0.005) return false;
			return (
				Math.abs(groundAt(px + ux * half, pz + uz * half) - g) < 0.012 &&
				Math.abs(groundAt(px - ux * half, pz - uz * half) - g) < 0.012 &&
				Math.abs(groundAt(px - uz * half, pz + ux * half) - g) < 0.012 &&
				Math.abs(groundAt(px + uz * half, pz - ux * half) - g) < 0.012
			);
		};
		if (level(x, z)) return [x, z];
		for (const k of [1, -1, 2, -2, 3]) {
			const d = k * (half + 0.012);
			if (level(x + ux * d, z + uz * d)) return [x + ux * d, z + uz * d];
		}
		for (const k of [1, -1, 2, -2]) {
			const d = k * (half + 0.012);
			if (level(x - uz * d, z + ux * d)) return [x - uz * d, z + ux * d];
		}
		return [x, z];
	};

type Run<T = void> = Generator<void, T, void>;
export type Spot = { x: number; z: number; face: number };

// ---------------------------------------------------------------- moving a body

export type MoverCfg = { r: number; top: number; accel: number; decel: number; omega: number; alpha: number };
const CREEP = 0.22;

/** The most speed of a step backward or to the side, m/s. */
const BACK_STEP = 0.45;
export class Mover {
	v = 0;
	omega = 0;
	vx = 0;
	vz = 0;
	path: P2[] | null = null;
	private cum: number[] = [];
	private prog = 0;
	private total = 0;
	face: number | null = null;
	private vmax = 0;
	/** How long it has been refused its next step. */
	blocked = 0;
	private tight = 0;
	private leapT = 0;
	private leapV = 0;

	constructor(
		public x: number,
		public z: number,
		public h: number,
		readonly cfg: MoverCfg,
	) {}

	go(path: P2[], face: number | null, vmax: number) {
		this.path = path;
		this.sidling = false;
		this.cum = [0];
		for (let i = 1; i < path.length; i++) this.cum.push(this.cum[i - 1] + Math.hypot(path[i][0] - path[i - 1][0], path[i][1] - path[i - 1][1]));
		this.total = this.cum[this.cum.length - 1];
		this.prog = 0;
		this.face = face;
		this.vmax = Math.min(vmax, this.cfg.top);
		this.blocked = 0;
	}
	/** Turns on the spot to `face`: the short way round, or the way told (`dir` 1 or -1, as the heading counts). */
	turn(face: number, dir = 0) {
		this.face = face;
		this.dir = dir;
	}
	private dir = 0;
	/** The fastest it may turn just now (close quarters: a long body turns with care). */
	turnCap = Infinity;
	/** A few steps straight to `to` without turning that way first (back, or to the side), coming round to `face` as it goes. */
	sidle(to: P2, face: number, vmax: number) {
		this.go([[this.x, this.z], to], face, vmax);
		this.sidling = true;
	}
	private sidling = false;
	/**
	 * Through a run of poses in close quarters (nav.ts `poseSearch`): to each in a straight line whichever way the
	 * body is heading (forward, back or to the side), coming round to its heading on the way; a pose at the place it
	 * already is, is a turn on the spot.
	 */
	follow(poses: Pose[], vmax: number) {
		this.halt();
		this.poses = poses.length ? poses : null;
		this.at = 0;
		this.vmax = Math.min(vmax, this.cfg.top);
		this.blocked = 0;
	}
	private poses: Pose[] | null = null;
	private at = 0;
	/** What it is making for, for a trace. */
	get making(): string {
		const f = (v: number) => v.toFixed(2);
		if (this.poses) return `pose ${this.at + 1} of ${this.poses.length}: ${this.poses.slice(this.at).map((q) => `(${f(q[0])}, ${f(q[1])}, ${f(q[2])})`).join(' ')}`;
		if (this.path) return `a path, ${f(this.left)} m left`;
		return this.face === null ? 'nothing' : `facing ${f(this.face)}`;
	}
	halt() {
		this.path = null;
		this.face = null;
		this.poses = null;
	}
	/** A jump straight ahead: `dist` metres in `t` seconds. */
	leap(dist: number, t: number) {
		this.halt();
		this.leapT = t;
		this.leapV = Math.min(dist / t, this.cfg.top);
	}
	get leaping() {
		return this.leapT > 0;
	}
	get arrived() {
		return this.path === null && this.face === null && this.poses === null && this.v < 0.01;
	}
	/** Standing where it is: no path, no speed. It may still be turning on the spot. */
	get still() {
		return this.path === null && this.v < 0.02 && this.leapT <= 0 && !(this.poses && this.walking);
	}
	/** In a run of poses, with ground still to cover (not only turning). */
	private get walking(): boolean {
		const p = this.poses;
		if (!p) return false;
		for (let i = this.at; i < p.length; i++) if (Math.hypot(p[i][0] - this.x, p[i][1] - this.z) > 0.03) return true;
		return false;
	}
	/** How far there is still to walk. */
	get left() {
		return this.path ? this.total - this.prog : 0;
	}
	/** The point `ahead` metres further along the path than the body is. */
	pointAhead(ahead: number): P2 {
		return this.pointAt(this.prog + ahead);
	}
	private pointAt(s: number): P2 {
		const p = this.path as P2[];
		const q = clamp(s, 0, this.total);
		let i = 1;
		while (i < p.length - 1 && this.cum[i] < q) i++;
		const len = this.cum[i] - this.cum[i - 1] || 1;
		const t = (q - this.cum[i - 1]) / len;
		return [p[i - 1][0] + (p[i][0] - p[i - 1][0]) * t, p[i - 1][1] + (p[i][1] - p[i - 1][1]) * t];
	}
	/** Moves `prog` to the path's nearest point at or beyond where it was. */
	private project() {
		const p = this.path as P2[];
		let best = this.prog;
		let bd = Infinity;
		for (let i = 1; i < p.length; i++) {
			if (this.cum[i] < this.prog - 1e-6 || this.cum[i - 1] > this.prog + 0.7) continue;
			const ax = p[i - 1][0];
			const az = p[i - 1][1];
			const dx = p[i][0] - ax;
			const dz = p[i][1] - az;
			const len = this.cum[i] - this.cum[i - 1] || 1e-6;
			let t = ((this.x - ax) * dx + (this.z - az) * dz) / (len * len);
			t = clamp(t, Math.max(0, (this.prog - this.cum[i - 1]) / len), 1);
			const d = Math.hypot(this.x - (ax + dx * t), this.z - (az + dz * t));
			if (d < bd - 1e-9) {
				bd = d;
				best = this.cum[i - 1] + t * len;
			}
		}
		this.prog = best;
	}

	/** One step. `free`: whether the body may stand at a point, heading a way. `slow`: 0..1, to give way. */
	step(dt: number, free: (x: number, z: number, h: number) => boolean, slow = 1) {
		const c = this.cfg;
		const om = Math.min(c.omega, this.turnCap);
		let creep: number | null = null;
		let vt = 0;
		let wt = 0;
		const leaping = this.leapT > 0;
		if (leaping) {
			// In the air it goes as it was thrown; it lands with most of its speed spent.
			this.leapT -= dt;
			this.omega = 0;
			this.v = this.leapT > 0 ? this.leapV : Math.min(this.leapV, 0.45);
		} else if (this.poses) {
			const p = this.poses;
			let q = p[this.at];
			let d = Math.hypot(q[0] - this.x, q[1] - this.z);
			let e = q[2] - this.h;
			while (d < 0.025 && Math.abs(e) < 0.05 && this.at < p.length - 1) {
				q = p[++this.at];
				d = Math.hypot(q[0] - this.x, q[1] - this.z);
				e = q[2] - this.h;
			}
			if (d < 0.012 && Math.abs(e) < 0.02 && Math.abs(this.omega) < 0.3) this.poses = null;
			else {
				// How far there is still to go, for the speed to come down to nothing at the end and not before.
				let left = d;
				for (let i = this.at + 1; i < p.length; i++) left += Math.hypot(p[i][0] - p[i - 1][0], p[i][1] - p[i - 1][1]);
				if (d > 0.012) {
					creep = headingOf(q[0] - this.x, q[1] - this.z);
					// (Forward at a walk; backward and sideways at a careful step, whatever its hurry: no body runs
					// backward, and its feet could not keep under it.)
					const fwd = Math.abs(turnTo(this.h, creep)) < 0.8;
					vt = Math.min(fwd ? this.vmax : Math.min(this.vmax * 0.6, BACK_STEP), Math.sqrt(2 * c.decel * 0.6 * left) + 0.04, d * 8 + (this.at < p.length - 1 ? 0.25 : 0.02)) * slow;
					// It comes round as it goes, to be heading that way as it gets there.
					const t = d / Math.max(this.v, 0.15);
					wt = clamp(e / Math.max(t, 0.12), -om, om);
				} else wt = clamp(e * 6, -om, om);
			}
		} else if (this.path) {
			this.project();
			const end = this.path[this.path.length - 1];
			const dEnd = Math.hypot(end[0] - this.x, end[1] - this.z);
			if (this.sidling || (this.total - this.prog < CREEP && dEnd < CREEP * 1.6)) {
				// The last steps: straight onto the mark, turning to face the way it will stand.
				if (dEnd < 0.015) {
					this.path = null;
					this.sidling = false;
				} else {
					creep = headingOf(end[0] - this.x, end[1] - this.z);
					vt = Math.min(this.vmax * (this.sidling ? 1 : 0.6), Math.abs(turnTo(this.h, creep)) < 0.8 ? Infinity : BACK_STEP, dEnd * 4 + 0.015) * slow;
					wt = clamp(turnTo(this.h, this.face ?? creep) * 5, -om, om);
				}
			} else {
				const look = this.tight > 0 ? 0.12 : clamp(0.26 + 0.42 * this.v, 0.2, 0.75);
				const tgt = this.pointAt(this.prog + look);
				const want = headingOf(tgt[0] - this.x, tgt[1] - this.z);
				const e = turnTo(this.h, want);
				wt = clamp(e * 5.5, -om, om);
				// It turns toward its way before it goes, and slows where the way bends ahead.
				const align = clamp(1 - (Math.abs(e) - 0.3) / 0.75);
				const far = this.pointAt(this.prog + look + 0.5);
				const bend = Math.hypot(far[0] - tgt[0], far[1] - tgt[1]) > 0.05 ? Math.abs(turnTo(want, headingOf(far[0] - tgt[0], far[1] - tgt[1]))) : 0;
				const corner = 1 - 0.5 * clamp(bend / 1.2);
				const brake = Math.sqrt(2 * c.decel * 0.8 * Math.max(0, this.total - this.prog - CREEP * 0.6)) + this.vmax * 0.25;
				vt = Math.min(this.vmax * align * corner, brake) * slow * (this.tight > 0 ? 0.55 : 1);
			}
		} else if (this.face !== null) {
			const e = turnTo(this.h, this.face);
			if (Math.abs(e) < 0.02 && Math.abs(this.omega) < 0.25) this.face = null;
			// (Told to go the long way round: that way until the short way is the same way.)
			else wt = this.dir !== 0 && Math.sign(e) !== this.dir ? this.dir * om : clamp(e * 5, -om, om);
			if (this.face === null) this.dir = 0;
		}
		// A body going one way at speed does not go another in a step: asked to (a new mark behind it, a step back
		// out of the robot's way), it pulls up along the way it was going first, its feet under it, and then goes.
		let carry: number | null = null;
		if (!leaping && this.v > 0.3) {
			const was = Math.hypot(this.vx, this.vz);
			if (was > 0.3) {
				const going = headingOf(this.vx, this.vz);
				if (Math.abs(turnTo(going, creep ?? this.h + this.omega * dt)) > 0.7) {
					carry = going;
					vt = 0;
				}
			}
		}
		if (!leaping) {
			this.omega += clamp(wt - this.omega, -c.alpha * dt, c.alpha * dt);
			this.v += clamp(vt - this.v, -c.decel * (carry === null ? 1 : 1.6) * dt, c.accel * dt);
			if (this.v < 1e-4) this.v = 0;
		}
		// The turn and the step are taken together if the body fits where they leave it; else whichever of them it
		// does fit; else neither, and it stands.
		const h2 = leaping ? this.h : this.h + this.omega * dt;
		const turning = h2 !== this.h;
		this.tight = Math.max(0, this.tight - dt);
		if (this.v > 0) {
			const d = dirOf(carry ?? creep ?? h2);
			const nx = this.x + d[0] * this.v * dt;
			const nz = this.z + d[1] * this.v * dt;
			if (free(nx, nz, h2)) {
				this.vx = d[0] * this.v;
				this.vz = d[1] * this.v;
				this.x = nx;
				this.z = nz;
				this.h = h2;
				this.blocked = 0;
				return;
			}
			// Refused: stand, keep closer to the planned line for a while, and let the routine think again. (It may
			// still come round to its way where it stands.)
			this.v = 0;
			this.leapT = 0;
			this.blocked += dt;
			this.tight = 1;
			if (turning && free(this.x, this.z, h2)) this.h = h2;
			else this.omega = 0;
		} else if (turning) {
			if (free(this.x, this.z, h2)) {
				this.h = h2;
				if (!this.path) this.blocked = 0;
			} else {
				this.omega = 0;
				this.blocked += dt;
			}
		}
		this.vx = 0;
		this.vz = 0;
	}
}

// ---------------------------------------------------------------- the two of them

/** 1 inside a..b, easing over `e` at each end. */
const span = (x: number, a: number, b: number, e = 0.2) => smooth(a, a + e, x) * (1 - smooth(b - e, b, x));
const bump = (x: number, at: number, w: number) => Math.exp(-((x - at) ** 2) / (w * w));
const SCRATCH: M4[] = [];
/**
 * The robot's arm poses are places (rig.ts `Reach`: the hand's and the elbow's, in the body's frame, written for the
 * right arm). `arm` gives the places a set of joint angles puts them at, for a pose first written so; `reach` is a
 * hand place with the elbow out, a little back and down (or to the side of the arm `pole` points); `mixArm` goes from
 * one to another in a straight line, which the two-bone solve then makes an arm of.
 */
const arm = (pitch: number, spread: number, bend: number, twist = 0): Reach => armPlaces({ pitch, spread, bend, twist });
const reach = (x: number, y: number, z: number, pole: V3 = POLE): Reach => elbowAt(1, [x, y, z], pole);
const mixArm = (a: Reach, b: Reach, k: number): Reach => ({ hand: lerp3(a.hand, b.hand, k), elbow: lerp3(a.elbow, b.elbow, k) });
const IDENT = translate(0, 0, 0);

abstract class Walker {
	mover: Mover;
	grid: Grid;
	stepper: Stepper;
	r: Rng;
	run: Run | null = null;
	/** The one-shot act playing now, how far in it is, and how long it lasts. */
	act = '';
	actT = 0;
	actDur = 1;
	/** What it is looking at, if anything, and how much. */
	gaze: V3 | null = null;
	private gazeUntil = 0;
	blinkAt = 2;
	blink = 0;
	/** How long the blink now begun takes to shut and open (`blinkGap`). */
	blinkLen = 0.16;
	/** At its story mark and waiting. */
	ready = false;
	footing: Footing;
	/** Counts what it has done, for the check's report. */
	done: Record<string, number> = {};
	failed = 0;
	lastPoke = -1e9;

	constructor(
		readonly sim: Sim,
		readonly cfg: MoverCfg,
		at: Spot,
		feet: [number, number][],
		seed: number,
	) {
		this.mover = new Mover(at.x, at.z, at.face, cfg);
		this.grid = new Grid(cfg.r, 0.08, sim.solids);
		this.stepper = new Stepper(feet.map(([fwd, side]) => ({ fwd, side })), { x: at.x, z: at.z, h: at.face, vx: 0, vz: 0, omega: 0 });
		this.footing = new Footing(this.stepper.feet);
		this.r = rng(seed);
		this.land = landing(cfg.r > 0.3 ? 0.07 : 0.03, (x, z) => sim.lowField.at(x, z));
	}
	/** Where a foot of its size may come down (level ground, off the lumps). */
	protected readonly land: (x: number, z: number, ux: number, uz: number) => P2;
	abstract other(): Walker;
	abstract life(): Run;
	/** Gets it on its feet and able to walk. */
	abstract rise(): Run;
	/** Awake and up to being disturbed. */
	get awake() {
		return true;
	}
	/** Whether it gets out of the other's way when the other walks at it. */
	get yields() {
		return false;
	}
	count(what: string) {
		this.done[what] = (this.done[what] ?? 0) + 1;
	}

	/** Whether this body may stand at (x, z) heading `h`: its circle clear of every footprint and of the other one's. */
	free(x: number, z: number, _h: number): boolean {
		if (!clear(x, z, this.cfg.r, this.sim.solids)) return false;
		const o = this.other().mover;
		const need = this.cfg.r + o.cfg.r + 0.03;
		const d = Math.hypot(x - o.x, z - o.z);
		// Never nearer than touching, unless the step takes it away.
		return d >= need || d > Math.hypot(this.mover.x - o.x, this.mover.z - o.z);
	}
	/** The other one as a plan sees it: what a way goes round, and what a goal must be clear of to be walked to while it stands there. */
	planDiscs(): Disc[] {
		const o = this.other().mover;
		return [{ x: o.x, z: o.z, r: this.cfg.r + o.cfg.r + 0.05 }];
	}
	/** Whether a spot can be stood on now: clear, and not where the other stands or is going. */
	/** How tall it stands, for what it hides behind it on the picture. */
	get tall(): number {
		return 1.05;
	}
	/** Standing where it hides the fire's image in the water, while there is one (`Sim.mirror`). */
	get inMirror(): boolean {
		return this.sim.mirror && hidesFire(this.mover.x, this.mover.z, this.cfg.r, this.tall);
	}
	private mirrorFor = 0;
	/** Out of the fire's image: to the nearest open ground that does not hide it. */
	*clearMirror(): Run {
		const m = this.mover;
		const to = this.grid.refuge([m.x, m.z], this.planDiscs(), (x, z) => !hidesFire(x, z, this.cfg.r + 0.05, this.tall) && this.open({ x, z }), 5);
		this.count('clearMirror');
		if (!to || !(yield* this.goTo(to[0], to[1], null, this.cfg.r > 0.3 ? 0.5 : 0.9))) yield* this.wait(1.5);
	}
	open(s: { x: number; z: number }): boolean {
		if (!clear(s.x, s.z, this.cfg.r, this.sim.solids)) return false;
		// Nobody settles in the fire's mirror image.
		if (this.sim.mirror && hidesFire(s.x, s.z, this.cfg.r, this.tall)) return false;
		const o = this.other();
		const need = this.cfg.r + o.cfg.r + 0.05;
		// The other one standing there shuts it, unless it is one that will move over when it sees us coming.
		if (Math.hypot(s.x - o.mover.x, s.z - o.mover.z) < need && o.mover.still && !o.yields) return false;
		const g = o.mover.path;
		if (g && Math.hypot(s.x - g[g.length - 1][0], s.z - g[g.length - 1][1]) < need) return false;
		return true;
	}

	*wait(sec: number): Run {
		const until = this.sim.time + sec;
		while (this.sim.time < until) yield;
	}
	/** Plays a one-shot act to its end. */
	*play(name: string, dur: number): Run {
		this.act = name;
		this.actT = 0;
		this.actDur = dur;
		if (name === 'enter') this.sim.emit({ kind: 'key', x: this.mover.x, z: this.mover.z, time: this.sim.time + 0.36, strength: 1 });
		while (this.actT < dur) yield;
		this.act = '';
	}
	/** Starts an act and leaves it running (the caller ends it by starting another or calling `rest`). */
	hold(name: string, dur = 1e9) {
		if (this.act === name) return;
		this.act = name;
		this.actT = 0;
		this.actDur = dur;
	}
	rest() {
		this.act = '';
	}
	/** Turns on the spot to face `h`. */
	*turnTo(h: number): Run {
		yield* this.rise();
		this.mover.turn(h);
		while (this.mover.face !== null) yield;
	}
	/**
	 * Walks to (x, z) and faces `face` there. False if there is no way, or the way stayed shut: the caller picks
	 * something else. It plans again when its step is refused (the other one stood in the way).
	 */
	*goTo(x: number, z: number, face: number | null, speed: number): Run<boolean> {
		yield* this.rise();
		const m = this.mover;
		if (Math.hypot(x - m.x, z - m.z) < 0.03) {
			if (face !== null) yield* this.turnTo(face);
			return true;
		}
		let why = 'stopped four times on the way';
		let waited = 0;
		for (let tries = 0; tries < 4; tries++) {
			// A standing body is planned round; a walking one will have gone by then, unless it has already blocked us.
			const p = this.plan(x, z, this.other().mover.still || tries > 0);
			if (!p) {
				if (!this.grid.path([m.x, m.z], [x, z], [])) {
					why = 'no way at all';
					break;
				}
				// The other one stands in the only way: wait for it to move on, as one does, before thinking of something else.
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
			if (m.still && tries === 0) yield* this.windUp(p);
			m.go(p, face, speed);
			while (!m.arrived && m.blocked < (this.other().yields ? 3.5 : 0.6)) yield;
			if (m.arrived) return true;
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
	/** The last walks given up, said in words: what the nav check prints. */
	gaveUp: string[] = [];
	/** Things it would rather not walk through, though it can: planned round when there is a way round. */
	protected soft(): Disc[] {
		return [];
	}
	/** A way to (x, z) from where it is: round the other one if `roundOther`, and round what is `soft` if it can. */
	plan(x: number, z: number, roundOther: boolean): P2[] | null {
		const m = this.mover;
		const hard = roundOther ? this.planDiscs() : [];
		const soft = this.soft();
		if (soft.length) {
			const p = this.grid.path([m.x, m.z], [x, z], hard.concat(soft));
			if (p) return p;
		}
		const p = this.grid.path([m.x, m.z], [x, z], hard);
		// No way round the other one, but it is one that moves over: walk at it, and it will.
		if (!p && roundOther && this.other().yields) return this.grid.path([m.x, m.z], [x, z], []);
		return p;
	}
	/** Looks at a point for a while. */
	/** What a body does before the first step of a walk along `path` (nothing, unless it says so). */
	protected *windUp(_path: P2[]): Run {}
	look(at: V3 | null, sec = 1.5) {
		this.gaze = at;
		this.gazeUntil = this.sim.time + sec;
	}
	protected upkeep(dt: number) {
		// Stopped in the fire's mirror image (the fire came up, or the water did, where it already was): it moves out.
		this.mirrorFor = this.inMirror && this.mover.still && this.sim.story.phase === 'none' ? this.mirrorFor + dt : 0;
		if (this.mirrorFor > 1.2) {
			this.mirrorFor = -4;
			this.interrupt(this.clearMirror());
		}
		if (this.act) this.actT += dt;
		if (this.gaze && this.sim.time > this.gazeUntil) this.gaze = null;
		// Blinks: a quick shut and open, now and then twice.
		const t = this.sim.time;
		if (t > this.blinkAt + this.blinkLen) [this.blinkAt, this.blinkLen] = this.blinkGap(t);
		this.blink = t >= this.blinkAt ? Math.sin((Math.PI * (t - this.blinkAt)) / this.blinkLen) : 0;
	}
	/** When the next blink begins (the last has just ended at `t`) and how long it takes. */
	protected blinkGap(t: number): [number, number] {
		return [t + (this.r() < 0.2 ? 0.12 : 1.6 + 4.5 * this.r()), 0.16];
	}
	/** Drops what it is doing and starts `first` (then its life goes on). */
	interrupt(first?: Run) {
		this.mover.halt();
		this.rest();
		this.ready = false;
		const self = this;
		this.run = (function* (): Run {
			if (first) yield* first;
			yield* self.life();
		})();
	}
	protected advance() {
		if (!this.run) this.run = this.life();
		const run = this.run;
		const n = run.next();
		// (A routine may have put another in its own place while it ran.)
		if (n.done && this.run === run) this.run = this.life();
	}
}

// ---------------------------------------------------------------- the robot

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
 * barrel from the eye.
 */
export const ROBOT_ACTS: Record<string, { dur: number; hands: 'lead' | 'right' | 'both' | 'none'; spot?: 'terminal' | 'gauge' | 'kettle' }> = {
	type: { dur: 2, hands: 'none' },
	enter: { dur: 0.5, hands: 'lead', spot: 'terminal' },
	glance: { dur: 1.4, hands: 'none' },
	read: { dur: 1.4, hands: 'none' },
	think: { dur: 1.6, hands: 'lead' },
	gaugeLook: { dur: 1.3, hands: 'lead', spot: 'gauge' },
	gaugeTap: { dur: 1.5, hands: 'lead', spot: 'gauge' },
	ack: { dur: 1, hands: 'none' },
	nod: { dur: 0.8, hands: 'none' },
	kettlePeer: { dur: 1.6, hands: 'none' },
	kettleLid: { dur: 2.6, hands: 'right', spot: 'kettle' },
	peer: { dur: 2.4, hands: 'none' },
	lookUp: { dur: 2.6, hands: 'lead' },
	wave: { dur: 1.4, hands: 'lead' },
	startle: { dur: 0.5, hands: 'lead' },
	storyKey: { dur: 1.5, hands: 'lead', spot: 'terminal' },
	toFox: { dur: 1.5, hands: 'none' },
	watch: { dur: 1.5, hands: 'none' },
	awe: { dur: 1.5, hands: 'both' },
	cheer: { dur: 2.5, hands: 'both' },
	powerDown: { dur: 2.6, hands: 'none' },
	powerUp: { dur: 2.3, hands: 'none' },
	stretch: { dur: 1.5, hands: 'both' },
	rainLook: { dur: 2.6, hands: 'lead' },
	wipe: { dur: 1.8, hands: 'lead' },
	handOut: { dur: 1.9, hands: 'lead' },
	peek: { dur: 2, hands: 'lead' },
};
/** The kettle's knob (the lid's top), and how far a hand's middle rides over what it holds. */
const KNOB: V3 = [STOVE[0], STOVE[1] + 0.63, STOVE[2]];
const GRIP = 0.06;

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
	private acc = 0;
	private key = 0;
	/** For the ear (SOUND lane): the last key each hand was told to land on (`typedKey`'s `id`). */
	private beatWas = [-1, -1];
	private prevHp = 0;
	/** In this rain it has gone to stand in the dry (it does not always). */
	sheltering = false;
	private wasDown = [true, true];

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
	*idle(sec: number): Run {
		this.rest();
		const until = this.sim.time + sec;
		while (this.sim.time < until) {
			if (this.r() < 0.012) this.look(this.sim.randomSight(this.mover), 1 + this.r());
			yield;
		}
	}
	/** The errand it last went on: not the same one twice running. */
	private last = '';
	*errand(which: 'gauge' | 'kettle' | 'puddle' | 'edge'): Run {
		const s = SPOTS[which];
		if (!this.open(s) || !(yield* this.goTo(s.x, s.z, s.face, 0.52))) {
			yield* this.idle(0.8);
			return;
		}
		this.count(which);
		if (which === 'gauge') {
			yield* this.play('gaugeLook', 1.3);
			yield* this.play('gaugeTap', 1.5);
			yield* this.play('nod', 0.9);
		} else if (which === 'kettle') {
			yield* this.play('kettlePeer', 1.6);
			yield* this.play('kettleLid', 2.6);
			yield* this.play('nod', 0.8);
		} else if (which === 'puddle') {
			yield* this.play('peer', 2.4 + this.r());
			yield* this.play('wave', 1.3);
		} else {
			yield* this.play('lookUp', 2.6 + this.r());
			yield* this.idle(0.8 + this.r());
		}
	}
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
	*nightPart(): Run {
		const sim = this.sim;
		if (!this.down) {
			const s = SPOTS.firebox;
			const at = Math.hypot(this.mover.x - s.x, this.mover.z - s.z) < 0.1;
			if (!at && this.open(s)) yield* this.goTo(s.x, s.z, s.face, 0.5);
			if (!sim.isNight) return;
			yield* this.play('nod', 0.8);
			yield* this.play('powerDown', 2.6);
			this.down = true;
			this.count('powerDown');
		}
		// A new story wakes it by interrupting; otherwise it sleeps till dawn.
		while (sim.isNight) yield;
		yield* this.rise();
		yield* this.play('stretch', 1.5);
		// First thing: how did the pressure hold overnight?
		if (!sim.raining && sim.story.phase === 'none' && this.r() < 0.75) {
			this.last = 'gauge';
			yield* this.errand('gauge');
		}
	}
	/** Its part in the fire story: to the terminal, a struck key, the look at the fox, the turn to the fire, arms up. */
	*storyPart(): Run {
		const st = this.sim.story;
		const t = SPOTS.terminal;
		yield* this.rise();
		while (st.phase === 'gather') {
			const at = Math.hypot(this.mover.x - t.x, this.mover.z - t.z) < 0.06;
			if (!at) {
				this.ready = false;
				if (!(yield* this.goTo(t.x, t.z, t.face, 0.58))) yield* this.wait(0.6);
				continue;
			}
			if (this.mover.face === null && Math.abs(turnTo(this.mover.h, t.face)) > 0.05) yield* this.turnTo(t.face);
			this.ready = true;
			yield* this.typeFor(30, () => st.phase !== 'gather');
		}
		if (st.phase !== 'run') return;
		this.count('story');
		const fox = this.sim.fox.mover;
		const door = PLACES.door;
		this.hold('storyKey', S.key + 0.45);
		while (st.s < S.key + 0.3) yield;
		this.sim.newLine();
		this.hold('toFox');
		while (st.s < S.touch) yield;
		// It starts back from the terminal as the spark leaves it, and comes round to the firebox to see it catch.
		// (Not square on: the fire is straight away from the eye, and a body turned part way shows its shoulders
		// and arms. And the steps back clear the stone straight below the door on the picture, where the fire lies
		// mirrored when there is water: `hidesFire`.)
		const a = SPOTS.back;
		const round = headingOf(door[0] - a.x, door[2] - a.z) - 0.55;
		if (this.open(a)) this.mover.sidle([a.x, a.z], round, 0.58);
		else this.mover.turn(round);
		yield* this.play('startle', 0.5);
		this.hold('watch');
		while (st.s < S.catch + 0.25) yield;
		yield* this.play('awe', S.cheer - S.catch - 0.25);
		this.hold('cheer');
		while (st.s < 6.0) yield;
		this.mover.turn(headingOf(fox.x - this.mover.x, fox.z - this.mover.z));
		while (st.s < 8.7) yield;
		yield* this.play('nod', 0.9);
		this.rest();
		// It stays to watch until the fire dies down: the day's one event.
		this.mover.turn(round + 0.25);
		while (st.phase === 'run' && st.s < S.settle + 1.2 && !this.sim.isNight && !this.sim.storm) {
			if (!this.gaze && this.r() < 0.012) this.look(this.r() < 0.6 ? [door[0], door[1], door[2] + 0.5] : [fox.x, 0.4, fox.z], 1.5 + 2 * this.r());
			yield;
		}
		st.robotDone = true;
		if (!this.sim.isNight && !this.sim.mirror && (yield* this.goTo(t.x, t.z, t.face, 0.5))) yield* this.typeFor(2.5, () => false);
	}
	/**
	 * Before it sets off: its head goes first to where it is going, and it sinks a little onto its feet; then the
	 * body follows. (Not when a walk is one of many in a hurry: the story's.)
	 */
	protected *windUp(path: P2[]): Run {
		if (this.sim.story.phase === 'run') return;
		const m = this.mover;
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
	}
	/** When it last gathered itself to set off, and when it last came to a stop. */
	private wind = -1e9;
	private stopped = -1e9;
	private wasMoving = false;
	/**
	 * A storm, and the fire is lit: it is dark but for the fire, so that is where it stands, left of the door and
	 * side on (its night place), wiping the rain off its face now and then, looking up when the sky flashes.
	 */
	*stormPart(): Run {
		const sim = this.sim;
		const s = SPOTS.firebox;
		const m = this.mover;
		const door = PLACES.door;
		yield* this.rise();
		if (Math.hypot(m.x - s.x, m.z - s.z) > 0.1 && (!this.open(s) || !(yield* this.goTo(s.x, s.z, s.face, 0.58)))) {
			yield* this.idle(1);
			return;
		}
		this.count('stormFire');
		let wipe = sim.time + 1.5 + 3 * this.r();
		let seen = sim.flashAt;
		while (sim.storm && sim.fireLit && this.calm) {
			if (sim.flashAt !== seen) {
				seen = sim.flashAt;
				this.look([m.x + 1.5, 4.5, m.z - 2.5], 1.6);
			} else if (sim.time > wipe) {
				yield* this.play('wipe', 1.8);
				wipe = sim.time + 5 + 6 * this.r();
			} else if (!this.gaze && this.r() < 0.012) this.look(this.r() < 0.6 ? [door[0], door[1], door[2] + 0.5] : [sim.fox.mover.x, 0.3, sim.fox.mover.z], 2 + 2 * this.r());
			yield;
		}
		if (!sim.storm && this.calm) yield* this.play('handOut', 1.9);
	}
	/** The first drops: it looks up, holds a hand out, and makes up its mind. */
	*rainStart(): Run {
		this.count('rainLook');
		this.mover.halt();
		yield* this.play('rainLook', 2.6);
		this.sheltering = this.r() < 0.6;
	}
	/** Stands in the dry under the machine's side until it stops, putting a hand out now and then to see. */
	*shelterPart(): Run {
		const sim = this.sim;
		const s = sim.dryPlace('robot');
		if (!s || !this.open(s) || !(yield* this.goTo(s.x, s.z, s.face, 0.6))) {
			this.sheltering = false;
			return;
		}
		this.count('shelter');
		let next = sim.time + 3 + 3 * this.r();
		while (sim.raining && this.calm && !sim.isNight) {
			if (sim.time > next) {
				yield* this.play('handOut', 1.9);
				next = sim.time + 4 + 4 * this.r();
			} else if (this.r() < 0.003) yield* this.play('wipe', 1.8);
			else if (this.r() < 0.01) this.look([this.mover.x + 2 - 4 * this.r(), 1.6 + this.r(), this.mover.z + 3], 1.5);
			yield;
		}
		if (!sim.raining) {
			yield* this.play('handOut', 1.9);
			yield* this.play('nod', 0.8);
		}
		this.sheltering = false;
	}
	/** The reader copied the line while the fire burns: a look their way (toward the eye) and a nod. */
	*ack(): Run {
		this.count('ack');
		const m = this.mover;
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
		// never pass through the crate's edge.
		const desk = 1 - smooth(0.2, 0.6, Math.hypot(m.x - SPOTS.terminal.x, m.z - SPOTS.terminal.z));
		if (desk > 0) {
			aL = mixArm(aL, ARM_KEYS, 0.9 * desk);
			aR = mixArm(aR, ARM_KEYS, 0.9 * desk);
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
		const idle = 1 - moving;
		lean += 0.012 * Math.sin(t * 1.9) * idle;
		hr += 0.02 * Math.sin(t * 0.7 + 1) * idle;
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
			this.leadR = Math.sin(m.h) + Math.cos(m.h) > -0.25;
			// (The lid is to its right at the kettle, and the last key is the right hand's.)
			if (a === 'kettleLid' || a === 'kettlePeer') this.leadR = true;
			// Both hands up (in wonder, a cheer, a stretch) and its back to the eye: its head, as wide as its shoulders,
			// hides one hand from anywhere behind it. Standing, it turns on the spot until it is no further round than its
			// barrel's own turn (`show`) can bring the rest of the way.
			const e = turnTo(m.h, -Math.PI / 4);
			if (ROBOT_ACTS[a]?.hands === 'both' && m.still && Math.abs(e) > TURN_TO_SHOW) m.turn(m.h + e - Math.sign(e) * TURN_TO_SHOW);
		}
		const ls = this.leadR ? 1 : -1;
		// An act done with the hands is done a little toward the eye: the barrel turns on its feet as far as it comfortably
		// goes (40 degrees), so that a hand is not acted behind the head or the barrel. Both hands: the shorter way round.
		// One: the way that brings that hand's side round to the eye (its back to the eye, the shorter way may be the
		// other side's; side on with that hand nearest, no way). (`k`: how far into the act.)
		const both = ROBOT_ACTS[a]?.hands === 'both';
		const toward = both ? Math.sign(cam) : ls * Math.sign(Math.round(4 * (Math.cos(m.h) - Math.sin(m.h))) / 4);
		const show = (k: number) => {
			twist += toward * Math.min(0.7, Math.abs(cam)) * k;
		};
		const lead = (to: Reach, k: number) => {
			if (this.leadR) aR = mixArm(aR, to, k);
			else aL = mixArm(aL, to, k);
		};
		/** Its body and head as they were posed last step: for a hand that goes to a place in the world, or on its own head. */
		const body = this.pose ? robotBody(this.pose) : IDENT;
		const headIn = this.pose ? robotHead(this.pose, IDENT) : IDENT;
		switch (a) {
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
				// A hand to its chin, head on one side, the aerial nodding.
				const k = span(at, 0, this.actDur, 0.35);
				keys(1 - k, 0, 0);
				lead(ARM_CHIN, k);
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
				aL = mixArm(aL, reach(0.36, 0.3, 0.45), k);
				aR = mixArm(aR, reach(0.36, 0.3, 0.45), k);
				lookFree = 0;
				break;
			}
			case 'kettleLid': {
				// A hand out to the lid, and it is lifted: steam, the lid rattles, the robot rocks back; then down again.
				const out = span(at, 0.0, this.actDur - 0.1, 0.45);
				const up = span(at, 0.55, this.actDur - 0.6, 0.2);
				this.sim.lid = 0.9 * up;
				const back = bump(at, 0.95, 0.22);
				lean += 0.22 - 0.2 * back;
				hp += -0.3 + 0.34 * back;
				aL = mixArm(aL, mixArm(reach(0.36, 0.3, 0.45), reach(0.3, 0.66, 0.5), back), clamp(out + back));
				// The right hand goes to the knob itself, wherever the lean has put the shoulder, and lifts the lid with it.
				// (Kept in front of the right shoulder: played anywhere but at the stove, or before the robot has come
				// round to it, the knob may be behind it, and a hand sent there goes through its own barrel.)
				const knob = toLocal(body, [KNOB[0], KNOB[1] + GRIP + 0.07 * up, KNOB[2]]);
				const lid: V3 = [Math.max(0.35, knob[0]), clamp(knob[1], 0.35, 0.9), clamp(knob[2], 0.2, 0.6)];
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
				const k = Math.sin(Math.PI * u) ** 0.7;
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
		const arms = [...aL.hand, ...aL.elbow, ...aR.hand, ...aR.elbow].map((x, i) => sp.a[i].to(x, dt));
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
		return this.giveWay({
			x: m.x,
			z: m.z,
			h: m.h,
			ground: this.footing.update(this.stepper.feet, dt) as [number, number],
			feet: this.stepper.feet,
			sway: this.sway,
			bob: this.bob + sp.hop.to(hop, dt) + 0.004 * Math.sin(t * 1.9) * idle,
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
	/** Its barrel where its lean and sway have it, and its shoes, as balls. */
	barrel: Ball[] = [];
	shoes: Ball[] = [];
	private readonly lean = new Give([0.0005, 0.002], 0.05);
	private readonly arms = [new Give([0.001, 0.001, 0.001, 0.001], 0.04), new Give([0.001, 0.001, 0.001, 0.001], 0.04)];
	/** How far each hand is carried up before its chest, 0 to 1 (no room for it at its side). */
	private readonly carry = [0, 0];
	/** The two arms' solvers, for the check's trace. */
	get armGives(): readonly Give[] {
		return this.arms;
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
				(p, _j, slack) => pushOut(p, BARREL_R - 0.005 + slack, walls, null),
				walls.solids.length > 0,
				shift,
			);
			if (b) [pose.lean, pose.sway] = b;
		}
		this.shoes = pose.feet.map((ft, i) => ({ p: [ft.x, pose.ground[i] + ft.y + 0.075, ft.z] as V3, r: 0.075 }));
		const body = robotBody(pose);
		// (Its head in its body's frame: what an arm is kept out of, with the barrel.)
		const headIn = robotHead(pose, IDENT);
		const fox = !alone && Math.hypot(f.mover.x - m.x, f.mover.z - m.z) < 1.9;
		const around: Around = {
			solids: near.filter((s) => s.name !== 'stove' && s.name !== 'machine'),
			// (The fox as it was a step ago: taken a little big, for where it has got to since.)
			balls: fox ? f.balls.concat(f.tailBalls).map((b) => ({ p: b.p, r: b.r + 0.02 })) : [],
			posts: [],
		};
		const limbs: Ball[] = [];
		/** The arm solved before this one (the left), in the body's frame: the right is kept out of it. */
		const others: Ball[] = [];
		const unclear = !!this.sim.plant.self;
		for (let i = 0; i < 2; i++) {
			const side = i ? 1 : -1;
			const mine = (r: Reach): Reach => (i ? r : { hand: [r.hand[0], r.hand[1], -r.hand[2]], elbow: [r.elbow[0], r.elbow[1], -r.elbow[2]] });
			const solve = (r: Reach) => (unclear ? { reach: elbowAt(side, r.hand, [r.elbow[0] - RB.shoulder[0], r.elbow[1] - RB.shoulder[1], r.elbow[2] - side * RB.shoulder[2]]), moved: 0 } : armClear(side, r, headIn, others));
			// (A key's tap is quick and small: it is added after the springs, which would swallow it, and before the arm
			// is put clear of itself, as a place: a hand dropped onto the key, not a wrist curled into the barrel.)
			const w = want[i];
			let posed = solve(mine(taps[i] ? { hand: [w.hand[0] + 0.012 * taps[i], w.hand[1] - 0.045 * taps[i], w.hand[2]], elbow: w.elbow } : w));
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
						return around.solids.some((s) => s.h > 0.3 && solidDist3(s, q) < ARM_RS[j] + 0.035) || around.balls.some((b) => Math.hypot(b.p[0] - q[0], b.p[1] - q[1], b.p[2] - q[2]) < ARM_RS[j] + b.r + 0.035);
					});
				const turned = (a: number) => hang.some((p, j) => {
					const rx = p[0] - m.x;
					const rz = p[2] - m.z;
					const q: V3 = [m.x + rx * Math.cos(a) + rz * Math.sin(a), p[1], m.z - rx * Math.sin(a) + rz * Math.cos(a)];
					return around.solids.some((s) => s.h > 0.3 && solidDist3(s, q) < ARM_RS[j] + 0.035);
				});
				const pinch = pinched(0, 0) || pinched(m.vx * 0.4, m.vz * 0.4) || (Math.abs(m.omega) > 0.2 && turned(m.omega * 0.35));
				this.carry[i] = ease(this.carry[i], pinch ? 1 : 0, dt, pinch ? 0.07 : 0.3);
				if (this.carry[i] > 0.005) posed = solve(mine(mixArm(want[i], CARRY, smooth(0, 1, this.carry[i]))));
			}
			this.cleared[i] = posed.moved;
			// (The angles are followed from step to step, so that one pose is not written two ways in two steps.)
			const arm = armAngles(side, posed.reach, this.was[i]);
			this.was[i] = { ...arm };
			// (All four angles are solved together: three eased back toward the pose under a fourth that has already gone
			// somewhere else make another arm, which may swing its forearm through the barrel in a step.)
			const at = (a: readonly number[]): V3[] => {
				const r = robotArm(body, side, { pitch: a[0], spread: a[1], bend: a[2], twist: a[3] });
				const el: V3 = [r.fore[12], r.fore[13], r.fore[14]];
				return [el, [(el[0] + r.hand[0]) / 2, (el[1] + r.hand[1]) / 2, (el[2] + r.hand[2]) / 2], r.hand];
			};
			const start = [arm.pitch, arm.spread, arm.bend, arm.twist];
			if (!alone) {
				// Out of the world and the fox, and not into itself on the way: the body's own parts push too.
				const out = (p: V3, j: number, slack: number): V3 | null => {
					const w = pushOut(p, ARM_RS[j] + slack, around, null);
					if (unclear) return w;
					const q: V3 = w ? [p[0] + w[0], p[1] + w[1], p[2] + w[2]] : p;
					const own = selfPush(toLocal(body, q), ARM_RS[j] + slack, headIn, others);
					if (!own) return w;
					const o: V3 = [body[0] * own[0] + body[4] * own[1] + body[8] * own[2], body[1] * own[0] + body[5] * own[1] + body[9] * own[2], body[2] * own[0] + body[6] * own[1] + body[10] * own[2]];
					return w ? [w[0] + o[0], w[1] + o[1], w[2] + o[2]] : o;
				};
				const give = this.arms[i];
				const a = give.fit(start, [-1.2, -0.2, 0, -20], [2.8, 1.6, 2.6, 20], at, out, around.solids.length > 0 || fox, shift);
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
							let back = posed.reach;
							for (const k of [0, 0.25, 0.5, 0.75]) {
								const c = armClear(side, mixArm(got, posed.reach, k), headIn, others).reach;
								if (armRoom(side, c, headIn, others) >= -0.002) {
									back = c;
									break;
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
			pts.forEach((p, j) => limbs.push({ p, r: ARM_RS[j] }));
			if (!i) for (let j = 0; j < 3; j++) others.push({ p: toLocal(body, pts[j]), r: ARM_RS[j] });
		}
		this.limbs = limbs;
		// (Its barrel, its head and its ears: what a tail lifted behind a fox is up against when it comes up close.)
		const head = robotHead(pose, body);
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
		// (Nor its barrel into any part of the fox, wherever the fox's head has got to; nor its arms, which hang
		// wider than its barrel, into the fox's trunk: it passes a fox as one passes a dog, with room for its hands.)
		const room = (px: number, pz: number) => f.balls.reduce((least, b, i) => Math.min(least, Math.hypot(px - b.p[0], pz - b.p[2]) - b.r - (i >= 3 ? ARMS_OUT : BARREL_R)), Infinity);
		const will = room(x, z);
		if (!(will >= 0.05 || will > room(this.mover.x, this.mover.z) + 1e-5)) return false;
		// (Nor on into a tail that is squeezed against it with nowhere to go: it waits the moment the tail takes to
		// lift out of its way, as the fox itself does not back onto it.)
		if (f.tail.deep > 0.002 && this.mover.blocked < 0.8) {
			const tail = (px: number, pz: number) => f.tailBalls.reduce((least, b) => Math.min(least, Math.hypot(px - b.p[0], pz - b.p[2]) - b.r - BARREL_R), Infinity);
			const t = tail(x, z);
			if (t < 0.02 && t < tail(this.mover.x, this.mover.z) - 1e-5) return false;
		}
		return true;
	}
	override planDiscs(): Disc[] {
		const d = super.planDiscs();
		const f = this.sim.fox;
		// (The fox's head is out ahead of its circle, or laid to one side: that is gone round as well.)
		if (f && f.balls.length && !this.sim.plant.narrow) d.push({ x: f.balls[1].p[0], z: f.balls[1].p[2], r: this.cfg.r + 0.25 });
		return d;
	}
}

// ---------------------------------------------------------------- the fox

/** An arm carried: the hand up before the chest, clear of a desk's top (its pitch, spread and bend). */
const CARRY = arm(0.85, 0.4, 1.25);

/** The room a fox's spine keeps from things as it goes (its body sways a hand's breadth as it walks), and as it turns on the spot or steps with care. */
const BODY_GAP = 0.07;
const TURN_GAP = 0.03;
/** The room a search for its steps keeps: the turning gap and what its quick measure of room may be out by. */
const SEARCH_GAP = TURN_GAP + 0.03;
/** How far from its middle the robot's hanging hands reach as it walks. */
const ARMS_OUT = 0.47;
/** The thick of a tail held straight out behind: how far behind its middle, and its radius there. */
const TAIL_SWEEP: [number, number][] = [
	[0.47, 0.1],
	[0.64, 0.09],
];
/** A tail held up, a brush over its back: its swing at the root and the two joints, and their lifts. */
const TAIL_UP = [0, 0, 0, 1.35, 0.2, 0.2];
/** Breaths a second asleep: slow and deep (awake it breathes quicker, quicker still after a run). */
const SLEEP_BREATH = 0.28;
/** The ways a tail may lie out from its root: straight behind, or swung round to a side so far. */
const TAIL_WAYS = [0, 1.25, -1.25, 1.8, -1.8];
/** A lying tail, as places down it from its root and the room each needs. */
const TAIL_LIE: [number, number][] = [
	[0.16, 0.11],
	[0.34, 0.12],
	[0.52, 0.09],
	[0.64, 0.05],
];
type Posture = 'stand' | 'sit' | 'lie' | 'curl';
const ORDER: Posture[] = ['stand', 'sit', 'lie', 'curl'];
/** Where the paws rest in each posture: [forward, right] of the middle; left fore, right fore, left hind, right hind. */
const HOMES: Record<Posture, P2[]> = {
	stand: FX.feet as P2[],
	sit: [[0.17, -0.06], [0.17, 0.06], [-0.07, -0.1], [-0.07, 0.1]],
	lie: [[0.36, -0.065], [0.36, 0.065], [-0.05, -0.13], [-0.05, 0.13]],
	curl: [[0.2, -0.1], [0.24, 0.04], [-0.02, -0.12], [-0.06, 0.1]],
};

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
	private *ease(): Run {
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
		const b = this.grid.bounds;
		if (x < b.x0 + 0.12 || x > b.x1 - 0.12 || z < b.z0 + 0.12 || z > b.z1 - 0.12) return -1;
		const rm = this.sim.robot.mover;
		const c = Math.cos(h);
		const s = Math.sin(h);
		let room = Infinity;
		for (const [d, r] of FOX_SPINE) {
			const px = x + c * d;
			const pz = z - s * d;
			// (As the step's own test has it, `free`: a gap from what stands as high as its body and from the robot;
			// off the footprint of what lies lower.)
			room = Math.min(room, this.sim.wallField.at(px, pz) - r, Math.hypot(px - rm.x, pz - rm.z) - BARREL_R - r);
			// (Its feet, under its chest and its hips, with a little to spare for the measure.)
			if (Math.abs(d) <= 0.2) room = Math.min(room, this.sim.lowField.at(px, pz) - r - 0.02 + SEARCH_GAP);
		}
		return room;
	};
	/** What a pose costs besides its length: a tail with nowhere to lie straight, and close quarters. */
	private tailCost = (x: number, z: number, h: number): number => {
		const c = Math.cos(h);
		const s = Math.sin(h);
		let cost = 0;
		for (const d of [-0.5, -0.7, -0.88]) cost += Math.max(0, 0.16 - this.sim.wallField.at(x + c * d, z - s * d)) * 4;
		return cost;
	};
	/**
	 * The room the thick of its tail has behind it at a pose, held straight: what a turn sweeps round. (Its last
	 * third bends and lifts out of the way.)
	 */
	private tailSweep = (x: number, z: number, h: number): number => {
		const rm = this.sim.robot.mover;
		const c = Math.cos(h);
		const s = Math.sin(h);
		let room = Infinity;
		for (const [d, r] of TAIL_SWEEP) {
			const px = x - c * d;
			const pz = z + s * d;
			room = Math.min(room, this.sim.wallField.at(px, pz) - r, Math.hypot(px - rm.x, pz - rm.z) - BARREL_R - r);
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
	/** The room a tail has at a pose, lying out from its root swung so far round from straight behind. */
	private tailRoom(x: number, z: number, h: number, swing: number, lie: readonly (readonly [number, number])[] = TAIL_LIE): number {
		const rm = this.sim.robot.mover;
		const bx = x - Math.cos(h) * 0.29;
		const bz = z + Math.sin(h) * 0.29;
		const c = -Math.cos(h + swing);
		const s = Math.sin(h + swing);
		let room = Infinity;
		for (const [d, r] of lie) {
			const px = bx + c * d;
			const pz = bz + s * d;
			room = Math.min(room, this.sim.wallField.at(px, pz) - r, Math.hypot(px - rm.x, pz - rm.z) - BARREL_R - 0.05 - r);
		}
		return room;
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
		for (let j = 2; j < pts.length; j++) lat += (pts[j][0] - m.x) * s + (pts[j][2] - m.z) * c;
		return lat / (pts.length - 2);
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
	/** How far round at the root a sitting or lying fox's tail is held, where that is further than its curl asks. */
	private curled = 0;
	private tailHold(): number {
		const m = this.mover;
		const of = (w: number) => (w !== w ? 0.03 : this.tailRoom(m.x, m.z, m.h, w));
		const now = this.tailWay;
		this.curled = 0;
		// (Round to the side it lies on already, if it will go either way: it is not asked to cross behind itself.)
		const lat = this.tailLies();
		// (Only a way it can swing round to from where it lies, with room all the way: a tail does not pass through
		// a cabinet's corner to lie along its front, nor back through a crate to trail behind again. Where no way is
		// open it goes up over its back, and comes down from there.)
		const from = now !== now ? 0 : this.tail.ang ? clamp(this.tail.ang[0] + this.tail.ang[1], -1.8, 1.8) : now;
		const open = (w: number) => {
			if (now !== now) return true;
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
	private *manoeuvre(goal: Pose | ((x: number, z: number, h: number) => boolean)): Run<Pose[] | null> {
		const m = this.mover;
		// (It stands the few steps the search takes: a moment's thought before a turn in a tight place.)
		return yield* poseSearch([m.x, m.z, m.h], this.roomFast, this.tailCost, goal, SEARCH_GAP, 1.3, 4000, this.tailSweep);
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
		let best: Pose | null = null;
		let cost = Infinity;
		for (let ring = 0; ring <= 5 && !best; ring++) {
			const n = ring ? 12 : 1;
			for (let a = 0; a < n; a++) {
				const px = x + ring * 0.1 * Math.cos((a / n) * 2 * Math.PI);
				const pz = z + ring * 0.1 * Math.sin((a / n) * 2 * Math.PI);
				if (ring && !this.grid.open(px, pz)) continue;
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
	private turnVia(h: number): void {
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
	/** The solids that are walls to it where it stands now. */
	private walls: Solid[] = [];
	/** The low things near it (a lump, a root), which its body passes over and its feet do not tread on. */
	private lows: Solid[] = [];
	/** The least room its whole length would have at a place and heading, among what is near it now. */
	roomAt(x: number, z: number, h: number, walls: readonly Solid[] = this.walls): number {
		const rm = this.sim.robot.mover;
		return foxRoom(x, z, h, walls, [{ x: rm.x, z: rm.z, r: BARREL_R, top: 1.4 }], this.sim.robot.limbs);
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
		const b = this.grid.bounds;
		if (x < b.x0 + 0.12 || x > b.x1 - 0.12 || z < b.z0 + 0.12 || z > b.z1 - 0.12) return false;
		const m = this.mover;
		// (Walking, its body sways a hand's breadth; turning where it stands, or stepping with care, it does not.)
		const gap = lerp(TURN_GAP, BODY_GAP, clamp((Math.hypot(x - m.x, z - m.z) / DT - 0.3) / 0.5));
		// (Its tail squeezed behind it with nowhere to go, it does not back onto it: no step that takes the root of its
		// tail nearer what squeezes it. For half a second, while the tail gets out of the way, up over its back; a
		// fox is not held where it stands by its own tail for longer.)
		if (this.tail.deep > 0.005 && m.blocked < 0.5 && (x - m.x) * Math.cos(m.h) - (z - m.z) * Math.sin(m.h) < -1e-4) {
			const f = this.sim.wallField;
			const was = f.at(m.x - Math.cos(m.h) * 0.3, m.z + Math.sin(m.h) * 0.3);
			const will = f.at(x - Math.cos(h) * 0.3, z + Math.sin(h) * 0.3);
			if (will < was - 1e-4 && will < 0.5) return false;
		}
		// (And squeezed by the turn it is making, it stops turning till the tail has got out of the way: lifted over
		// its back, body.ts `Give`.)
		if (this.tail.deep > 0.002 && m.blocked < 0.5 && h !== m.h && x === m.x && z === m.z) return false;
		// Each of the three is held to on its own: room made from the robot is not to be spent on a wall.
		const rm = this.sim.robot.mover;
		const post = [{ x: rm.x, z: rm.z, r: BARREL_R, top: 1.4 }];
		// (What gives way to it, it keeps off as it goes, but is not held by: the robot's hands, which are solved
		// round a fox, and its own head against a wall, which turns aside. Stood refused by those alone for a moment,
		// it goes on for a second or two and they give. Wedged between a hand and a crate with the robot waiting on
		// it to move, it would otherwise stand there for good.)
		const giving = this.sim.time < this.pastSoft;
		const limbs = giving ? [] : this.sim.robot.limbs;
		const ok = (will: number, was: () => number) => will >= gap || will > was() + 1e-5;
		if (
			!ok(foxRoom(x, z, h, this.walls, [], []), () => foxRoom(m.x, m.z, m.h, this.walls, [], [])) ||
			!ok(foxRoom(x, z, h, [], post, []), () => foxRoom(m.x, m.z, m.h, [], post, [])) ||
			!ok(foxRoom(x, z, h, this.lows, [], [], FOX_FEET) + gap, () => foxRoom(m.x, m.z, m.h, this.lows, [], [], FOX_FEET) + gap)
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
	/** The room its head, muzzle and nose would have, as they are held now, with its body at a pose: from the walls, and from the robot. */
	private headRoom(x: number, z: number, h: number): [walls: number, robot: number] {
		const m = this.mover;
		const rm = this.sim.robot.mover;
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
	private tailScratch: M4[] = [];
	/**
	 * The tail meets things: where it would lie in a solid, in the robot or under the ground it swings round its
	 * root and lifts until it is clear (the least change that clears it, eased, started a few centimetres early so
	 * it bends away before it touches), with the far lengths curling on round. It falls back as the room returns.
	 */
	private fitTail(pose: FoxPose, dt: number) {
		const sim = this.sim;
		if (sim.plant.tail) return;
		const m = this.mover;
		const rm = sim.robot.mover;
		let near = sim.bodySolids.filter((s) => solidDist(s, m.x, m.z) < 1.0);
		const robot = Math.hypot(rm.x - m.x, rm.z - m.z) < 1.5;
		this.crowded = robot || near.some((s) => s.h > 0.2);
		// ---- the head and neck first: turned aside and lifted off whatever the skull, the muzzle or the nose would be in ----
		let base = foxBones(pose, this.tailScratch);
		// (The robot's arms and its barrel where it leans: taken a little big, for the step it takes before the fox's next.)
		// (Its shoes move a good deal faster than the rest of it.)
		const limbs = robot ? sim.robot.barrel.map((b) => ({ p: b.p, r: b.r + 0.02 })).concat(sim.robot.limbs.map((b) => ({ p: b.p, r: b.r + 0.025 }))).concat(sim.robot.shoes.map((b) => ({ p: b.p, r: b.r + 0.035 }))) : [];
		const around: Around = { solids: near, balls: limbs, posts: [] };
		const moved = (Math.hypot(m.vx, m.vz) + Math.abs(m.omega) * 0.7) * dt + 0.02;
		// It looks at the robot from a head's reach: where the turn of its head would put its nose to the barrel (the
		// robot come up beside it, or its own body turning), it turns its head less, before there is anything to
		// push it back. (A nose pointed straight at a barrel is the one way a neck cannot give: back along itself.)
		let let_ = 1;
		if (robot)
			for (const k of [1, 0.75, 0.5, 0.25, 0]) {
				let_ = k;
				const f = foxHead(base.neckBase, base.chestH, base.pitch, { headYaw: pose.headYaw * k, headPitch: pose.headPitch, neck: pose.neck, headRoll: pose.headRoll, bobF: pose.bobF });
				if (Math.hypot(f.nose[0] - rm.x, f.nose[2] - rm.z) - BARREL_R - HEAD_RS[2] >= 0.07 && Math.hypot(f.hp[0] - rm.x, f.hp[2] - rm.z) - BARREL_R - HEAD_RS[0] >= 0.05) break;
			}
		this.headIn = ease(this.headIn, let_, dt, let_ < this.headIn ? 0.04 : 0.3);
		pose.headYaw *= this.headIn;
		const hd = this.head.fit(
			[pose.headYaw, pose.headPitch, pose.neck],
			[-1.6, -1, -1],
			[1.6, 1, 1],
			(a) => {
				const f = foxHead(base.neckBase, base.chestH, base.pitch, { headYaw: a[0], headPitch: a[1], neck: a[2], headRoll: pose.headRoll, bobF: pose.bobF });
				return [f.hp, [f.hp[0] + (f.nose[0] - f.hp[0]) * 0.6, f.hp[1] + (f.nose[1] - f.hp[1]) * 0.6, f.hp[2] + (f.nose[2] - f.hp[2]) * 0.6], f.nose];
			},
			(p, j, slack) => pushOut(p, HEAD_RS[j] + slack, around, groundAt(p[0], p[2]) + HEAD_RS[j] * 0.6),
			near.length > 0 || robot,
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
		const own: Around = { solids: [], balls: [ABONE.foxHips, ABONE.foxBelly, ABONE.foxChest, ABONE.foxHead].map((i) => ({ p: [this.tailScratch[i][12], this.tailScratch[i][13], this.tailScratch[i][14]] as V3, r: 0.07 })), posts: [] };
		const th = tail.fit(
			[...pose.tailYaw, ...pose.tailUp],
			[-2.6, -2.4, -2.4, -1.3, -1.3, -1.3],
			[2.6, 2.4, 2.4, 1.45, 1.45, 1.45],
			(a) => tailPoints(tb, hH, [a[0], a[1], a[2]], [a[3], a[4], a[5]]),
			(p, j, slack) => {
				const R = TAIL_RS[j] * pose.fluff + slack;
				const d = pushOut(p, R, around, groundAt(p[0], p[2]) + Math.min(R * 0.5, 0.04));
				if (j < 2) return d;
				const q: V3 = d ? [p[0] + d[0], p[1] + d[1], p[2] + d[2]] : p;
				const e = pushOut(q, R, own, null);
				return e ? (d ? [d[0] + e[0], d[1] + e[1], d[2] + e[2]] : e) : d;
			},
			near.length > 0 || robot,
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
		this.tailBalls = (tail.pts ?? []).map((p, j) => ({ p, r: TAIL_RS[j] * pose.fluff }));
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
	private effort = 0;
	private breathT = 0;
	private flick = 0;
	private glanceAt = 1;
	private airborne = false;
	private wasDown = [true, true, true, true];
	/** Where the end of its tail has lately been (the newest first): the flame's sparks hang there when it trots. */
	wake: P2[] = [];
	/** Its tail flame's size: 1, smaller in the rain. */
	flame = 1;
	/** Lying close and curled round, as it does to watch the rain. */
	snug = false;

	constructor(sim: Sim, at: Spot) {
		super(sim, { r: FX.radius, top: 2.2, accel: 3.2, decel: 4.5, omega: 4.6, alpha: 26 }, at, FX.feet, 23);
		this.lagH = [at.face, at.face, at.face];
		this.pose = this.makePose(DT);
		for (let i = 0; i < 120; i++) this.pose = this.makePose(DT);
	}
	other(): Walker {
		return this.sim.robot;
	}
	get awake() {
		return !this.asleep && this.posture !== 'curl';
	}
	get yields() {
		return !this.ready && this.sim.story.phase !== 'run' && !this.mover.leaping;
	}
	/** A moment with a voice begins now (`FoxAct`): told to the ear, which plays it on the act's clock. */
	private voice(act: FoxAct, dur: number, strength = 1, time = this.sim.time) {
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
	private waiting: { first?: Run } | null = null;
	interrupt(first?: Run) {
		if (this.airborne) this.waiting = { first };
		else super.interrupt(first);
	}
	/**
	 * Which side its tail lies round to when it sits or lies (and which way it curls): the side where the tail,
	 * laid on the ground as it will be, is in nothing; the one it has if both do.
	 */
	private fitSide(): number {
		const sim = this.sim;
		const m = this.mover;
		const rm = sim.robot.mover;
		const low = sim.bodySolids.filter((s) => s.h > FLOOR + 0.02 && solidDist(s, m.x, m.z) < 1.0);
		const near = low.filter((s) => s.h > 0.2);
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
			return this.sim.lowField.at(x, z) > 0.04;
		});
	}
	*rise(): Run {
		this.snug = false;
		if (this.posture !== 'stand') yield* this.settle('stand');
	}
	/** Full puddles: it goes round them when it can. */
	protected soft(): Disc[] {
		if (this.sim.wx.pool < 0.3) return [];
		const out: Disc[] = [];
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
			if (robotOut && k < 0.6) yield* this.follow(5 + 4 * this.r());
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

	/** Sits and looks about for `sec` seconds: at the robot, at what flies, at the pointer; a yawn, an ear turned. */
	*idleSit(sec: number, posture: Posture = 'sit'): Run {
		yield* this.settle(posture);
		const until = this.sim.time + sec;
		while (this.sim.time < until) {
			if (!this.calm && !this.ready) return;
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
	*watchFly(): Run {
		const sim = this.sim;
		const s = SPOTS.watch;
		if (!this.open(s) || !(yield* this.goTo(s.x, s.z, s.face, 0.62))) {
			yield* this.idleSit(2);
			return;
		}
		this.count('watchFly');
		yield* this.settle('sit');
		const until = sim.time + 5 + 4 * this.r();
		let pounced = false;
		while (sim.time < until && this.calm) {
			const f = sim.fly;
			this.look([f.x, f.y, f.z], 0.4);
			const dx = f.x - this.mover.x;
			const dz = f.z - this.mover.z;
			const d = Math.hypot(dx, dz);
			if (!pounced && sim.time > until - 6 && d > 0.75 && d < 1.3 && f.y < 0.55 && this.r() < 0.05) {
				// Is there room to land? Every step of the jump must be free.
				const h = headingOf(dx, dz);
				const dir = dirOf(h);
				const jump = Math.min(0.8, d - 0.3);
				let ok = true;
				for (let q = 0.05; q <= jump + 0.12; q += 0.05) if (!clear(this.mover.x + dir[0] * q, this.mover.z + dir[1] * q, this.cfg.r + 0.02, sim.solids) || Math.hypot(this.mover.x + dir[0] * q - sim.robot.mover.x, this.mover.z + dir[1] * q - sim.robot.mover.z) < this.cfg.r + RB.radius + 0.1) ok = false;
				if (ok) {
					pounced = true;
					yield* this.settle('stand');
					yield* this.turnTo(headingOf(sim.fly.x - this.mover.x, sim.fly.z - this.mover.z));
					yield* this.play('crouch', 0.75);
					this.hold('leap', 0.42);
					this.mover.leap(jump, 0.4);
					sim.fly.flee = 2.5;
					this.airborne = true;
					while (this.mover.leaping) yield;
					this.airborne = false;
					this.stepper.feet.forEach((ft) => {
						ft.planted = true;
						ft.y = 0;
						ft.swing = 0;
					});
					this.count('pounce');
					yield* this.play('land', 0.55);
					if (this.waiting) {
						const w = this.waiting;
						this.waiting = null;
						super.interrupt(w.first);
						return;
					}
					// Missed. It looks up after it.
					this.look([sim.fly.x, sim.fly.y, sim.fly.z], 1.6);
					yield* this.wait(1.2);
					yield* this.settle('sit');
				}
			}
			yield;
		}
	}
	/** Noses about: a few places, a sniff at each. */
	*sniffAbout(n: number): Run {
		this.count('sniff');
		for (let i = 0; i < n && this.calm; i++) {
			const p = this.sim.somewhere(this);
			if (!p) break;
			if (!(yield* this.goTo(p[0], p[1], null, 0.6))) continue;
			yield* this.play('sniff', 1.6 + 1.4 * this.r());
			if (this.r() < 0.4) yield* this.idleSit(1 + 1.5 * this.r(), 'stand');
		}
	}
	/**
	 * A storm, and the fire is lit: to the fire's light, down on the dry stone at the door's near side, pressed round
	 * toward the warmth. A shiver now and then; a look up when the sky flashes (the flinch and the ears are the pose's).
	 */
	*stormPart(): Run {
		const sim = this.sim;
		const s = SPOTS.hearthDry;
		const m = this.mover;
		const rm = sim.robot.mover;
		const door = PLACES.door;
		// The robot's way to its place is past the fox's: it goes first, the fox watches it go.
		const since = sim.time;
		while (sim.storm && sim.fireLit && this.calm && rm.x > s.x - 0.8 && sim.time - since < 25) {
			if (!this.gaze) this.look([rm.x, 0.8, rm.z], 1.2);
			yield* this.idleSit(0.6);
		}
		if (!sim.storm || !sim.fireLit || !this.calm) return;
		if (Math.hypot(m.x - s.x, m.z - s.z) > 0.1) {
			yield* this.rise();
			if (!this.open(s) || !(yield* this.goTo(s.x, s.z, s.face, 1.5))) {
				yield* this.idleSit(1.5);
				return;
			}
			yield* this.play('shake', 1.0);
		}
		this.count('stormFire');
		yield* this.settle('lie');
		this.snug = true;
		let seen = sim.flashAt;
		let shiver = sim.time + 2 + 4 * this.r();
		while (sim.storm && sim.fireLit && this.calm) {
			if (sim.flashAt !== seen) {
				seen = sim.flashAt;
				this.look([m.x + 1.5, 4, m.z - 2.5], 1.5);
			} else if (sim.time > shiver) {
				yield* this.play('shiver', 0.9);
				shiver = sim.time + 4 + 6 * this.r();
			} else if (!this.gaze && this.r() < 0.01) this.look(this.r() < 0.6 ? [door[0], door[1] - 0.4, door[2] + 0.4] : [rm.x, 0.9, rm.z], 2 + 2 * this.r());
			yield;
		}
		this.snug = false;
	}
	/** Sent to look at a place on the ground. */
	*investigate(x: number, z: number): Run {
		// (The nearest place to it that it can get to: not a pocket among the crates, not where the robot stands.)
		const p = this.grid.reachable([this.mover.x, this.mover.z], x, z, this.planDiscs(), 2.5);
		this.count('sent');
		yield* this.rise();
		yield* this.play('alert', 0.4);
		this.look([x, 0.1, z], 2.5);
		if (!p || !this.plan(p[0], p[1], true)) {
			// Nowhere to go for it: a long look from where it stands.
			yield* this.turnTo(headingOf(x - this.mover.x, z - this.mover.z));
			yield* this.idleSit(1.6, 'stand');
			return;
		}
		if (yield* this.goTo(p[0], p[1], null, 1.5)) {
			yield* this.play('sniff', 2.0);
			yield* this.idleSit(1.8);
		}
	}
	/** Steps out of the robot's way. */
	*makeWay(to: P2): Run {
		this.count('madeWay');
		yield* this.goTo(to[0], to[1], null, 0.9);
		const rm = this.sim.robot.mover;
		// Side on to the robot (whichever way round is the less turning), its head turned to watch it by: nose on to
		// it, its head would be back in the robot's way.
		const toIt = headingOf(rm.x - this.mover.x, rm.z - this.mover.z);
		const side = Math.abs(turnTo(this.mover.h, toIt + Math.PI / 2)) < Math.abs(turnTo(this.mover.h, toIt - Math.PI / 2)) ? toIt + Math.PI / 2 : toIt - Math.PI / 2;
		if (Math.abs(turnTo(this.mover.h, side)) > 0.5) yield* this.turnTo(side);
		this.look([rm.x, 0.9, rm.z], 2);
		yield* this.idleSit(1.5 + this.r());
	}
	/** Rain: to the dry place at a trot, a shake, and down, curled round, to watch it. Out again when it stops. */
	*shelterPart(): Run {
		const sim = this.sim;
		const s = sim.dryPlace('fox');
		if (!s) {
			// Nothing to get under: it sits it out, ears back.
			yield* this.idleSit(2);
			return;
		}
		if (Math.hypot(this.mover.x - s.x, this.mover.z - s.z) > 0.1) {
			yield* this.rise();
			if (!this.open(s) || !(yield* this.goTo(s.x, s.z, s.face, 1.5))) {
				yield* this.idleSit(2);
				return;
			}
		}
		this.count('shelter');
		yield* this.rise();
		yield* this.play('shake', 1.1);
		yield* this.settle('lie');
		this.snug = true;
		while (sim.raining && this.calm && !sim.isNight) {
			// Watching it come down.
			if (!this.gaze && this.r() < 0.02) this.look([this.mover.x + 2.5 - 3 * this.r(), 0.2 + 1.2 * this.r(), this.mover.z + 2.5], 1.5 + 2 * this.r());
			if (this.r() < 0.0012) yield* this.play('yawn', 1.9);
			else if (this.r() < 0.003) yield* this.play('shiver', 0.9);
			yield;
		}
		if (sim.raining) return;
		yield* this.wait(0.8 + 1.5 * this.r());
		this.snug = false;
		yield* this.settle('stand');
		yield* this.play('stretch', 2.3);
		yield* this.play('shake', 1.0);
		yield* this.reflect();
	}
	/** To the edge of a puddle, to look at the fox in it. */
	*reflect(): Run {
		const s = SPOTS.pool;
		if (!this.calm || !this.open(s) || !(yield* this.goTo(s.x, s.z, s.face, 0.6))) return;
		this.count('reflect');
		yield* this.play('reflect', 3.4);
		yield* this.idleSit(1.2);
	}
	*nightPart(): Run {
		const sim = this.sim;
		// By the fire, at the robot's feet; under the tree if it rains; its old nest by the stove if the hearth is taken.
		const h = SPOTS.hearth;
		const byFire = !inWater(h.x, h.z, sim.wx.pool) && this.open(h) && this.plan(h.x, h.z, true) !== null;
		const s = (sim.raining ? sim.dryPlace('fox') : null) ?? (byFire ? h : SPOTS.nest);
		const at = Math.hypot(this.mover.x - s.x, this.mover.z - s.z) < 0.1;
		if (!at) {
			const far = Math.hypot(s.x - this.mover.x, s.z - this.mover.z);
			if (!this.open(s) || !(yield* this.goTo(s.x, s.z, null, far > 1.2 ? 1.4 : 0.62))) {
				yield* this.idleSit(2);
				return;
			}
			// Round once, the way they do, before lying down.
			yield* this.turnTo(s.face + 2.4);
			yield* this.turnTo(s.face);
		}
		if (!sim.isNight) return;
		yield* this.settle('lie');
		// (No time for a yawn if the night is half gone.)
		if (sim.night > 0.9 && sim.d < 49 && this.r() < 0.6) yield* this.play('yawn', 1.9);
		yield* this.settle('curl');
		this.asleep = true;
		this.count('nightSleep');
		while (sim.isNight) yield;
		yield* this.wakeUp();
	}
	/** Its part in the fire story: to its mark before the desk; up, the tail flicked back onto the terminal; round to the fire; the tail fluffed. */
	*storyPart(): Run {
		const st = this.sim.story;
		const t = SPOTS.mark;
		while (st.phase === 'gather') {
			const at = Math.hypot(this.mover.x - t.x, this.mover.z - t.z) < 0.06;
			if (!at) {
				this.ready = false;
				const far = Math.hypot(this.mover.x - t.x, this.mover.z - t.z);
				if (!(yield* this.goTo(t.x, t.z, t.face, far > 2 ? 1.5 : 0.62))) yield* this.wait(0.6);
				continue;
			}
			if (this.posture !== 'sit') {
				yield* this.turnTo(t.face);
				yield* this.settle('sit');
			}
			this.ready = true;
			const rm = this.sim.robot.mover;
			if (!this.gaze) this.look([rm.x + 0.4, 0.75, rm.z], 1.2);
			yield;
		}
		if (st.phase !== 'run') return;
		this.count('story');
		const rm = this.sim.robot.mover;
		const door = PLACES.door;
		this.hold('watchKeys');
		while (st.s < S.stand) yield;
		this.rest();
		this.posture = 'stand';
		this.hold('tailTouch', S.catch - S.stand);
		// Its tail goes up first, a brush over its back, and comes down onto the button from above: reached straight
		// back at its own height, it would have the desk's end to go through.
		this.tail.take(TAIL_UP, Math.round((S.touch - 0.5 - st.s) / DT));
		while (st.s < S.touch + 0.6) yield;
		// Up off the terminal again, and kept up while it turns.
		this.tail.take(TAIL_UP, Math.round((S.catch + 1.5 - st.s) / DT));
		yield* this.wait(0.15);
		// Round to the firebox: a few steps out from the desk's end first, to where a fox has room to turn (between
		// the desk and the lying drum its tail would sweep through both), then round.
		// (Side on to the eye, the head turned the rest of the way: seen from behind, its own tail would hide it.)
		this.hold('watchFire');
		const out = SPOTS.markOut;
		const toDoor = headingOf(door[0] - out.x, door[2] - out.z) - 0.8;
		this.mover.follow(
			[
				[out.x, out.z, this.mover.h],
				[out.x, out.z, this.mover.h + turnTo(this.mover.h, toDoor)],
			],
			0.9,
		);
		while (st.s < S.catch + 0.2) yield;
		this.hold('fluff');
		while (st.s < 6.3) yield;
		this.hold('happy');
		const toRobot = headingOf(rm.x - this.mover.x, rm.z - this.mover.z) + 0.8;
		this.turnVia(toRobot);
		while (st.s < 8.6) yield;
		this.rest();
		yield* this.settle('sit');
		st.foxDone = true;
		this.look([rm.x, 0.9, rm.z], 2);
		yield* this.idleSit(1.5);
	}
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
		this.walls = sim.bodySolids.filter((s) => s.h > 0.2 && solidDist(s, m.x, m.z) < 1.15);
		this.lows = sim.bodySolids.filter((s) => s.h <= 0.2 && solidDist(s, m.x, m.z) < 1.15);
		m.step(dt, (x, z, h) => this.free(x, z, h), slow);
		// Walk to trot as it speeds up; back again as it slows.
		this.gaitBlend = ease(this.gaitBlend, m.v > 0.95 ? 1 : 0, dt, 0.25);
		this.pace = ease(this.pace, m.v, dt, 0.2);
		this.flame = ease(this.flame, 1 - 0.4 * clamp(sim.wx.rain * 1.6), dt, 0.8);
		const at = { x: m.x, z: m.z, h: m.h, vx: m.vx, vz: m.vz, omega: m.omega };
		if (this.airborne) {
			// In the air: the paws go with the body, fore reaching, hind trailing.
			const u = clamp(this.actT / 0.4);
			const reach = Math.sin(Math.PI * u);
			this.stepper.feet.forEach((f, i) => {
				const hm = FX.feet[i];
				const fwd = hm[0] + (i < 2 ? 0.1 * reach + 0.06 * u : -0.12 * reach + 0.04 * u);
				const c = Math.cos(m.h);
				const s = Math.sin(m.h);
				f.x = m.x + c * fwd + s * hm[1];
				f.z = m.z - s * fwd + c * hm[1];
				f.y = (i < 2 ? 0.2 : 0.24) * Math.sin(Math.PI * clamp(i < 2 ? u * 1.08 : u * 0.96 + 0.04)) ** 0.9;
				f.yaw = m.h;
				f.planted = false;
				f.swing = u;
			});
		} else this.stepper.update(dt, at, foxGait(this.gaitBlend, m.v), HOMES[this.posture], 0.24, this.posture === 'stand' ? 2.4 : 1.7, this.posture === 'stand' ? 0.035 : 0.05, this.posture === 'stand' ? this.land : undefined, this.posture === 'stand' ? 0.15 : undefined);
		if (sim.tick % 5 === 0) {
			this.wake.unshift([m.x - Math.cos(m.h) * 0.62, m.z + Math.sin(m.h) * 0.62]);
			if (this.wake.length > 5) this.wake.pop();
		}
		this.stepper.feet.forEach((f, i) => {
			if (f.planted && !this.wasDown[i] && (m.v > 0.05 || this.airborne)) {
				sim.emit({ kind: 'paw', x: f.x, z: f.z, time: sim.time, strength: clamp(0.3 + 0.4 * m.v) });
				// (A print from the fore paws only: a fox's hind paw comes down in the fore paw's print. And a fox walks a
				// line, each paw set under its middle, so the print goes on the walk line: the trail is single file.)
				if (i < 2 && !inWater(f.x, f.z, sim.wx.pool)) {
					const lat = Math.sin(m.h) * (f.x - m.x) + Math.cos(m.h) * (f.z - m.z);
					sim.print(1, f.x - Math.sin(m.h) * lat, f.z - Math.cos(m.h) * lat, f.yaw, this.stepper.defs[i].side > 0);
				}
			}
			this.wasDown[i] = f.planted;
		});
		this.pose = this.makePose(dt);
	}
	private movedOver = -1e9;

	private makePose(dt: number): FoxPose {
		const m = this.mover;
		const sim = this.sim;
		const t = sim.time;
		const feet = this.stepper.feet;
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
			if (way !== way) tu = [TAIL_UP[3], TAIL_UP[4], TAIL_UP[5]];
			else if (way) {
				ty = [way, 0, 0];
				tu = [-0.3, 0.12, 0.1];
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

		switch (a) {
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
				const room = clamp((this.sim.lowField.at(m.x + 0.3 * Math.cos(m.h), m.z - 0.3 * Math.sin(m.h)) - 0.05) / 0.2);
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
				const k = Math.sin(Math.PI * u) ** 0.6;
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
		// ---- gait: the body rides its feet ----
		const fl = (lift[0] + lift[1]) * moving;
		const hl = (lift[2] + lift[3]) * moving;
		this.bobF = ease(this.bobF, -0.012 * fl + 0.018 * trot * (lift[0] + lift[1] > 0.6 ? 1 : -0.3), dt, 0.05);
		this.bobH = ease(this.bobH, -0.012 * hl + 0.018 * trot * (lift[2] + lift[3] > 0.6 ? 1 : -0.3), dt, 0.05);
		// Each girdle tips over the leg that carries it: shoulders and hips rise and fall by themselves.
		this.roll = ease(this.roll, 0.11 * (lift[0] - lift[1]) * moving * (1 - 0.6 * trot), dt, 0.07);
		this.rollH = ease(this.rollH, 0.11 * (lift[2] - lift[3]) * moving * (1 - 0.6 * trot), dt, 0.07);
		this.rise0 = ease(this.rise0, rise, dt, 0.03);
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
			hp = lerp(hp, clamp(Math.atan2(sight[1] - 0.45, Math.hypot(dx, dz)), -0.5, 0.7), w * 0.8);
			// The ears get there first.
			earTurn = [clamp(yaw, -0.2, 0.8) * w, clamp(-yaw, -0.2, 0.8) * w];
		}
		const sp = this.sp;
		// ---- wind and thunder: ears flatten into a wind, the tail streams down it; a flash makes it duck ----
		const flash = bump(t - sim.flashAt, 0.12, 0.12) * (this.asleep ? 0.4 : 1);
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
			ground: this.footing.update(feet, dt) as [number, number, number, number],
			feet,
			bend: sp.bend.to(bend, dt),
			sit: sp.sit.to(sit, dt),
			lie: sp.lie.to(lie, dt),
			bow: sp.bow.to(bow, dt),
			hunker: sp.hunker.to(hunker, dt),
			rise: this.rise0,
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
			fluff: sp.fluff.to(fluff, dt),
			breath,
		};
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
		this.fitTail(pose, dt);
		return pose;
	}
}

// ---------------------------------------------------------------- the places

/** A spot as near (x, z) as a body of radius `r` can stand. */
function stand(x: number, z: number, face: number, r: number): Spot {
	if (clear(x, z, r + 0.01)) return { x, z, face };
	for (let d = 0.04; d < 1.2; d += 0.04)
		for (let k = 0; k < 16; k++) {
			const a = (k / 16) * Math.PI * 2;
			if (clear(x + Math.cos(a) * d, z + Math.sin(a) * d, r + 0.01)) return { x: x + Math.cos(a) * d, z: z + Math.sin(a) * d, face };
		}
	return { x, z, face };
}
/** The water that never dries (world.ts `POOLS` with a `base`), as it lies in fair weather: the lamp's pool and the small one by the post. */
const POND = POOLS.filter((h) => h.base > 0).map((h) => ({ x: h.x, z: h.z, rx: h.rx * Math.sqrt(h.base), rz: h.rz * Math.sqrt(h.base) }));
const DESK_HX = 0.575;
const DESK_HZ = 0.4;
/** The terminal's front, where the fox's tail lands: the red button beside the screen. */
export const TERMINAL_FRONT: V3 = onDesk(0.3, FLOOR + 0.62, 0.11);
/** Where the tail's tip comes to rest on it: the tip's own thickness off the face, so it touches and does not go in. */
const TAIL_TOUCH: V3 = [TERMINAL_FRONT[0] + 0.022 * Math.sin(DESK_YAW), TERMINAL_FRONT[1], TERMINAL_FRONT[2] + 0.022 * Math.cos(DESK_YAW)];
// (At the desk's end by the button, the robot being before the screen: turned away from the button it is seen part
// from the front, head and all.)
// (Far enough off the desk's end that its rump is clear of the crate while its tail reaches the terminal.)
const MARK: P2 = [onDesk(DESK_HX + FX.radius + 0.24, 0, 0.2)[0], onDesk(DESK_HX + FX.radius + 0.24, 0, 0.2)[2]];
/**
 * The named places. The robot's: at the terminal (the keyboard lies squarely before the screen, so it stands before
 * both with its back part turned to the eye: its face shows when it looks round, which it does often), under the gauges,
 * by the kettle, a step into the small puddle by the post, out at the clearing's near edge, in the firebox's glow,
 * and a step back from the terminal, where it watches the fire catch. (Where each waits out a shower is not a named
 * place: `Sim.dryPlace` finds it from the world's own shelter, water.ts `shelterAt`.) (All on the desk's side of the clearing: the desk and the broken slabs
 * before it wall the far side off, and the way round is too long for a robot with a fire to light at dusk.) The fox's: beside the robot at the desk, its story mark before the desk (tail to the terminal), the
 * warm slab, where the butterfly plays, its place before the fire at night, its nest by the stove, and the edge of the pool.
 */
/** One part of a rehearsal: an act and how long it runs; where to stand for it and which way to face (as it stands, when left out); the second to begin it at (as soon as it is there, when left out). */
export type Rehearsed = { act: string; dur: number; spot?: Spot; face?: number; at?: number };
/**
 * A rehearsal written as text: parts divided by `;`, each `[second=]act:seconds[@spot[:facing]]`, the spot one of
 * `SPOTS`' names or `x,z`. `6=stretch:2.2@gauge;wave:2@edge:1.2` is a stretch under the gauges from second 6, then
 * a wave at the clearing's edge, facing 1.2.
 */
export function rehearsal(text: string): Rehearsed[] {
	return text.split(';').filter((t) => t.trim()).map((t) => {
		const [, at, act, dur, spot, face] = /^\s*(?:([0-9.]+)=)?([A-Za-z]+):([0-9.]+)(?:@([A-Za-z]+|-?[0-9.]+,-?[0-9.]+)(?::(-?[0-9.]+))?)?\s*$/.exec(t) ?? [];
		if (!act) throw new Error(`rehearsal: "${t}" is not [second=]act:seconds[@spot[:facing]]`);
		let where: Spot | undefined;
		if (spot?.includes(',')) {
			const [x, z] = spot.split(',').map(Number);
			where = stand(x, z, Number(face ?? 0), RB.radius);
		} else if (spot) {
			where = (SPOTS as Record<string, Spot>)[spot];
			if (!where) throw new Error(`rehearsal: no spot is named ${spot}: ${Object.keys(SPOTS).join(', ')}`);
		}
		return { act, dur: Number(dur), spot: where, face: face === undefined ? undefined : Number(face), at: at === undefined ? undefined : Number(at) };
	});
}
export const SPOTS = {
	terminal: stand(ROBOT[0], ROBOT[2], Math.PI / 2 + DESK_YAW, RB.radius),
	gauge: stand(PLACES.needles[1][0] - 0.3, M.z1 + 0.15 + RB.radius + 0.22, Math.PI / 2, RB.radius),
	// (Turned part way to the eye, its right shoulder to the stove: from there its hand reaches the kettle's lid.)
	kettle: stand(STOVE[0], STOVE[2] - 0.25 - RB.radius - 0.02, -Math.PI / 2 + 0.5, RB.radius),
	puddle: stand(POND[1].x + POND[1].rx - 0.1, POND[1].z + 0.05, Math.PI - 0.25, RB.radius),
	edge: stand(-3.0, 4.2, -Math.PI / 4, RB.radius),
	// (Left of the door, on the dry stone before the gauges: from there the fire is to its right on the picture, so
	// it is seen from the side with the light on its face, and the stone below the door is left to the fire's image.)
	firebox: stand(PLACES.door[0] - 0.8, M.z1 + 0.15 + RB.radius + 0.36, headingOf(0.8, -1.07) - 0.45, RB.radius),
	// (Straight back from the keys: far enough toward the eye that it no longer covers the fire's image in the pool.)
	back: stand(onDesk(0.25, 0, 1.52)[0], onDesk(0.25, 0, 1.52)[2], 0, RB.radius),
	// (At the robot's right hand, toward the eye: when the robot looks round at it, its face shows.)
	beside: stand(FOX[0], FOX[2], -0.4, FX.radius),
	mark: stand(MARK[0], MARK[1], headingOf(MARK[0] - TERMINAL_FRONT[0], MARK[1] - TERMINAL_FRONT[2]), FX.radius),
	// (Where it steps out to from its mark to turn to the fire: straight on the way it stood, in the open.)
	markOut: stand(MARK[0] + 0.55 * (MARK[0] - TERMINAL_FRONT[0]) / Math.hypot(MARK[0] - TERMINAL_FRONT[0], MARK[1] - TERMINAL_FRONT[2]), MARK[1] + 0.55 * (MARK[1] - TERMINAL_FRONT[2]) / Math.hypot(MARK[0] - TERMINAL_FRONT[0], MARK[1] - TERMINAL_FRONT[2]), 0, FX.radius),
	warm: stand(-0.5, 3.25, -0.75, FX.radius),
	// (Before the door's near side: clear of where the robot stands, and of where it reads the gauges in the morning.
	// The robot is by it first, as a rule; if not, the fox makes way and comes back.)
	// In a storm, a step nearer the robot and the door: on stone that stays dry when the door's pool is brim-full.
	// (Its back to the fire, its head out toward the eye: lying, its head reaches further than its circle, and turned in it would be in the grate.)
	hearthDry: stand(PLACES.door[0] + 0.2, M.z1 + 0.15 + FX.radius + 0.1, -0.5, FX.radius),
	// Turned along the machine's foot: its tail lies toward the robot, not into the crates.
	hearth: stand(PLACES.door[0] + 0.6, M.z1 + 0.15 + RB.radius + 0.4, -0.3, FX.radius),
	watch: stand(-0.3, 3.8, -0.25, FX.radius),
	// (By the stove, in the pocket between it and the broken slab: warm, lit, and off every way the robot walks.)
	// Side on to the eye, so that its stretch on waking is seen from the side.
	nest: stand(STOVE[0] + 0.73, STOVE[2] - 0.03, 0.35, FX.radius),
	pool: stand(POND[0].x - 0.35, POND[0].z - POND[0].rz - 0.16, -Math.PI / 2 + 0.2, FX.radius),
} as const;

/** Where the two birds sit (world.ts `PLACES.perches`: on the hung wire, and on the catwalk's rail). */
const PERCH: V3[] = [[-3.72, 2.9, 0.89], [0.5, 3.48, -0.92]];

// ---------------------------------------------------------------- the simulation

export class Sim {
	tick = 0;
	time = 0;
	/** The second of the day, and how dark it is (0 day to 1 night). */
	d = 0;
	night = 0;
	robot: Robot;
	fox: Fox;
	story = { phase: 'none' as 'none' | 'gather' | 'run', s: -1, dusk: false, waited: 0, robotDone: true, foxDone: true, ended: -1e9 };
	private duskDay = -1;
	/** When the firebox last caught (this clock's second), or long ago: story.ts keeps it burning low from then. */
	caught = -1e9;
	/** The pointer on the ground, eased, and how much the two attend to it. */
	pointer: V3 = [0, 0, 0];
	attend = 0;
	/** The butterfly the fox watches. */
	fly = { x: 0.5, y: 0.6, z: 4.0, vx: 0, vy: 0, vz: 0, flee: 0, heading: 0 };
	/** The kettle's lid (0 shut to 1 jumping) and a knock on the gauge's glass. */
	lid = 0;
	kick = 0;
	/** The terminal's screen: lines entered so far. */
	screen = { lines: 0, at: -1e9, typed: 1 };
	/** The weather now; whether it rains (it must fairly start and fairly stop); 0..1 eased; the wind this moment. */
	wx: Weather = CLEAR;
	/** Faults put in on purpose, for the nav check to find: the tail ignores solids; routes and facings are a circle's; the robot's arms are not kept out of its own body (and its stretch is the old one, hands straight up). */
	plant = { tail: false, narrow: false, self: false };
	/** The solids as bodies meet them (body.ts). */
	get bodySolids(): Solid[] {
		this.body3 ??= bodySolids(this.solids);
		return this.body3;
	}
	private body3: Solid[] | null = null;
	/** How far anywhere is from what stands as high as a fox's body, and from what lies lower (nav.ts `Field`): for the fox's searches. */
	get wallField(): Field {
		this.walls3 ??= new Field(this.bodySolids.filter((s) => s.h > 0.2));
		return this.walls3;
	}
	get lowField(): Field {
		this.lows3 ??= new Field(this.bodySolids.filter((s) => s.h <= 0.2));
		return this.lows3;
	}
	private walls3: Field | null = null;
	private lows3: Field | null = null;
	storm = false;
	private stormAsked = false;
	private gathering = false;
	/** The fire burns over standing water: its image lies in the pool before the door, and nobody stands in it (`hidesFire`). */
	get mirror(): boolean {
		return this.fireLit && this.wx.pool > 0.25;
	}
	/** Whether the firebox burns now: for `BURNS` seconds and a little after it has caught, and every night (story.ts `kept`). */
	get fireLit(): boolean {
		return this.time - this.caught < BURNS + 6 || (this.d > STORY_AT + S.catch + 1.5 && this.d < 58);
	}
	private dim = false;
	/** How far the lamps are on for the cloud alone, 0..1 (story.ts adds the hour). */
	gloom = 0;
	raining = false;
	rainy = 0;
	gust = 0;
	/**
	 * The wind at ground point (x, z) now (wind.ts `windHere`, the grass's own gusts): `dir`, `push` (about 0.2 in a
	 * calm lull, 1.2 in a fair gust, 2 in a storm's) and `gust`, how much it moves an ear or an aerial (0 to about 0.7).
	 */
	windOn(x: number, z: number): { dir: readonly [number, number]; push: number; gust: number } {
		const w = windHere(x, z, this.time, this.wx.wind, this.wx.windDir);
		return { dir: w.dir, push: w.push, gust: clamp((w.push - 0.25) * 0.35) };
	}
	flashAt = -1e9;
	private flashed = false;
	/** What happened lately (the last couple of dozen). */
	events: SimEvent[] = [];
	/** The line on the screen is entered: the text moves up one. */
	newLine() {
		this.screen.lines++;
		this.screen.at = this.time;
		this.screen.typed = 0;
	}
	emit(e: SimEvent) {
		this.events.push(e);
		if (this.events.length > 24) this.events.shift();
	}
	/**
	 * The footprints on the ground, each x, z, when (seconds) and its code (`print`): two rings of `PRINTS` / 2, the
	 * robot's then the fox's, so the fox's quick paws never push the robot's trail out.
	 */
	private prints = new Float32Array(PRINTS * 4).fill(-1e9);
	private printNext = [0, 0];
	/**
	 * A foot or paw set down at (x, z) facing `yaw` leaves a print, where the ground takes one (world.ts `printTake`):
	 * `kind` 0 the robot's shoe, 1 the fox's paw. The code packs the kind (bit 0), how well the ground took it (bits
	 * 1..3, eighths), the heading (bits 4..11, of a turn) and the foot (bit 12: the right one, its print mirrored). The
	 * shader draws them (`printsAt`).
	 */
	print(kind: 0 | 1, x: number, z: number, yaw: number, right: boolean) {
		const take = printTake(x, z);
		if (take <= 0) return;
		// (The fox's quick paws: only one print for each `FOX_PRINT.gap` of its line.)
		const last = (PRINTS / 2 + ((this.printNext[1] - 1 + PRINTS / 2) % (PRINTS / 2))) * 4;
		if (kind === 1 && Math.hypot(x - this.prints[last], z - this.prints[last + 1]) < FOX_PRINT.gap) return;
		const turn = Math.round((((yaw / (2 * Math.PI)) % 1) + 1) % 1 * 256) % 256;
		const half = PRINTS / 2;
		this.prints.set([x, z, this.time, kind + 2 * Math.max(1, Math.round(take * 7)) + 16 * turn + (right ? 4096 : 0)], (kind * half + this.printNext[kind]) * 4);
		this.printNext[kind] = (this.printNext[kind] + 1) % half;
	}
	private printsOut = new Float32Array(PRINTS * 4);
	/**
	 * The prints (`Frame.prints`): the robot's newest first, then the fox's newest first. One array, filled again
	 * each call (the engine copies it out).
	 */
	printsNow(): Float32Array {
		const out = this.printsOut;
		const half = PRINTS / 2;
		for (const kind of [0, 1])
			for (let k = 0; k < half; k++) {
				const i = kind * half + ((this.printNext[kind] - 1 - k + half) % half);
				out.set(this.prints.subarray(i * 4, i * 4 + 4), (kind * half + k) * 4);
			}
		return out;
	}
	private seen = { pressed: -1e9, poked: [-1e9, -1e9] as [number, number], sent: -1e9, copied: -1e9 };
	/** When the fire was last stirred by a Copy it could not answer with a story: it flickers up (story.ts). */
	stoked = -1e9;
	private r: Rng;

	/** `solids`: the footprints the two know of (all of them; the nav check leaves one out to see itself fail). */
	constructor(
		seed = 1,
		readonly solids: readonly Solid[] = SOLIDS,
	) {
		this.r = rng(seed * 7919 + 13);
		this.robot = new Robot(this, SPOTS.terminal);
		this.fox = new Fox(this, SPOTS.beside);
		this.robot.r = rng(seed * 104729 + 11);
		this.fox.r = rng(seed * 1299709 + 23);
	}

	/** After the fire story's work is done and before dawn: the hours they sleep. */
	get isNight() {
		return this.d >= NIGHT_FROM && this.d < DAWN;
	}
	/** Seconds until the two set out for their marks. */
	get untilGather() {
		return (((GATHER_AT - this.d) % DAY) + DAY) % DAY;
	}
	/** Whether a press now would start the story. */
	get canStart() {
		return this.story.phase === 'none' && this.time - this.story.ended > 1.5;
	}
	/** A rehearsal is on: no fire story starts meanwhile. */
	rehearsing = false;
	/**
	 * Puts the robot through acts of its own, for a still of one (scripts/hero-shot.ts `--rehearse`) and for the
	 * check's sweep of every act after every other (scripts/hero-nav-check.ts): it walks to each part's place, turns
	 * as it says, waits for its second if it names one, and plays the act. The fox lives on as it likes.
	 */
	rehearse(parts: readonly Rehearsed[]) {
		this.rehearsing = true;
		this.robot.interrupt(this.robot.rehearsal(parts));
	}
	/**
	 * For the nav check: puts a fault in (the tail ignores solids; routes and facings are a circle's, shortest way; or
	 * the robot's arms are not kept out of its own body, and its stretch goes up over its head).
	 */
	fault(which: 'tail' | 'narrow' | 'self') {
		this.plant[which] = true;
		if (which === 'narrow') {
			this.robot.grid.comfort = 0;
			this.fox.grid.comfort = 0;
		}
	}
	private startStory(dusk: boolean) {
		if (this.rehearsing) return;
		this.story.phase = 'gather';
		this.story.s = -1;
		this.story.dusk = dusk;
		this.story.waited = 0;
		this.story.robotDone = false;
		this.story.foxDone = false;
		this.robot.interrupt();
		this.fox.interrupt();
	}

	/** A place beside the robot (or where it is going) for the fox to sit: on the camera's side when there is room. */
	besideRobot(fox: Fox): Spot | null {
		const rm = this.robot.mover;
		const g = rm.path ? rm.path[rm.path.length - 1] : ([rm.x, rm.z] as P2);
		if (Math.hypot(g[0] - SPOTS.terminal.x, g[1] - SPOTS.terminal.z) < 0.2 && fox.open(SPOTS.beside)) return SPOTS.beside;
		let best: Spot | null = null;
		let bs = -Infinity;
		for (let k = 0; k < 12; k++) {
			const a = (k / 12) * Math.PI * 2;
			for (const d of [0.95, 1.2]) {
				const x = g[0] + Math.cos(a) * d;
				const z = g[1] + Math.sin(a) * d;
				if (!fox.grid.open(x, z) || !clear(x, z, FX.radius + 0.05, this.solids)) continue;
				// Toward the camera (+x, +z) is best: the fox is seen; near where the fox is now is next best.
				const score = 0.5 * (Math.cos(a) + Math.sin(a)) - 0.25 * Math.hypot(x - fox.mover.x, z - fox.mover.z) - (d - 0.95);
				if (score > bs) {
					bs = score;
					best = { x, z, face: headingOf(g[0] - x, g[1] - z) };
				}
			}
		}
		return best;
	}
	/**
	 * Where each waits out a shower: the best-sheltered stone it can walk to (water.ts `shelterAt`: under the
	 * machine, the catwalk, the trees' crowns), not in a hollow that fills, not where it would hide the fire's mirror
	 * image, the fox's a little apart from the robot's. Null where nothing gives shelter worth the walk. Found once,
	 * when first asked (the crowns are laid with the world).
	 */
	dryPlace(who: 'robot' | 'fox'): Spot | null {
		if (!this.dry) {
			const find = (w: Walker, r: number, h: number, face: number, by: Spot | null): Spot | null => {
				let best: Spot | null = null;
				let bs = 0.4;
				const from: P2 = [SPOTS.terminal.x, SPOTS.terminal.z];
				for (let z = -1; z <= 4.6; z += 0.1)
					for (let x = -6; x <= 3.4; x += 0.1) {
						// (A little for being near the middle of the pad: of two places as dry, the one that is seen.)
						// (And on the stone: past the pad's near edge the grass would hide them.)
						// The second of them keeps by the first.
						const score = shelterAt(x, h, z) - 0.04 * Math.hypot(x + 0.6, z - 2.4) - 0.6 * Math.max(0, z - 3.45) - (by ? 0.2 * Math.hypot(x - by.x, z - by.z) : 0);
						if (score <= bs || !w.grid.open(x, z) || !clear(x, z, r + 0.06, this.solids)) continue;
						if (inWater(x, z, 1) || inWater(x + r, z, 1) || inWater(x - r, z, 1) || inWater(x, z + r, 1) || inWater(x, z - r, 1) || hidesFire(x, z, r, h)) continue;
						if (by && Math.hypot(x - by.x, z - by.z) < 0.85) continue;
						if (!w.grid.reachable(from, x, z, [], 0.08)) continue;
						bs = score;
						best = { x, z, face };
					}
				return best;
			};
			const robot = find(this.robot, RB.radius, 1.05, -Math.PI / 4 - 0.35, null);
			this.dry = { robot, fox: find(this.fox, FX.radius, 0.6, -Math.PI / 4 + 0.5, robot) };
		}
		return this.dry[who];
	}
	private dry: { robot: Spot | null; fox: Spot | null } | null = null;
	/** A free place to nose about: anywhere open that is not too near the robot. */
	somewhere(w: Walker): P2 | null {
		for (let i = 0; i < 24; i++) {
			const x = -5.2 + this.r() * 7.6;
			const z = -0.4 + this.r() * 4.6;
			if (!w.grid.open(x, z)) continue;
			if (Math.hypot(x - this.robot.mover.x, z - this.robot.mover.z) < 1.1) continue;
			const d = Math.hypot(x - w.mover.x, z - w.mover.z);
			if (d < 1 || d > 5) continue;
			// (Open is not reachable: there are pockets among the crates, and the robot may stand in the one way through.)
			const p = w.plan(x, z, true);
			if (!p || pathLength(p) > 7) continue;
			return [x, z];
		}
		return null;
	}
	/**
	 * Where the fox can go to be out of the robot's way: the nearest place it can walk to (not through the robot)
	 * that is clear of the robot and of all that is left of the robot's way.
	 */
	aside(fox: Fox, rm: Mover): P2 | null {
		// (Far enough that, side on to the robot's way with its head turned to watch, its nose is clear of the barrel.)
		const need = FX.radius + RB.radius + 0.34;
		const way: P2[] = [[rm.x, rm.z]];
		for (let q = 0; q <= Math.min(rm.left, 6); q += 0.15) way.push(rm.pointAhead(q));
		way.push(rm.pointAhead(rm.left));
		const ok = (x: number, z: number) => {
			if (!clear(x, z, FX.radius + 0.03, this.solids)) return false;
			for (const w of way) if (Math.hypot(w[0] - x, w[1] - z) < need) return false;
			return true;
		};
		return fox.grid.refuge([fox.mover.x, fox.mover.z], fox.planDiscs(), ok, 7);
	}
	/**
	 * A bird that has just left its perch (story.ts flies each off twice a day), and where it is: something to look up
	 * at. Null when both sit or are away.
	 */
	birdSight(): V3 | null {
		for (let i = 0; i < 2; i++) {
			const ft = (this.d + i * 19) % 36;
			if (ft < 20 || ft > 22.4) continue;
			const away = smooth(20, 21.6, ft);
			const p = PERCH[i];
			return [p[0] + (i === 0 ? -9 : 9) * away, p[1] + 3.2 * Math.sin(Math.PI * Math.min(1, away * 1.4)) + 2 * away, p[2] - 5 * away];
		}
		return null;
	}
	/** Something for an idle head to turn to. */
	randomSight(m: Mover): V3 {
		const a = this.r() * Math.PI * 2;
		return [m.x + Math.cos(a) * 3, 0.3 + this.r() * 1.2, m.z + Math.sin(a) * 3];
	}

	step(input: SimInput) {
		this.tick++;
		this.time = this.tick * DT;
		this.d = ((this.time % DAY) + DAY) % DAY;
		this.night = smooth(27, 36, this.d) * (1 - smooth(54, 63, this.d));
		const st = this.story;
		// ---- the weather ----
		const wx = input.weather ?? CLEAR;
		this.wx = wx;
		// Under heavy cloud the lamps come on as at dusk: on above one cover, off below a lower one, so they do not flicker.
		if (wx.cloud > 0.66) this.dim = true;
		else if (wx.cloud < 0.5) this.dim = false;
		this.gloom = ease(this.gloom, this.dim ? 1 : 0, DT, 0.5);
		this.rainy += (clamp(wx.rain * 2.5) - this.rainy) * (1 - Math.exp(-DT / 0.8));
		// How hard it blows on them just now: the usual breeze stirs an ear, a storm lays them flat.
		this.gust = clamp((wx.wind - 0.55) * 0.5) * (0.72 + 0.2 * Math.sin(this.time * 0.9) + 0.14 * Math.sin(this.time * 2.3 + 1));
		if (wx.flash > 0.5 && !this.flashed) this.flashAt = this.time;
		this.flashed = wx.flash > 0.5;
		if (!this.raining && wx.rain > 0.22) {
			this.raining = true;
			// The robot looks up at the first drops; the fox is off to the dry at once.
			if (st.phase === 'none') {
				if (this.robot.awake && !this.isNight) this.robot.interrupt(this.robot.rainStart());
				this.fox.interrupt();
			}
		} else if (this.raining && wx.rain < 0.06) this.raining = false;
		// A storm: hard rain and a gale (it goes dark but for the fire, the lamp, the terminal and the fox's tail).
		if (!this.storm && wx.rain > 0.85 && wx.wind > 1.4) this.storm = true;
		else if (this.storm && (wx.rain < 0.55 || wx.wind < 1.1)) {
			this.storm = false;
			this.stormAsked = false;
		}
		if (this.storm) {
			// A lit fire is kept in while it lasts. An unlit one is a reason to light it: the story starts, once.
			const burnt = this.time - this.caught;
			if (burnt > BURNS - 2 && burnt < BURNS + 14) this.caught = this.time - (BURNS - 2);
			if (!this.fireLit && !this.stormAsked && st.phase === 'none' && this.time - st.ended > 6) {
				this.stormAsked = true;
				this.startStory(false);
			}
		}
		// The fire is lit in a storm: both leave what they were at and go to it (the story's own parts are let finish).
		const gather = this.storm && this.fireLit;
		if (gather && !this.gathering && st.phase === 'none') {
			this.robot.interrupt();
			this.fox.interrupt();
		}
		this.gathering = gather;
		// ---- what was pressed ----
		// (A press is acted on once the clock has reached it: a simulation run again from the start meets it at its time.)
		if (input.pressed !== this.seen.pressed && this.time >= input.pressed) {
			this.seen.pressed = input.pressed;
			if (input.pressed > this.time - 4 && this.canStart) this.startStory(false);
		}
		if (input.copied !== undefined && input.copied !== this.seen.copied && this.time >= input.copied) {
			this.seen.copied = input.copied;
			if (input.copied > this.time - 4) {
				// The line was copied: the robot types it and the fire is lit, as by a press on the terminal. With a
				// story under way or the fire burning, the fire flickers up and the robot nods toward the reader.
				if (this.canStart && !this.fireLit) this.startStory(false);
				else {
					this.stoked = this.time;
					if (this.robot.awake && this.robot.calm && st.phase !== 'gather') this.robot.interrupt(this.robot.ack());
				}
			}
		}
		if (input.poked[0] !== this.seen.poked[0] && this.time >= input.poked[0]) {
			this.seen.poked[0] = input.poked[0];
			if (input.poked[0] > this.time - 4 && st.phase !== 'run') this.fox.interrupt(this.fox.poked());
		}
		if (input.poked[1] !== this.seen.poked[1] && this.time >= input.poked[1]) {
			this.seen.poked[1] = input.poked[1];
			if (input.poked[1] > this.time - 4 && st.phase !== 'run') this.robot.interrupt(this.robot.poked());
		}
		if (input.sent && input.sent[2] !== this.seen.sent && this.time >= input.sent[2]) {
			this.seen.sent = input.sent[2];
			if (input.sent[2] > this.time - 4 && st.phase === 'none' && this.fox.awake && !this.raining) this.fox.interrupt(this.fox.investigate(input.sent[0], input.sent[1]));
		}
		// ---- the fire story ----
		const day = Math.floor(this.time / DAY);
		if (st.phase === 'none' && this.d >= GATHER_AT && this.d < STORY_AT + 1 && this.duskDay !== day) {
			this.duskDay = day;
			if (this.time - st.ended > 12) this.startStory(true);
		}
		if (st.phase === 'gather') {
			st.waited += DT;
			if (this.robot.ready && this.fox.ready && (!st.dusk || this.d >= STORY_AT)) {
				st.phase = 'run';
				st.s = 0;
			} else if (st.waited > 45) {
				// They could not both get there: let it go this time.
				st.phase = 'none';
				st.ended = this.time;
				st.robotDone = true;
				st.foxDone = true;
				this.robot.ready = false;
				this.fox.ready = false;
			}
		} else if (st.phase === 'run') {
			st.s += DT;
			if (st.s >= S.catch && st.s - DT < S.catch) this.caught = this.time;
			if (st.s >= S.end) {
				st.phase = 'none';
				st.s = -1;
				st.ended = this.time;
				st.robotDone = true;
				st.foxDone = true;
				this.robot.ready = false;
				this.fox.ready = false;
			}
		}
		// ---- the pointer: followed late, and only when it is near and there ----
		const k = 1 - Math.exp(-DT / 0.3);
		const on = input.push > 0.12 && input.pointer[1] > -10 ? 1 : 0;
		if (on) for (let i = 0; i < 3; i++) this.pointer[i] += (input.pointer[i] - this.pointer[i]) * k;
		this.attend += (on - this.attend) * (1 - Math.exp(-DT / (on ? 0.5 : 0.9)));
		// ---- the butterfly: loops about its patch; flies up and off when pounced at ----
		const f = this.fly;
		const t = this.time * 0.5;
		f.flee = Math.max(0, f.flee - DT);
		const up = f.flee > 0 ? 1 : 0;
		const tx = 0.75 + 0.95 * Math.sin(t * 1.3) + 0.3 * Math.sin(t * 3.1) + 0.8 * up;
		const ty = 0.42 + 0.2 * Math.sin(t * 2.3) + 0.08 * Math.sin(this.time * 5) + 0.95 * up;
		const tz = 3.95 + 0.55 * Math.cos(t * 0.9) + 0.2 * Math.cos(t * 2.7) + 0.5 * up;
		const pull = f.flee > 0 ? 9 : 4;
		f.vx += ((tx - f.x) * pull - f.vx * 3) * DT;
		f.vy += ((ty - f.y) * pull - f.vy * 3) * DT;
		f.vz += ((tz - f.z) * pull - f.vz * 3) * DT;
		f.x += f.vx * DT;
		f.y += f.vy * DT;
		f.z += f.vz * DT;
		// It turns to face the way it flies, quickly when it flies fast, and holds its heading when it hovers.
		const speed = Math.hypot(f.vx, f.vz);
		if (speed > 0.02) {
			const turn = Math.atan2(Math.sin(Math.atan2(f.vz, f.vx) - f.heading), Math.cos(Math.atan2(f.vz, f.vx) - f.heading));
			f.heading += turn * Math.min(1, DT * 12 * Math.min(1, speed / 0.3));
		}
		this.lid = Math.max(0, this.lid - DT * 4);
		this.kick = Math.max(0, this.kick - DT * 6);
		// ---- the two of them: the robot first, the fox gives way ----
		this.robot.update(DT);
		this.fox.update(DT);
	}
}

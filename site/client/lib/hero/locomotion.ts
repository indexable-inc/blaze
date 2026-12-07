/**
 * Grounding, movement, jumping arcs, and the shared Walker base class for "First fire" (behave.ts).
 */
import { Math } from './dmath';
import { Stepper, ease } from './gait';
import { type P2, type Pose, type Disc, Grid, clear, dirOf, headingOf, inset, turnTo, within } from './nav';
import { clamp, lerp, rng, smooth, type Rng, type V3 } from './math';
import { FX } from './rig';
import { hidesFire } from './place';
import { type Level, SURFACES, drawnGroundAt, groundAt, slabAt, topAt } from './world';
import { type Beat, DT, type Run, type SceneName, type Spot } from './sim-types';
import type { Sim } from './sim';

/**
 * The ground under each foot. A planted foot stands on the ground that is under it: on the slab's top, in the
 * pool's floor, on the path, to the millimetre. A foot in the air goes from the height it left to the height it
 * is coming down on over its swing (the slabs stand a step above the earth: swung over a slab's edge it climbs or
 * drops that step in the air, not in one frame and not after it has landed), so it arrives on the ground and not
 * above or in it. The body above takes its height from these.
 */
export class Footing {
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
	/** `level`: the one the walker stands on (`Mover.level`): its feet are on that level's top. */
	update(feet: { x: number; z: number; planted?: boolean; swing?: number; tx?: number; tz?: number; left?: number }[], dt: number, level: Level = 0): number[] {
		feet.forEach((f, i) => {
			const g = groundAt(f.x, f.z, level);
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
			const to = groundAt(f.tx ?? f.x, f.tz ?? f.z, level);
			this.under[i] = tau > 1e-4 ? ease(this.under[i], to, dt, tau) : to;
			// (There by the time it lands, whenever that is: a step cut short comes down as true as a whole one.)
			this.y[i] += (this.under[i] - this.y[i]) * Math.min(1, dt / Math.max((f.left ?? 0) * 0.7, dt));
		});
		return this.y;
	}
	/** The feet's ground set outright (in a jump: under them is the arc, `arcY`), for the ground after to go on from. */
	set(y: readonly number[]) {
		y.forEach((v, i) => {
			this.y[i] = this.from[i] = this.under[i] = v;
			this.swung[i] = 0;
		});
		return this.y;
	}
}

/**
 * A place to put a foot down near (x, z), stepping along (ux, uz): there, if the ground is level for the foot's
 * half-length all round it; else a little further on or short of it, or to a side, at the first place where it is.
 * No foot comes down astride a slab's edge, toes on the stone and heel over the drop.
 */
/**
 * How high the place a body stands on is (`SURFACES`), as far as its looks go: a raised level's top; on the ground 0, as
 * though flat (its head's height, and so where it looks, does not follow the slabs and the earth's rise).
 */
export const raised = (level: Level, x: number, z: number) => (level ? topAt(level, x, z) : 0);
export const landing =
	(half: number, low: (x: number, z: number) => number, on: () => Level) =>
	(x: number, z: number, ux: number, uz: number): P2 => {
		const at = on();
		const ground = (px: number, pz: number) => groundAt(px, pz, at);
		const level = (px: number, pz: number) => {
			const g = ground(px, pz);
			// (Up on the machine, every paw down inside the edge of the place it stands on, `SURFACES`.)
			if (at && !within(SURFACES[at].at, px, pz, 0.01)) return false;
			// (Nor on a lump of slag, or with its edge under the foot.)
			if (low(px, pz) < half + 0.005) return false;
			return (
				Math.abs(ground(px + ux * half, pz + uz * half) - g) < 0.012 &&
				Math.abs(ground(px - ux * half, pz - uz * half) - g) < 0.012 &&
				Math.abs(ground(px - uz * half, pz + ux * half) - g) < 0.012 &&
				Math.abs(ground(px + uz * half, pz - ux * half) - g) < 0.012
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

// ---------------------------------------------------------------- moving a body

/** `burst`: the most speed of a leap (a dash's bounds), where it is more than `top`, a walk's or a run's. */
export type MoverCfg = { r: number; top: number; accel: number; decel: number; omega: number; alpha: number; burst?: number };
export const CREEP = 0.22;

/** The most speed of a step backward or to the side, m/s. */
export const BACK_STEP = 0.45;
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
	/** A jump to another level under way (`hop`). */
	flight: Flight | null = null;
	/** The level it stands on (world.ts `SURFACES`): 0, the ground, but for the fox up on the machine. A jump (`HOPS`) changes it. */
	level: Level = 0;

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
	/**
	 * A jump to (bx, bz) on level `to` from where it stands (world.ts `HOPS`), its top `clear` over the higher end's:
	 * thrown as a body is (`Flight`), so the time it takes is the arc's. It goes that way, nothing stops it, and what is
	 * left of its turn to face that way it twists through in the first `TWIST` of the jump. Returns how long it is in the
	 * air.
	 */
	hop(to: Level, bx: number, bz: number, clear: number): number {
		if (!(clear >= 0)) throw new Error(`Mover.hop: a jump's top must be over its higher end, and clear is ${clear} (world.ts HOPS)`);
		this.halt();
		const y0 = groundAt(this.x, this.z, this.level);
		const y1 = groundAt(bx, bz, to);
		const d = y1 - y0;
		// (The bow `k` of y = y0 + d u + 4 k u (1 - u) whose top is `clear` over the higher end; g = 8 k / dur².)
		const H = Math.max(0, d) + clear;
		const b = 16 * H - 8 * d;
		const k = (b + Math.sqrt(Math.max(0, b * b - 64 * d * d))) / 32;
		const dur = Math.sqrt((8 * k) / GRAVITY);
		this.flight = { ax: this.x, az: this.z, bx, bz, y0, y1, k, dur, t: 0, to, up: d >= 0, h0: this.h, h1: this.h + turnTo(this.h, headingOf(bx - this.x, bz - this.z)) };
		this.v = 0;
		this.omega = 0;
		return dur;
	}
	get hopping() {
		return this.flight !== null;
	}
	/** A jump straight ahead: `dist` metres in `t` seconds. */
	leap(dist: number, t: number) {
		this.halt();
		this.leapT = t;
		this.leapV = Math.min(dist / t, this.cfg.burst ?? this.cfg.top);
	}
	get leaping() {
		return this.leapT > 0;
	}
	get arrived() {
		return this.path === null && this.face === null && this.poses === null && this.v < 0.01 && this.flight === null;
	}
	/** Standing where it is: no path, no speed. It may still be turning on the spot. */
	get still() {
		return this.path === null && this.v < 0.02 && this.leapT <= 0 && this.flight === null && !(this.poses && this.walking);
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
		const f = this.flight;
		if (f) {
			// In a jump: along its arc, up first and then over (out first and then down), and on the other level as it lands.
			f.t = Math.min(f.dur, f.t + dt);
			const p = flown(f);
			const nx = f.ax + (f.bx - f.ax) * p;
			const nz = f.az + (f.bz - f.az) * p;
			this.vx = (nx - this.x) / dt;
			this.vz = (nz - this.z) / dt;
			this.v = Math.hypot(this.vx, this.vz);
			this.x = nx;
			this.z = nz;
			this.h = f.h0 + (f.h1 - f.h0) * smooth(0, TWIST, f.t / f.dur);
			this.omega = 0;
			if (f.t >= f.dur) {
				this.level = f.to;
				this.flight = null;
				this.v = this.vx = this.vz = 0;
			}
			return;
		}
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

/** The first `len` metres of a way (its points up to there, and the point there). */
export function along(way: readonly P2[], len: number): P2[] {
	const out: P2[] = [way[0]];
	for (let i = 1; i < way.length && len > 0; i++) {
		const [ax, az] = way[i - 1];
		const [bx, bz] = way[i];
		const seg = Math.hypot(bx - ax, bz - az);
		if (seg >= len) {
			out.push([ax + ((bx - ax) * len) / seg, az + ((bz - az) * len) / seg]);
			break;
		}
		out.push(way[i]);
		len -= seg;
	}
	return out;
}

/** Half the width of a fox's middle: what a way along a ledge is planned for round what stands there (`Walker.grid`). */
export const LEDGE = 0.12;
/** How far its paws are from its middle (rig.ts `FX.feet`): how far in from a ledge's edge its middle keeps, every way it faces. */
export const PAWS = Math.max(...FX.feet.map(([a, b]) => Math.hypot(a, b)));
/** g, m/s²: a jump's arc is a thrown body's (`Mover.hop`). */
export const GRAVITY = 9.8;
/**
 * A jump between levels as it is flown (`Mover.hop`): from (ax, az), its top `y0`, to (bx, bz) on level `to`, its top
 * `y1`; `dur` seconds, `t` of them gone. Its height is a thrown body's, a parabola in time with bow `k` (`arcY`); over
 * the ground it goes up first and then over, onto a ledge (`up`), or out first and then down (`flown`). It leaves
 * heading `h0` and is heading `h1` (its way) from `TWIST` of the way through.
 */
export type Flight = { ax: number; az: number; bx: number; bz: number; y0: number; y1: number; k: number; dur: number; t: number; to: Level; up: boolean; h0: number; h1: number };
/** How far through a jump (0 to 1) a body has twisted round to face its way, if it left not quite facing it. */
export const TWIST = 0.4;
/** How far over the ground (0 to 1) a jump has gone at its `t`. */
export const flown = (f: Flight) => {
	const u = f.t / f.dur;
	return f.up ? u * u : 1 - (1 - u) * (1 - u);
};
/** The height of a jump's arc (what the body is carried over: the top its feet would stand on) `u` (0 to 1) through it. */
export const arcY = (f: Flight, u: number) => f.y0 + (f.y1 - f.y0) * u + 4 * f.k * u * (1 - u);
export abstract class Walker {
	mover: Mover;
	private readonly grids: Grid[] = [];
	/**
	 * Its way-finding on the level it stands on (world.ts `SURFACES`): the ground's, or that raised place's, made when
	 * first asked for. Up on a ledge the way is planned for the width of its middle, `LEDGE`, round what stands there,
	 * and `PAWS` in from the edge; its whole length is held to what stands there by its pose's own room, and its paws to
	 * the ledge (the fox's `free`); its nose and tail may be out over the edge.
	 */
	get grid(): Grid {
		const l = this.mover.level;
		return (this.grids[l] ??= l ? new Grid(Math.min(this.cfg.r, LEDGE), 0.02, SURFACES[l].solids, inset(SURFACES[l].at, PAWS - LEDGE)) : new Grid(this.cfg.r, 0.08, this.sim.solids));
	}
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
	/** The scene it is playing its part in (`Sim.scene`), or none. */
	inScene: SceneName | null = null;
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
		this.stepper = new Stepper(feet.map(([fwd, side]) => ({ fwd, side })), { x: at.x, z: at.z, h: at.face, vx: 0, vz: 0, omega: 0 });
		this.footing = new Footing(this.stepper.feet);
		this.r = rng(seed);
		this.land = landing(cfg.r > 0.3 ? 0.07 : 0.03, (x, z) => sim.deck(this.mover.level).lows.at(x, z), () => this.mover.level);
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
		// (The other up on another level is not in its way.)
		if (o.level !== this.mover.level) return true;
		const need = this.cfg.r + o.cfg.r + 0.03;
		const d = Math.hypot(x - o.x, z - o.z);
		// Never nearer than touching, unless the step takes it away.
		return d >= need || d > Math.hypot(this.mover.x - o.x, this.mover.z - o.z);
	}
	/** The other one as a plan sees it: what a way goes round, and what a goal must be clear of to be walked to while it stands there. */
	planDiscs(): Disc[] {
		const o = this.other().mover;
		if (o.level !== this.mover.level) return [];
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
	/**
	 * Plays an act to its end, telling each of `beats` (seconds into it) as it comes: a scene's moments. `wait`: a moment
	 * of it (`at` seconds in) held until `until` says the other has done what it waits for, or `most` seconds.
	 */
	*playBeats(name: string, dur: number, beats: readonly [number, Beat, number?, number?][], wait?: { at: number; until: () => boolean; most: number }): Run {
		this.act = name;
		this.actT = 0;
		this.actDur = dur;
		let next = 0;
		let held = 0;
		while (this.actT < dur) {
			if (wait && this.actT > wait.at && held < wait.most && !wait.until()) {
				held += this.actT - wait.at;
				this.actT = wait.at;
			}
			while (next < beats.length && this.actT >= beats[next][0]) {
				this.sim.beat(this, beats[next][1], beats[next][2] ?? 0, beats[next][3] ?? 1);
				next++;
			}
			yield;
		}
		this.act = '';
	}
	/** Waits until `done` says so, or `sec` seconds: whether it did. */
	*until(done: () => boolean, sec: number): Run<boolean> {
		const end = this.sim.time + sec;
		while (!done()) {
			if (this.sim.time >= end) return false;
			yield;
		}
		return true;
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
	soft(): Disc[] {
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
	upkeep(dt: number) {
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
		this.inScene = null;
		const self = this;
		this.run = (function* (): Run {
			if (first) yield* first;
			yield* self.life();
		})();
	}
	advance() {
		if (!this.run) this.run = this.life();
		const run = this.run;
		const n = run.next();
		// (A routine may have put another in its own place while it ran.)
		if (n.done && this.run === run) this.run = this.life();
	}
}

// ---------------------------------------------------------------- the robot


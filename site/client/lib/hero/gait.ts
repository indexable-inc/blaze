/**
 * Feet for the walkers of "First fire". A `Stepper` keeps each foot where it was put down, in the world, until its
 * turn comes to swing: so a planted foot cannot slide, whatever the body above it does. The cycle is driven by the
 * ground the body covers (and the arc its feet sweep when it turns), not by the clock, so the feet keep up with any
 * speed; when the body stops with a foot out of place, the cycle runs on by the clock until every foot is home.
 *
 * A gait is a phase offset for each foot and a duty (the share of the cycle a foot spends on the ground): the
 * robot's waddle is two feet half a cycle apart; the fox walks in lateral sequence (left hind, left fore, right hind,
 * right fore, a quarter apart) and trots on diagonal pairs. `foxGait(g)` slides between the two.
 *
 * Also here: the two-bone leg (`leg2`) and the small springs that give tails, ears and aerials their lag.
 */
import { Math } from './dmath';
import { type M4, type V3, clamp, cross, dot, norm, sub } from './math';
import type { P2 } from './nav';

export type Foot = {
	/** Where its sole is, in the world: x, lift above the ground, z. */
	x: number;
	y: number;
	z: number;
	/** The way it points. */
	yaw: number;
	/** On the ground and bearing weight. */
	planted: boolean;
	/** In the air: 0 as it leaves the ground to 1 as it lands; 0 while planted. */
	swing: number;
	lx: number;
	lz: number;
	lyaw: number;
	/** Where it is making for, in the air (where it is, planted). */
	tx: number;
	tz: number;
	/** That place before it was shifted onto level ground, and the shift: wanted, and so far (eased). */
	rx: number;
	rz: number;
	gx: number;
	gz: number;
	ox: number;
	oz: number;
	/** A step out of its turn, to catch the body up: how far through it (0: none). */
	late: number;
	/** How many times running it has reached on instead of coming down out of reach. */
	again: number;
	/** Seconds until it lands (0 planted). */
	left: number;
	/** Where in the cycle it left the ground. */
	c0: number;
};
export type FootDef = {
	/** Where the foot rests under a standing body: metres forward of the body's middle, and to its right. */
	fwd: number;
	side: number;
};
export type Gait = { offsets: number[]; duty: number; stride: number; lift: number };
export type BodyAt = { x: number; z: number; h: number; vx: number; vz: number; omega: number };

const frac = (x: number) => x - Math.floor(x);
/** A foot up off the ground out of its turn, from where it is: a step to catch the body up (`Foot.late`). */
function catchUp(f: Foot): void {
	f.planted = false;
	f.late = 1e-4;
	f.c0 = 0;
	f.lx = f.x;
	f.lz = f.z;
	f.lyaw = f.yaw;
	f.swing = 0;
	f.gx = f.gz = f.ox = f.oz = 0;
}
/** How long a step out of turn takes, seconds. */
const CATCH = 0.1;

export class Stepper {
	feet: Foot[];
	phase = 0;
	/** Cycles a second right now. */
	rate = 0;
	settled = true;
	/** Where each foot would stand if the body stood still here: set by `update`. */
	homes: P2[] = [];

	constructor(
		readonly defs: FootDef[],
		at: BodyAt,
	) {
		this.feet = defs.map((d) => {
			const [x, z] = place(at, d.fwd, d.side);
			return { x, y: 0, z, yaw: at.h, planted: true, swing: 0, lx: x, lz: z, lyaw: at.h, tx: x, tz: z, rx: x, rz: z, gx: 0, gz: 0, ox: 0, oz: 0, late: 0, again: 0, left: 0, c0: 0 };
		});
		this.homes = this.feet.map((f) => [f.x, f.z]);
	}

	/**
	 * Picks foot `i` up now, out of its turn, to come down again under the body as it is (a quick step, `CATCH`),
	 * the body moving or standing still: for a planted foot its leg no longer reaches (the body sat up from lying with
	 * that paw down off a slab's edge). Not one within `tol` of its resting place, which would come down where it
	 * is. Whether it was picked up.
	 */
	replant(i: number, tol: number): boolean {
		const f = this.feet[i];
		if (!f.planted || Math.hypot(f.x - this.homes[i][0], f.z - this.homes[i][1]) <= tol) return false;
		catchUp(f);
		this.settled = false;
		return true;
	}

	/**
	 * A step of `dt` seconds. `homes`: each foot's resting place now, as [forward, right] of the body (they move when
	 * the body sits or lies). `reach`: how far the feet are from the body's middle, for the ground they cover in a turn.
	 * `land`: a place to put a foot down near (x, z), stepping along (ux, uz): where the ground is level under the
	 * whole foot (no foot comes down astride a slab's edge). A foot commits to its landing place six tenths of the
	 * way through its swing, so the ground it is coming down on is known before it gets there. `stretch`: the furthest
	 * a planted foot may be left from its resting place: beyond it (the body bolting from a stand, faster than the
	 * gait's clock had planned for) the foot comes up out of its turn and takes a quick step to catch up, where it
	 * would have been left behind at the end of a leg that cannot reach it. Standing, a resting place astride a slab's
	 * edge is not stepped to for ever (`offHome`).
	 */
	update(dt: number, at: BodyAt, gait: Gait, homes?: P2[], reach = 0.3, settleRate = 1.5, tol = 0.035, land?: (x: number, z: number, ux: number, uz: number) => P2, stretch?: number): void {
		const n = this.feet.length;
		const speed = Math.hypot(at.vx, at.vz);
		const travel = speed + Math.abs(at.omega) * reach;
		this.homes = this.defs.map((d, i) => place(at, homes ? homes[i][0] : d.fwd, homes ? homes[i][1] : d.side));
		const moving = travel > 0.03;
		// How far each foot is from home: from its resting place, or, the body standing, from as near it as a foot can
		// stand. A resting place astride a slab's edge is stepped to off it, level (`land`, stepping along as below),
		// and a foot there is home; so is one standing level no further from it than that. (The landing place swaps
		// sides with the side the step comes from: judged by it alone, the foot would step over the edge and back for
		// ever, twice a second, the body rocking with it: the fox on a slab's edge, the robot's hand under a perched tit.)
		const offHome = (i: number) => {
			const f = this.feet[i];
			const [hx, hz] = this.homes[i];
			const d = Math.hypot(f.x - hx, f.z - hz);
			if (moving || d <= tol * 0.6 || !land || !f.planted) return d;
			const ux = d > 0.02 ? (hx - f.x) / d : Math.cos(at.h);
			const uz = d > 0.02 ? (hz - f.z) / d : -Math.sin(at.h);
			const [px, pz] = land(hx, hz, ux, uz);
			const shift = Math.hypot(px - hx, pz - hz);
			if (shift < 0.002) return d;
			const [qx, qz] = land(f.x, f.z, ux, uz);
			if (qx === f.x && qz === f.z && d <= shift + tol * 0.6) return 0;
			return Math.min(d, Math.hypot(f.x - px, f.z - pz));
		};
		const off = this.feet.map((_, i) => offHome(i));
		// Is every foot down and near enough to home? Then, standing still, the cycle rests.
		let settled = true;
		for (let i = 0; i < n; i++) if (!this.feet[i].planted || off[i] > tol) settled = false;
		let rate = travel / gait.stride;
		if (!settled) rate = Math.max(rate, settleRate);
		else if (!moving) rate = 0;
		this.settled = settled && !moving;
		this.rate = rate;
		this.phase += rate * dt;
		const swingFrac = 1 - gait.duty;
		for (let i = 0; i < n; i++) {
			const f = this.feet[i];
			const cyc = frac(this.phase + gait.offsets[i]);
			const inSwing = rate > 0 && cyc < swingFrac;
			const far = f.planted && stretch !== undefined && Math.hypot(f.x - this.homes[i][0], f.z - this.homes[i][1]) > stretch;
			// (Too late in its turn to make a step of it: less than a twentieth of a second of it left, or under half.)
			const tooLate = swingFrac - cyc < Math.max(0.08, Math.min(0.05 * rate, swingFrac * 0.5));
			if (far && (!inSwing || tooLate)) catchUp(f);
			if (inSwing && f.planted) {
				// A foot already home has no reason to lift when the body is only settling.
				if (!moving && off[i] <= tol * 0.6) continue;
				// Too late in its turn to make a step of it: it waits for the next.
				if (tooLate) continue;
				f.planted = false;
				f.c0 = cyc;
				f.lx = f.x;
				f.lz = f.z;
				f.lyaw = f.yaw;
				f.gx = f.gz = f.ox = f.oz = 0;
			}
			if (!f.planted) {
				if (f.late > 0) f.late += dt / CATCH;
				if (f.late > 0 ? f.late >= 1 : !inSwing) {
					// (Down on the place it committed to: the last few hundredths of the step, which its clock cut short.)
					const px = f.swing > 0.6 ? f.rx + f.gx : f.x;
					const pz = f.swing > 0.6 ? f.rz + f.gz : f.z;
					if (stretch !== undefined && f.again < 3 && Math.hypot(px - this.homes[i][0], pz - this.homes[i][1]) > stretch) {
						// The body has pulled up or swung round since the foot chose its place, which is now further
						// than the leg will go: it does not come down there, but reaches on for a place under the body
						// as it is.
						f.again++;
						catchUp(f);
						continue;
					}
					f.again = 0;
					f.x = px;
					f.z = pz;
					f.planted = true;
					f.swing = 0;
					f.y = 0;
					f.tx = f.x;
					f.tz = f.z;
					f.late = 0;
					f.left = 0;
					continue;
				}
				const u = f.late > 0 ? f.late : clamp((cyc - f.c0) / (swingFrac - f.c0));
				// Where the body will be when this foot lands, and half a stance beyond: the foot lands ahead of its hip.
				const ahead = f.late > 0 ? (1 - u) * CATCH + Math.min(0.25, (gait.duty * 0.5) / Math.max(rate, 1e-3)) : (swingFrac - cyc + gait.duty * 0.5) / Math.max(rate, 1e-3);
				const turn = at.omega * ahead;
				const c = Math.cos(turn);
				const s = Math.sin(turn);
				const hx = this.homes[i][0] - at.x;
				const hz = this.homes[i][1] - at.z;
				if (u < 0.6 || f.swing === 0) {
					f.rx = at.x + at.vx * ahead + hx * c + hz * s;
					f.rz = at.z + at.vz * ahead - hx * s + hz * c;
					if (land) {
						const len = Math.hypot(f.rx - f.lx, f.rz - f.lz);
						const ux = len > 0.02 ? (f.rx - f.lx) / len : Math.cos(at.h);
						const uz = len > 0.02 ? (f.rz - f.lz) / len : -Math.sin(at.h);
						const [px, pz] = land(f.rx, f.rz, ux, uz);
						f.gx = px - f.rx;
						f.gz = pz - f.rz;
					}
				}
				f.left = f.late > 0 ? (1 - u) * CATCH : (swingFrac - cyc) / Math.max(rate, 1e-3);
				const k = Math.min(1, dt / 0.035);
				f.ox += (f.gx - f.ox) * k;
				f.oz += (f.gz - f.oz) * k;
				const tx = f.rx + f.ox;
				const tz = f.rz + f.oz;
				const e = u * u * (3 - 2 * u);
				const step = Math.hypot(tx - f.lx, tz - f.lz);
				f.tx = f.rx + f.gx;
				f.tz = f.rz + f.gz;
				f.x = f.lx + (tx - f.lx) * e;
				f.z = f.lz + (tz - f.lz) * e;
				f.y = gait.lift * clamp(step / 0.12, 0.35, 1) * Math.pow(Math.sin(Math.PI * u), 0.8);
				f.yaw = f.lyaw + Math.atan2(Math.sin(at.h + turn - f.lyaw), Math.cos(at.h + turn - f.lyaw)) * e;
				f.swing = u;
			}
		}
	}
}

function place(at: BodyAt, fwd: number, side: number): P2 {
	const c = Math.cos(at.h);
	const s = Math.sin(at.h);
	// Forward is (c, -s) in (x, z); right is (s, c).
	return [at.x + c * fwd + s * side, at.z - s * fwd + c * side];
}
export const placeOf = place;

/** The robot's waddle. */
export const WADDLE: Gait = { offsets: [0, 0.5], duty: 0.62, stride: 0.34, lift: 0.07 };
/** The fox's gait at blend `g`: 0 a walk (lateral sequence), 1 a trot (diagonal pairs). Feet: LF, RF, LH, RH. */
export function foxGait(g: number, speed: number): Gait {
	const lead = 0.25 + 0.25 * g;
	return { offsets: [lead, 0.5 + lead, 0, 0.5], duty: 0.66 - 0.2 * g, stride: 0.36 + 0.24 * Math.min(speed, 2), lift: 0.05 + 0.03 * g };
}

/**
 * A leg of two rigid parts from `hip` to `foot`, bending toward `pole`: gives the knee. If the foot is out of reach
 * the leg straightens toward it and `foot` is pulled in (the caller should not let that happen to a planted foot).
 */
export function leg2(hip: V3, foot: V3, l1: number, l2: number, pole: V3): { knee: V3; foot: V3 } {
	let d = sub(foot, hip);
	let len = Math.hypot(d[0], d[1], d[2]);
	const max = (l1 + l2) * 0.999;
	const min = Math.abs(l1 - l2) * 1.001 + 1e-4;
	if (len < 1e-5) {
		d = [0, -1, 0];
		len = 1;
	}
	const dir: V3 = [d[0] / len, d[1] / len, d[2] / len];
	const L = clamp(len, min, max);
	const end: V3 = [hip[0] + dir[0] * L, hip[1] + dir[1] * L, hip[2] + dir[2] * L];
	const a = (l1 * l1 - l2 * l2 + L * L) / (2 * L);
	const hgt = Math.sqrt(Math.max(0, l1 * l1 - a * a));
	// The bend direction: the pole with its part along the leg taken out.
	const k = dot(pole, dir);
	let b: V3 = [pole[0] - dir[0] * k, pole[1] - dir[1] * k, pole[2] - dir[2] * k];
	if (Math.hypot(b[0], b[1], b[2]) < 1e-4) b = cross(dir, [0, 0, 1]);
	b = norm(b);
	return { knee: [hip[0] + dir[0] * a + b[0] * hgt, hip[1] + dir[1] * a + b[1] * hgt, hip[2] + dir[2] * a + b[2] * hgt], foot: end };
}

/**
 * The matrix that carries a part built hanging straight down from the origin (its length along -y, its front toward
 * +x) to hang from `from` toward `to`, its front kept as near `front` as it can be.
 */
export function hang(from: V3, to: V3, front: V3): M4 {
	const y = norm(sub(from, to));
	let x: V3 = [front[0] - y[0] * dot(front, y), front[1] - y[1] * dot(front, y), front[2] - y[2] * dot(front, y)];
	if (Math.hypot(x[0], x[1], x[2]) < 1e-4) x = cross(y, [0, 0, 1]);
	x = norm(x);
	const z = cross(x, y);
	const m = new Float32Array(16);
	m.set([x[0], x[1], x[2], 0, y[0], y[1], y[2], 0, z[0], z[1], z[2], 0, from[0], from[1], from[2], 1]);
	return m;
}

/** A value that follows its target like a weight on a spring: `f` cycles a second, `z` damping (1 does not overshoot). */
export class Spring {
	v = 0;
	constructor(
		public x = 0,
		readonly f = 3,
		readonly z = 0.6,
	) {}
	to(target: number, dt: number): number {
		const w = 2 * Math.PI * this.f;
		// Semi-implicit Euler, stable for the step sizes used here (1/60 s and finer).
		this.v += (w * w * (target - this.x) - 2 * this.z * w * this.v) * dt;
		this.x += this.v * dt;
		return this.x;
	}
	set(x: number) {
		this.x = x;
		this.v = 0;
	}
}
/** A value eased toward its target with time constant `tau` seconds (no overshoot). */
export const ease = (x: number, target: number, dt: number, tau: number) => x + (target - x) * (1 - Math.exp(-dt / Math.max(tau, 1e-4)));
/** An angle eased toward another the short way round. */
export const easeAngle = (x: number, target: number, dt: number, tau: number) => x + Math.atan2(Math.sin(target - x), Math.cos(target - x)) * (1 - Math.exp(-dt / Math.max(tau, 1e-4)));

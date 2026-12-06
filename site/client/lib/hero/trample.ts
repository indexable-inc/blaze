/**
 * The grass where a body goes through it: the fox's legs, chest and tail part the blades and the fern fronds and the
 * flowers' stems, the robot's wheels and body push them over, and where one lies down they are pressed flat; when it
 * goes they spring back, each a little after its neighbour, with the wind still in them, and where one lay long a
 * flattened nest stays and rises slowly. No blade is ever drawn inside a body.
 *
 * The bodies are the collision's capsules (hull.ts `hullFit`, fitted from the meshes the picture draws: one home
 * for where a body is), posed here from each frame's bones (`Trample.frame`, about a hundred capsules, on the CPU) and
 * handed to the GPU, where all the work on the plants is (trample.wgsl.ts): a compute pass, a thread a rooted plant,
 * solves each one's least bend out of the bodies and steps what it remembers, and the plants' vertex stage bends it
 * and puts each vertex out of the capsules. Not a field texture of pushes: the solve is each plant's own, so a blade
 * is out of a leg however thin the leg and however the blade stands, and its memory is its own (`Engine` keeps two
 * vec4s a rooted plant, 112k of them in the wide picture: 3.6 MB). scripts/hero-trample-check.ts holds it to that.
 */
import { Math } from './dmath';
import { HULL_WHO, hullFit } from './hull';
import { type M4 } from './math';
import { TRAMPLE_BODIES } from './trample.wgsl';

/** Most capsules handed to the GPU (hull.ts fits about a hundred; the buffer is 5 KB). */
export const TRAMPLE_CAPS = 160;
/** Floats in `Trample.data`: a header, each body's sphere and range, then two vec4s a capsule (trample.wgsl.ts). */
export const TRAMPLE_FLOATS = 4 * (1 + 2 * TRAMPLE_BODIES + 2 * TRAMPLE_CAPS);
/** Where capsule 0 is in `Trample.data`, in vec4s. */
const CAP0 = 1 + 2 * TRAMPLE_BODIES;
/** A step longer than this between frames (or one back) and what the plants remember is forgotten: a still, a seek. */
const FORGET = 0.5;

const most = (m: M4) => Math.max(Math.hypot(m[0], m[1], m[2]), Math.hypot(m[4], m[5], m[6]), Math.hypot(m[8], m[9], m[10]));

/** The bodies' capsules as the GPU reads them, posed for a frame. */
export class Trample {
	readonly data = new Float32Array(TRAMPLE_FLOATS);
	private caps = hullFit()
		.caps
		.slice()
		.sort((a, b) => a.who - b.who);
	private last = Number.NaN;
	constructor() {
		if (this.caps.length > TRAMPLE_CAPS) throw new Error(`trample: ${this.caps.length} capsules, room for ${TRAMPLE_CAPS}`);
		if (HULL_WHO.length > TRAMPLE_BODIES) throw new Error(`trample: ${HULL_WHO.length} bodies, room for ${TRAMPLE_BODIES} (trample.wgsl.ts TRAMPLE_BODIES)`);
		const first: number[] = HULL_WHO.map(() => -1);
		const count: number[] = HULL_WHO.map(() => 0);
		this.caps.forEach((c, i) => {
			if (first[c.who] < 0) first[c.who] = i;
			count[c.who]++;
		});
		for (let k = 0; k < TRAMPLE_BODIES; k++) this.data.set([Math.max(0, first[k] ?? 0), count[k] ?? 0, 0, 0], (1 + TRAMPLE_BODIES + k) * 4);
	}
	/** The capsules where `bones` have them, and the step from the frame before (its second `time`). */
	frame(bones: readonly M4[], time: number): Float32Array {
		const D = this.data;
		const dt = time - this.last;
		const forget = !(dt >= 0 && dt < FORGET);
		this.last = time;
		D.set([time, forget ? 0 : dt, this.caps.length, forget ? 1 : 0], 0);
		const lo = Array.from({ length: TRAMPLE_BODIES }, () => [Infinity, Infinity, Infinity]);
		const hi = Array.from({ length: TRAMPLE_BODIES }, () => [-Infinity, -Infinity, -Infinity]);
		const big = Array.from({ length: TRAMPLE_BODIES }, () => 0);
		this.caps.forEach((c, i) => {
			const ma = bones[c.bone];
			const mb = bones[c.bone2];
			const o = (CAP0 + 2 * i) * 4;
			if (!ma || !mb) {
				D.set([0, -1e3, 0, 0, 0, -1e3, 0, c.who], o);
				return;
			}
			const r = c.r * Math.max(most(ma), most(mb));
			const a = [ma[0] * c.a[0] + ma[4] * c.a[1] + ma[8] * c.a[2] + ma[12], ma[1] * c.a[0] + ma[5] * c.a[1] + ma[9] * c.a[2] + ma[13], ma[2] * c.a[0] + ma[6] * c.a[1] + ma[10] * c.a[2] + ma[14]];
			const b = [mb[0] * c.b[0] + mb[4] * c.b[1] + mb[8] * c.b[2] + mb[12], mb[1] * c.b[0] + mb[5] * c.b[1] + mb[9] * c.b[2] + mb[13], mb[2] * c.b[0] + mb[6] * c.b[1] + mb[10] * c.b[2] + mb[14]];
			D.set([a[0], a[1], a[2], r, b[0], b[1], b[2], c.who], o);
			big[c.who] = Math.max(big[c.who], r);
			for (let k = 0; k < 3; k++) {
				lo[c.who][k] = Math.min(lo[c.who][k], a[k] - r, b[k] - r);
				hi[c.who][k] = Math.max(hi[c.who][k], a[k] + r, b[k] + r);
			}
		});
		// Each body's sphere round its capsules' box; a body with nothing posed (a still without the walkers) is not there.
		for (let k = 0; k < TRAMPLE_BODIES; k++) {
			if (big[k] < 1e-4) {
				D.set([0, -1e3, 0, -1], (1 + k) * 4);
				continue;
			}
			const c = [0, 1, 2].map((j) => (lo[k][j] + hi[k][j]) / 2);
			D.set([c[0], c[1], c[2], Math.hypot(hi[k][0] - c[0], hi[k][1] - c[1], hi[k][2] - c[2])], (1 + k) * 4);
		}
		return D;
	}
}

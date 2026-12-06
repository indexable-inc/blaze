/**
 * Where the scene is heard from: the listener's head, each source as that head hears it, and the two kinds of voice
 * the sound plays through (a point `Voice`, a wide `Bed`). sound.ts and ear.ts share it; it imports only math.
 *
 * The head. The camera is orthographic and isometric, so it has no eye to put ears at; the head is put where a
 * person would stand to see the frame: on the view's axis, `HEAD_K` half-heights back from the view's centre (the wide
 * frame's edges then sit 45 degrees off the nose, as a 90-degree stereo recording angle wants). Its ears lie on the
 * camera's right axis, so it turns with the camera's yaw; it faces down the view, so a thing high on the picture is
 * a little above the nose. Zooming in (a smaller half-height) brings the head closer: the fox's sniff at the centre
 * of a close frame is several times nearer, and louder, than in the wide one. A source's place is a `Spot`: metres
 * in the head's frame (x right, y up, z ahead), and how much of it is hidden (`occ`).
 *
 * The ears: a rigid sphere for a head, no pinnae. Per source, per ear, a far-ear delay (Woodworth's interaural time
 * difference, up to 0.66 ms) and a high shelf (Brown and Duda's 1998 one-pole-one-zero head shadow: the near ear
 * gains up to +6 dB above about 1.2 kHz, the far one loses up to 20 dB), normalised so the two ears' high-frequency
 * power is constant with angle and the response straight ahead is flat. That is a Theile sphere microphone (the
 * Schoeps KFM 6), the one binaural model that plays right on loudspeakers too: no pinna notches to colour a speaker,
 * no front-loaded diffuse-field error, the low end in phase. A web page cannot tell headphones from speakers, so the
 * model that degrades gracefully wins over Chrome's PannerNode HRTF (a 2001 averaged IRCAM set, 256-tap FFT
 * convolution per source, 45 ms crossfades while moving, and pinna notches that sound like a cheap EQ on speakers).
 * Front and back are told apart only by a gentle darkening behind (a pinna's shadow, Blauert), as a sphere cannot.
 *
 * Distance: 1/r from the head (`G0` at `R_REF`, the home frame's head-to-centre distance; not closer than `R_MIN`),
 * the reverb's share growing as the direct sound falls (Zahorik 2005: the direct-to-reverberant ratio is the
 * distance cue), the scene's old darkening with distance measured from the head now (much more than ISO 9613-1 air
 * absorption gives over 20 m, which is kept for thunder's kilometres), and fog taking more. Occlusion: rays from a
 * few points across the source to the head through the solid things' boxes (ear.ts); the share blocked drops the
 * direct sound up to 7 dB and closes a low-pass toward a quarter of the source's top, while its reverb is kept (what
 * goes round a machine still fills the clearing). Maekawa's screen (1968) loses 5 dB at grazing and climbs about 3 dB
 * an octave from there (10 log(3 + 20N), N the Fresnel number); one low-pass and one gain draw that as a shelf
 * steeper above its corner, toward muffled rather than toward gone.
 *
 * Cost: every voice is native nodes (a low-pass, a gain, two delays, two shelves, a merger: ten; a bed fifteen), no
 * worklet, no script per sample; their parameters are moved only when they change.
 */
import { type V3, clamp, dot, len, sub } from './math';
import type { Solid } from './world';

/** The speed of sound, m/s, and the head's radius, m. */
export const SPEED = 343;
export const HEAD_R = 0.0875;
/** The head stands this many of the view's half-heights back from its centre (16/9: the wide frame spans 90 degrees). */
export const HEAD_K = 16 / 9;
/** The home frame's (mount.ts `FRAMES.wide`, half-height 4.6) head-to-centre distance: a source there has gain `G0`. */
export const R_REF = HEAD_K * 4.6;
export const G0 = 0.84;
/** No source is heard as nearer than this, m. */
export const R_MIN = 0.6;

/**
 * The listener's head: where it is, its axes (ears on `right`, nose on `fwd`), how far back it stands (`reach`, also
 * the frame's half-width at the centre), and the ground's middle, round which things on the ground are placed.
 */
export type Head = { at: V3; right: V3; up: V3; fwd: V3; ground: V3; reach: number };
/** A source as the head hears it: metres in the head's frame (x right, y up, z ahead), and the share of it hidden. */
export type Spot = { x: number; y: number; z: number; occ: number };
export type Air = { fog: number };

/** The head for a view: its centre, its camera's axes, its half-height; `ground` is the clearing's middle. */
export function headOf(centre: V3, axes: { right: V3; up: V3; fwd: V3 }, halfH: number, ground: V3): Head {
	const d = HEAD_K * halfH;
	const { right, up, fwd } = axes;
	return { at: [centre[0] - fwd[0] * d, centre[1] - fwd[1] * d, centre[2] - fwd[2] * d], right, up, fwd, ground, reach: d };
}

/** Where world point `p` is to the head. */
export function spotOf(h: Head, p: V3, occ = 0): Spot {
	const v = sub(p, h.at);
	return { x: dot(v, h.right), y: dot(v, h.up), z: dot(v, h.fwd), occ };
}

/** A source from world direction `dir` (unit), heard as if `r` metres off (its own level set elsewhere). */
export function dirSpot(h: Head, dir: V3, r = R_REF): Spot {
	return { x: dot(dir, h.right) * r, y: dot(dir, h.up) * r, z: dot(dir, h.fwd) * r, occ: 0 };
}

/** Where a lightning stroke's sound comes from, world direction: its bearing, raised as the nearer channel stands higher. */
export function strikeDir(bearing: number, distance: number): V3 {
	const e = Math.atan2(400, Math.max(100, distance));
	return [Math.cos(bearing) * Math.cos(e), Math.sin(e), Math.sin(bearing) * Math.cos(e)];
}

/** The lateral sine of a spot: -1 at the left ear, 0 ahead, behind or above, 1 at the right. */
export function lateral(s: Spot): number {
	const r = Math.hypot(s.x, s.y, s.z);
	return r > 1e-6 ? clamp(s.x / r, -1, 1) : 0;
}

/** What one voice's nodes are set to for a spot. */
export type Ears = { gain: number; lp: number; send: number; delayL: number; delayR: number; shelfL: number; shelfR: number; freqL: number; freqR: number };
export type EarLaw = (s: Spot, ceiling: number, air: Air) => Ears;

/** Brown and Duda's shadow coefficient at angle `th` (radians) from an ear's axis: 2 facing it, 0.1 at 150 degrees. */
const AMIN = 0.1;
const THMIN = (150 / 180) * Math.PI;
const shadow = (th: number) => 1 + AMIN / 2 + (1 - AMIN / 2) * Math.cos((th / THMIN) * Math.PI);
/** The shadow's corner: 2c/a rad/s, as Hz. */
const F_HEAD = SPEED / (Math.PI * HEAD_R);

/** The sphere head's law (see the header). */
export const earsOf: EarLaw = (s, ceiling, air) => {
	const d = Math.hypot(s.x, s.y, s.z);
	const r = Math.max(R_MIN, d);
	const sx = d > 1e-6 ? clamp(s.x / d, -1, 1) : 0;
	const sz = d > 1e-6 ? s.z / d : 1;
	// The far ear waits: Woodworth, (a/c)(phi + sin phi) at lateral angle phi.
	const phi = Math.asin(Math.abs(sx));
	const itd = (HEAD_R / SPEED) * (phi + Math.sin(phi));
	// The shadow at each ear, normalised so the ears' power sums to constant and straight ahead is flat.
	const aR = shadow(Math.acos(sx));
	const aL = shadow(Math.acos(-sx));
	const k = Math.sqrt((aL * aL + aR * aR) / 2);
	const nL = aL / k;
	const nR = aR / k;
	const db = (a: number) => clamp(20 * Math.log10(a), -24, 9);
	const fc = (a: number) => clamp(F_HEAD / Math.sqrt(a), 300, 9000);
	const occ = clamp(s.occ);
	const beyond = Math.max(0, r - R_REF);
	const far = clamp((r - 0.7 * R_REF) / 12) * air.fog;
	// ISO 9613-1 at 20 C, 50 % RH, near enough: about 1.6e-9 f^2 dB a metre; its -3 dB point.
	const airLp = Math.sqrt(3 / (1.6e-9 * r));
	const rear = clamp(-sz);
	const lp = Math.min(ceiling, 14000 * 0.86 ** beyond, airLp) * (1 - 0.6 * far) * (1 - 0.4 * rear) * (1 - 0.75 * occ);
	const g = G0 * (R_REF / r) * (1 - 0.45 * far);
	const direct = 1 - 0.55 * occ;
	return {
		gain: g * direct,
		lp: clamp(lp, 200, 16000),
		// The reverb falls slower than the direct sound, and does not fall at all behind an obstacle.
		send: clamp(0.17 * Math.sqrt(r / R_REF), 0.05, 0.5) / direct,
		delayL: sx > 0 ? itd : 0,
		delayR: sx < 0 ? itd : 0,
		shelfL: db(nL),
		shelfR: db(nR),
		freqL: fc(nL),
		freqR: fc(nR),
	};
};

/** Each parameter's step worth sending (a voice's values are not re-sent while they hold still). */
const EPS = [1, 1e-4, 1e-4, 2e-6, 2e-6, 0.02, 0.02, 2, 2];

/**
 * A point source: what goes into `input` (mono; a stereo loop is summed) comes out at the head's two ears, lowered,
 * darkened and hidden by distance and what stands between, and sent to the reverb. Each ear's level at a source
 * straight ahead is 1/sqrt 2 (the two ears' power is the source's), as the stereo panner's centre was.
 */
export class Voice {
	readonly input: GainNode;
	/** The input for a stereo loop of two independent noises: summed at their power (twice the mono mix of the two). */
	readonly wide: GainNode;
	private readonly params: AudioParam[];
	private readonly last = new Float64Array(9).fill(Number.NaN);
	lastUse = -1e9;
	constructor(
		ctx: BaseAudioContext,
		dry: AudioNode,
		wet: AudioNode,
		private readonly air: Air,
		private readonly wetK = 1,
		private readonly ceiling = 14000,
		private readonly law: EarLaw = earsOf,
	) {
		this.input = ctx.createGain();
		this.input.channelCount = 1;
		this.input.channelCountMode = 'explicit';
		this.wide = ctx.createGain();
		this.wide.channelCount = 1;
		this.wide.channelCountMode = 'explicit';
		this.wide.gain.value = 2;
		this.wide.connect(this.input);
		const lp = ctx.createBiquadFilter();
		lp.type = 'lowpass';
		lp.Q.value = 0.5;
		lp.frequency.value = ceiling;
		const out = ctx.createGain();
		const send = ctx.createGain();
		send.gain.value = 0;
		const merge = ctx.createChannelMerger(2);
		const ear = (ch: number) => {
			const d = ctx.createDelay(0.002);
			const sh = ctx.createBiquadFilter();
			sh.type = 'highshelf';
			sh.frequency.value = F_HEAD;
			out.connect(d).connect(sh).connect(merge, 0, ch);
			return { d, sh };
		};
		const L = ear(0);
		const R = ear(1);
		const base = ctx.createGain();
		base.gain.value = Math.SQRT1_2;
		this.input.connect(lp).connect(out);
		merge.connect(base).connect(dry);
		out.connect(send).connect(wet);
		this.params = [lp.frequency, out.gain, send.gain, L.d.delayTime, R.d.delayTime, L.sh.gain, R.sh.gain, L.sh.frequency, R.sh.frequency];
	}
	private values(s: Spot): number[] {
		const e = this.law(s, this.ceiling, this.air);
		return [e.lp, e.gain, e.send * this.wetK, e.delayL, e.delayR, e.shelfL, e.shelfR, e.freqL, e.freqR];
	}
	/** Eases toward a spot (a moving source); sends only what moved. */
	at(s: Spot, t: number, tau = 0.06, force = false) {
		const v = this.values(s);
		for (let i = 0; i < v.length; i++) {
			if (!Number.isFinite(v[i])) continue;
			if (!force && Math.abs(v[i] - this.last[i]) < EPS[i]) continue;
			this.params[i].setTargetAtTime(v[i], t, tau);
			this.last[i] = v[i];
		}
	}
	/** Moves there at `t` (a one-shot's place), quickly enough not to click whatever still rings. */
	jump(s: Spot, t: number) {
		this.at(s, t, 0.004, true);
	}
	/** Moves from one spot to another over `dur` seconds from `t` (a bird's flight). */
	sweep(from: Spot, to: Spot, t: number, dur: number) {
		const a = this.values(from);
		const b = this.values(to);
		for (let i = 0; i < a.length; i++) {
			if (!Number.isFinite(a[i]) || !Number.isFinite(b[i])) continue;
			const p = this.params[i];
			p.cancelScheduledValues(t);
			p.setValueAtTime(a[i], t);
			p.linearRampToValueAtTime(b[i], t + dur);
			this.last[i] = b[i];
		}
	}
}

/** Where a bed leans (`toward`, a lateral sine), how loud, how dark, and how much reaches the reverb. */
export type BedAt = { toward: number; level: number; lp: number; send: number };

/**
 * A wide source all round or across the picture (wind, rain, a thunder's roll): a stereo loop of two independent
 * noises in, out as a diffuse field the way two ears hear one: the two sides independent above about 500 Hz and one
 * below (Menzer and Faller 2009: a diffuse field's interaural coherence is near 1 under 500 Hz; two independent
 * noises at the ears sound inside the head, not around it). A Linkwitz-Riley pair splits it: the sides' highs, the
 * shared mid's lows, the high side inverted so the pair sums flat. `toward` leans it by constant power.
 */
export class Bed {
	/** A stereo bed (a loop's two decorrelated channels). */
	readonly input: GainNode;
	/**
	 * A mono sound in the bed (a one-shot: a leaf's flick in a gust, thunder's thump): at half its power in each ear and
	 * the same at both, as a centre pan gives it. (Into `input` it would come out 3 dB up above 500 Hz and 6 below,
	 * its two copies summing in phase in the mid.)
	 */
	readonly mono: GainNode;
	private readonly lp: BiquadFilterNode;
	private readonly lpMono: BiquadFilterNode;
	private readonly out: GainNode;
	private readonly send: GainNode;
	private readonly bal: GainNode[];
	constructor(ctx: BaseAudioContext, dry: AudioNode, wet: AudioNode) {
		this.input = ctx.createGain();
		this.input.channelCount = 2;
		this.input.channelCountMode = 'explicit';
		this.lp = ctx.createBiquadFilter();
		this.lp.type = 'lowpass';
		this.lp.Q.value = 0.5;
		this.lp.frequency.value = 14000;
		const split = ctx.createChannelSplitter(2);
		const merge = ctx.createChannelMerger(2);
		const mid = ctx.createGain();
		mid.channelCount = 1;
		mid.channelCountMode = 'explicit';
		// The two sides arrive as two mono connections and sum (L+R); over sqrt 2 that is the mid at a side's power.
		mid.gain.value = Math.SQRT1_2;
		const lr2 = (type: BiquadFilterType) => {
			const f = ctx.createBiquadFilter();
			f.type = type;
			f.frequency.value = 500;
			f.Q.value = 0.5;
			return f;
		};
		const midLp = lr2('lowpass');
		this.input.connect(this.lp).connect(split);
		split.connect(mid, 0);
		split.connect(mid, 1);
		mid.connect(midLp);
		this.mono = ctx.createGain();
		this.mono.channelCount = 1;
		this.mono.channelCountMode = 'explicit';
		this.mono.gain.value = Math.SQRT1_2;
		this.lpMono = ctx.createBiquadFilter();
		this.lpMono.type = 'lowpass';
		this.lpMono.Q.value = 0.5;
		this.lpMono.frequency.value = 14000;
		this.mono.connect(this.lpMono).connect(midLp);
		this.bal = [0, 1].map((ch) => {
			const side = lr2('highpass');
			const inv = ctx.createGain();
			inv.gain.value = -1;
			const b = ctx.createGain();
			split.connect(side, ch).connect(inv).connect(b);
			// A mono sound is its own mid and both sides: low-pass minus high-pass, an all-pass, at each ear.
			this.lpMono.connect(side);
			midLp.connect(b);
			b.connect(merge, 0, ch);
			return b;
		});
		this.out = ctx.createGain();
		this.send = ctx.createGain();
		this.send.gain.value = 0;
		merge.connect(this.out).connect(dry);
		this.out.connect(this.send).connect(wet);
	}
	at(a: BedAt, t: number, tau = 0.3) {
		const p = 0.8 * clamp(a.toward, -1, 1);
		const ang = ((p + 1) * Math.PI) / 4;
		ease(this.bal[0].gain, Math.SQRT2 * Math.cos(ang), t, tau);
		ease(this.bal[1].gain, Math.SQRT2 * Math.sin(ang), t, tau);
		ease(this.out.gain, a.level, t, tau);
		ease(this.lp.frequency, a.lp, t, tau);
		ease(this.lpMono.frequency, a.lp, t, tau);
		ease(this.send.gain, a.send, t, tau);
	}
}

const ease = (p: AudioParam, v: number, t: number, tau: number) => {
	if (Number.isFinite(v)) p.setTargetAtTime(v, t, tau);
};

// ---- what stands between: occlusion ----

/** The entry and exit of segment a->b (parameters 0..1) through a solid standing from the ground to its top, or null. */
function through(s: Solid, a: V3, b: V3): [number, number] | null {
	// Into the solid's frame (as world.ts `solidAt` turns it): u across, w along, y up.
	const c = Math.cos(s.yaw);
	const n = Math.sin(s.yaw);
	const ax = a[0] - s.x;
	const az = a[2] - s.z;
	const bx = b[0] - s.x;
	const bz = b[2] - s.z;
	const au = ax * c - az * n;
	const aw = ax * n + az * c;
	const du = bx * c - bz * n - au;
	const dw = bx * n + bz * c - aw;
	const dy = b[1] - a[1];
	let lo = 0;
	let hi = 1;
	const slab = (p: number, d: number, min: number, max: number) => {
		if (Math.abs(d) < 1e-9) return p >= min && p <= max;
		let t0 = (min - p) / d;
		let t1 = (max - p) / d;
		if (t0 > t1) [t0, t1] = [t1, t0];
		lo = Math.max(lo, t0);
		hi = Math.min(hi, t1);
		return lo < hi;
	};
	if (!slab(a[1], dy, 0, s.h)) return null;
	if (s.r !== undefined) {
		// A round one: the segment's span inside the circle.
		const A = du * du + dw * dw;
		const B = 2 * (au * du + aw * dw);
		const C = au * au + aw * aw - s.r * s.r;
		if (A < 1e-12) return C <= 0 ? [lo, hi] : null;
		const disc = B * B - 4 * A * C;
		if (disc <= 0) return null;
		const q = Math.sqrt(disc);
		lo = Math.max(lo, (-B - q) / (2 * A));
		hi = Math.min(hi, (-B + q) / (2 * A));
		return lo < hi ? [lo, hi] : null;
	}
	if (!slab(au, du, -s.hx, s.hx) || !slab(aw, dw, -s.hz, s.hz)) return null;
	return [lo, hi];
}

/** How much of a source at `p` the solid things hide from the head, 0..1: five rays from across the source (it has some size). */
export function occlusion(h: Head, p: V3, solids: readonly Solid[], size = 0.25): number {
	// What a source sits on or in is not between it and the head (the fire in its firebox, the kettle on its stove).
	const own = solids.filter((s) => through(s, p, p) !== null || through(s, [p[0], p[1] - 0.2, p[2]], [p[0], p[1] - 0.2, p[2]]) !== null);
	const side = h.right;
	const pts: V3[] = [p, ...[[1, 0], [-1, 0], [0, 1], [0, -1]].map(([a, b]): V3 => [p[0] + (side[0] * a + h.up[0] * b) * size, p[1] + (side[1] * a + h.up[1] * b) * size, p[2] + (side[2] * a + h.up[2] * b) * size])];
	let hidden = 0;
	for (const q of pts) {
		if (len(sub(q, h.at)) < 1e-6) continue;
		for (const s of solids) {
			if (own.includes(s)) continue;
			const hit = through(s, q, h.at);
			if (hit) {
				hidden++;
				break;
			}
		}
	}
	return hidden / pts.length;
}

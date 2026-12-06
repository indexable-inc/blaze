/**
 * The film score's instruments, as reusable voices on any Web Audio context: a Japanese chamber ensemble at the scale
 * of a mountain, and the water that plays with it. The page's CSP lets no file in from outside, so every voice is an
 * oscillator, a buffer computed here, or noise through filters.
 *
 * - shakuhachi (`shaku`, `inhale`): a breathy attack (a louder `muraiki` burst on demand), a scoop up into each note
 *   from below (meri to kari), a vibrato that arrives late in long notes, a small fall as the breath leaves, the pitch
 *   wandering a few cents, and a breath of air before a phrase; `far` puts it across the valley.
 * - koto (`koto`, `kotoSweep`): a Karplus-Strong string computed per note (a plucked noise burst near the bridge, a
 *   loss filter that leaves it bright, a fractional delay so it is in tune, the plectrum's click), now and then pressed
 *   up after the pluck (`bend`, cents), and swept across the strings.
 * - sho (`reed`, `sho`): five to eight high free reeds held as one cluster, each detuned and drifting so the cluster
 *   shimmers, the whole breathing slowly; reeds can enter one by one so the cluster rises.
 * - felt piano (`piano`): additive per note (inharmonic partials, the upper ones dying first, a fast and a slow decay),
 *   two strings a cent and a half apart, one per channel, a soft hammer and the felt's thump.
 * - low hummed choir (`hum`): three detuned voices per note through a closed-mouth vowel.
 * - taiko (`taiko`, `shime`, `pon`, `boom`): an o-daiko's membrane modes with a pitch drop and a sub tail (far: one
 *   distant hit); the shime-daiko's tight crack; a kotsuzumi's pon; the BOOM, two o-daiko, a pressure wave and a
 *   modest sub drop.
 * - sub drone (`drone`): a sine and its octave, breathing; dry, below the hall.
 * - water: the drop (`drop`), a pitched plink on DROP_NOTE, the theme's first note; small drips (`drip`); the
 *   shishi-odoshi (`trickle` filling the bamboo, its resonance rising as it fills via `fill`, then `knock`: the pour,
 *   then the hollow KON on the stone).
 *
 * A voice is played at a time on the context's clock and sounds into a `Mix` (dry, the hall's send, the drums, a lone
 * line straight to the master, the place's sound). Sustained voices return a `Held` to `release` when their part ends.
 * `voiceDemo` plays one voice alone (or `ensemble`, all of them) through a master like the film's, for
 * `bun scripts/film-audio-render.ts --voices <dir>`.
 */

export type Inst = 'shaku' | 'koto' | 'piano' | 'sho' | 'hum' | 'taiko' | 'drone' | 'drop' | 'drip' | 'knock';

/** Where the voices sound: the music dry, the hall's send, the drums, a lone line to the master, the place's sound. */
export type Mix = { dry: AudioNode; wet: AudioNode; hits: AudioNode; lone: AudioNode; amb: AudioNode };

/** A sustained voice: its fader, its sources and its nodes, for `release`. */
export type Held = { g: GainNode; srcs: AudioScheduledSourceNode[]; nodes: AudioNode[] };

/** Shakuhachi options: across the valley; cents of the scoop into the note; cents of the late vibrato; a fall at the
 *  end; a louder breath on the attack (muraiki); stereo position. */
export type Breath = { far?: boolean; bend?: number; vib?: number; fall?: number; muraiki?: boolean; pan?: number };

/** Plucked and struck options: far; pressed up `bend` cents `bendAt` seconds after the pluck; damped at `damp`. */
export type Pluck = { far?: boolean; bend?: number; bendAt?: number; damp?: number; pan?: number };

/** A melodic line: seconds from its start, MIDI note, length in seconds. */
export type Line = [dt: number, m: number, len: number][];

type Srcs = AudioScheduledSourceNode[];

/** The drop's note (A5): the theme's first note. */
export const DROP_NOTE = 81;
/** D4: the tonic. */
export const TONIC = 62;

export type Mode = 'yo' | 'in' | 'hira' | 'major';
/** The five-note scales on the tonic: yo (D E G A B), in (D Eb G A Bb), hirajoshi (D E F A Bb), major pentatonic. */
export const MODES: Record<Mode, readonly [number, number, number, number, number]> = {
	yo: [0, 2, 5, 7, 9],
	in: [0, 1, 5, 7, 8],
	hira: [0, 2, 3, 7, 8],
	major: [0, 2, 4, 7, 9],
};
/** Degree `d` (0 is the tonic, 5 the octave above) of `mode`, `oct` octaves above D4. */
export function pitch(mode: Mode, d: number, oct = 0): number {
	const i = ((d % 5) + 5) % 5;
	return TONIC + 12 * (oct + Math.floor(d / 5)) + MODES[mode][i];
}
/** The theme, by degree: A, G, E, D falling like the water, then E, G, A, B, A, back to where it began. */
const PHRASE: [number, number, number][][] = [
	[[0, 3, 1.5], [1.5, 2, 0.5], [2.0, 1, 0.7], [2.7, 0, 2.3]],
	[[0, 1, 0.5], [0.5, 2, 0.5], [1.0, 3, 0.9], [1.9, 4, 0.5], [2.4, 3, 2.6]],
];
/** Where the theme's second phrase starts, in seconds at scale 1. */
export const ANSWER = 5.4;
/** Phrase `n` (1 or 2) of the theme in `mode`, `oct` octaves above D4, `scale` times as slow. */
export function theme(mode: Mode, n: 1 | 2, oct = 0, scale = 1): Line {
	return (PHRASE[n - 1] ?? []).map(([b, d, l]) => [b * scale, pitch(mode, d, oct), l * scale]);
}

export const clamp = (x: number, a = 0, b = 1) => (x < a ? a : x > b ? b : x);
export const mtof = (m: number) => 440 * 2 ** ((m - 69) / 12);

export function mulberry32(seed: number): () => number {
	let a = seed | 0;
	return () => {
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

export function noiseBuffer(ctx: BaseAudioContext, seconds: number, rand: () => number): AudioBuffer {
	const n = Math.floor(ctx.sampleRate * seconds);
	const buf = ctx.createBuffer(2, n, ctx.sampleRate);
	for (let c = 0; c < 2; c++) {
		const d = buf.getChannelData(c);
		for (let i = 0; i < n; i++) d[i] = rand() * 2 - 1;
	}
	return buf;
}

/** A dark hall: 35 ms predelay, early reflections, a 120 ms bloom, a decay to -60 dB at 90% of `seconds` that darkens
 *  as it goes, decorrelated channels, unit energy per channel. */
export function hall(ctx: BaseAudioContext, seconds: number, rand: () => number): AudioBuffer {
	const sr = ctx.sampleRate;
	const n = Math.floor(sr * seconds);
	const pre = Math.floor(sr * 0.035);
	const buf = ctx.createBuffer(2, n, sr);
	const rt = seconds * 0.9;
	for (let c = 0; c < 2; c++) {
		const d = buf.getChannelData(c);
		let lp = 0;
		let lp2 = 0;
		for (let i = pre; i < n; i++) {
			const t = (i - pre) / sr;
			const env = Math.exp((-t * 6.91) / rt) * (t < 0.12 ? t / 0.12 : 1);
			const a = 0.55 - 0.5 * Math.min(1, t / rt);
			lp += a * (rand() * 2 - 1 - lp);
			lp2 += a * (lp - lp2);
			d[i] = lp2 * env;
		}
		for (let k = 0; k < 16; k++) {
			const i = pre + Math.floor(sr * (0.006 + rand() * 0.14));
			d[i] = (d[i] ?? 0) + (rand() - 0.5) * 0.35 * (1 - k / 16);
		}
	}
	let e = 0;
	for (let c = 0; c < 2; c++) for (const x of buf.getChannelData(c)) e += x * x;
	const k = 1 / Math.sqrt(e / 2 || 1);
	for (let c = 0; c < 2; c++) {
		const d = buf.getChannelData(c);
		for (let i = 0; i < n; i++) d[i] = (d[i] ?? 0) * k;
	}
	return buf;
}

/** Linear to 0.8, then a tanh knee that never passes 0.95: the last guard against a clip. */
export function softClip(): Float32Array<ArrayBuffer> {
	const n = 4096;
	const c = new Float32Array(n);
	for (let i = 0; i < n; i++) {
		const x = (i / (n - 1)) * 2 - 1;
		const a = Math.abs(x);
		c[i] = Math.sign(x) * (a < 0.8 ? a : 0.8 + 0.15 * Math.tanh((a - 0.8) / 0.15));
	}
	return c;
}

/** One waveform from harmonic amplitudes (the first is the fundamental). */
function wave(ctx: BaseAudioContext, amps: number[]): PeriodicWave {
	const real = new Float32Array(amps.length + 1);
	const imag = new Float32Array(amps.length + 1);
	amps.forEach((a, i) => {
		imag[i + 1] = a;
	});
	return ctx.createPeriodicWave(real, imag);
}

/** Fade a held voice to silence from `t` (time constant `tau`), stop its sources and let its nodes go. */
export function release(h: Held, t: number, tau: number): void {
	const p = h.g.gain;
	p.cancelScheduledValues(t);
	p.setValueAtTime(p.value, t);
	p.setTargetAtTime(0, t, tau);
	for (const s of h.srcs) {
		try {
			s.stop(t + tau * 8 + 0.05);
		} catch {
			// never started: nothing to stop
		}
	}
}

/** Cut a held voice at a future `t` whose own attack has finished by then. */
export function cut(h: Held, t: number, tau: number): void {
	const p = h.g.gain;
	p.cancelScheduledValues(t);
	p.setTargetAtTime(0, t, tau);
	for (const s of h.srcs) {
		try {
			s.stop(t + tau * 8 + 0.05);
		} catch {
			// never started: nothing to stop
		}
	}
}

export class Voices {
	/** Called for each note a voice plays (`m` is 0 for the unpitched). */
	onNote: ((inst: Inst, t: number, m: number) => void) | null = null;
	private readonly ctx: BaseAudioContext;
	private readonly mix: Mix;
	private readonly rand: () => number;
	private readonly noise: AudioBuffer;
	private readonly shakuWave: PeriodicWave;
	private readonly shoWave: PeriodicWave;
	private readonly humWave: PeriodicWave;
	private readonly kotoBufs = new Map<number, AudioBuffer>();
	private readonly pianoBufs = new Map<number, AudioBuffer>();
	/** The sho's reeds meet here: a band of 280 Hz to 5.2 kHz, breathing, widened into the music and the hall. */
	private readonly shoIn: GainNode;

	constructor(ctx: BaseAudioContext, mix: Mix, rand: () => number) {
		this.ctx = ctx;
		this.mix = mix;
		this.rand = rand;
		this.noise = noiseBuffer(ctx, 4, rand);
		// An open bamboo pipe: a strong fundamental, weak upper harmonics.
		this.shakuWave = wave(ctx, [1, 0.3, 0.12, 0.05, 0.025]);
		// A free reed: bright and a little nasal.
		this.shoWave = wave(ctx, [1, 0.75, 0.6, 0.45, 0.38, 0.28, 0.22, 0.17, 0.13, 0.1, 0.08, 0.06]);
		this.humWave = wave(ctx, Array.from({ length: 24 }, (_, i) => 1 / (i + 1)));

		this.shoIn = this.gain(1);
		const breathe = this.gain(1);
		this.shoIn.connect(this.filter('highpass', 280, 0.7)).connect(this.filter('lowpass', 5200, 0.6)).connect(breathe);
		const lfo = this.osc('sine', 0.11);
		lfo.connect(this.gain(0.16)).connect(breathe.gain);
		lfo.start(ctx.currentTime);
		this.widen(breathe, 0.75, 0.7);
	}

	// Node helpers.
	private gain(v: number): GainNode {
		const g = this.ctx.createGain();
		g.gain.value = v;
		return g;
	}
	private filter(type: BiquadFilterType, f: number, q: number): BiquadFilterNode {
		const b = this.ctx.createBiquadFilter();
		b.type = type;
		b.frequency.value = f;
		b.Q.value = q;
		return b;
	}
	private osc(type: OscillatorType, f: number): OscillatorNode {
		const o = this.ctx.createOscillator();
		o.type = type;
		o.frequency.value = f;
		return o;
	}
	private noiseSrc(): AudioBufferSourceNode {
		const s = this.ctx.createBufferSource();
		s.buffer = this.noise;
		s.loop = true;
		return s;
	}
	/** A slow random walk into `p`: the noise read at `hz` samples a second, linearly interpolated. */
	private drift(hz: number, depth: number, p: AudioParam, srcs: Srcs, nodes: AudioNode[]): void {
		const s = this.ctx.createBufferSource();
		s.buffer = this.noise;
		s.loop = true;
		s.playbackRate.value = hz / this.ctx.sampleRate;
		const g = this.gain(depth);
		s.connect(g).connect(p);
		srcs.push(s);
		nodes.push(g);
	}
	private lfo(hz: number, depth: number, p: AudioParam, srcs: Srcs, nodes: AudioNode[]): void {
		const o = this.osc('sine', hz);
		const g = this.gain(depth);
		o.connect(g).connect(p);
		srcs.push(o);
		nodes.push(g);
	}
	/** 0, up to `peak` in `attack`, then towards 0 with time constant `tau`. */
	private env(g: GainNode, t: number, peak: number, attack: number, tau: number): GainNode {
		g.gain.setValueAtTime(0, t);
		g.gain.linearRampToValueAtTime(peak, t + attack);
		g.gain.setTargetAtTime(0, t + attack, tau);
		return g;
	}
	private begin(s: AudioScheduledSourceNode, t: number): void {
		// Looping noise starts at a random point, so no two voices share it; a note's buffer starts at its beginning.
		if (s instanceof AudioBufferSourceNode && s.loop) s.start(t, this.rand() * 3);
		else s.start(t);
	}
	/** Start sources at `t`, stop them at `end` (Infinity: never, until `release`), and let the nodes go once ended. */
	private run(srcs: Srcs, nodes: AudioNode[], t: number, end: number): void {
		for (const s of srcs) {
			this.begin(s, t);
			if (Number.isFinite(end)) s.stop(end);
		}
		const first = srcs[0];
		if (first)
			first.onended = () => {
				for (const n of [...srcs, ...nodes]) n.disconnect();
			};
	}
	/** Into the music (dry) and the hall (wet), panned; returns the nodes made. */
	private out(from: AudioNode, dry: number, wet: number, pan: number, to: AudioNode = this.mix.dry): AudioNode[] {
		const p = this.ctx.createStereoPanner();
		p.pan.value = clamp(pan, -1, 1);
		const d = this.gain(dry);
		const w = this.gain(wet);
		from.connect(p);
		p.connect(d).connect(to);
		p.connect(w).connect(this.mix.wet);
		return [p, d, w];
	}
	/** Into the music with the right side 13 ms late, and into the hall. */
	private widen(from: AudioNode, dry: number, wet: number): AudioNode[] {
		const split = this.ctx.createChannelSplitter(2);
		const merge = this.ctx.createChannelMerger(2);
		const haas = this.ctx.createDelay(0.05);
		haas.delayTime.value = 0.013;
		const d = this.gain(dry);
		const w = this.gain(wet);
		from.connect(split);
		split.connect(merge, 0, 0);
		split.connect(haas, 1).connect(merge, 0, 1);
		merge.connect(d).connect(this.mix.dry);
		merge.connect(w).connect(this.mix.wet);
		return [split, merge, haas, d, w];
	}
	private note(inst: Inst, t: number, m: number): void {
		this.onNote?.(inst, t, m);
	}

	// Shakuhachi.

	/** One note: the scoop up from `bend` cents flat, breath noise with the tone, a late vibrato on long notes. */
	shaku(t: number, m: number, len: number, vel: number, o: Breath = {}): void {
		const f = mtof(m);
		const end = t + len;
		const far = o.far ?? false;
		const peak = 0.13 * vel;
		const srcs: Srcs = [];
		const nodes: AudioNode[] = [];
		const tone = this.ctx.createOscillator();
		tone.setPeriodicWave(this.shakuWave);
		tone.frequency.value = f;
		const bend = o.bend ?? 30 + this.rand() * 35;
		tone.detune.setValueAtTime(-bend, t);
		tone.detune.setTargetAtTime(0, t + 0.03, 0.08);
		if (len > 0.6) tone.detune.setTargetAtTime(-(o.fall ?? 18), end - 0.06, 0.1);
		srcs.push(tone);
		this.drift(3, 4, tone.detune, srcs, nodes);
		const amp = this.gain(0);
		amp.gain.setValueAtTime(0, t);
		amp.gain.linearRampToValueAtTime(peak * 0.75, t + 0.08);
		amp.gain.linearRampToValueAtTime(peak, t + Math.max(0.12, len * 0.55));
		amp.gain.linearRampToValueAtTime(peak * 0.85, end);
		amp.gain.setTargetAtTime(0, end, 0.07);
		if (len >= 0.9) {
			// The vibrato arrives late: nothing for the first half of the note, then it grows to the end.
			const late = t + Math.max(0.35, len * 0.45);
			const v = this.osc('sine', 4.8 + this.rand() * 0.7);
			const vd = this.gain(0);
			vd.gain.setValueAtTime(0, late);
			vd.gain.linearRampToValueAtTime(o.vib ?? 16, end);
			const vt = this.gain(0);
			vt.gain.setValueAtTime(0, late);
			vt.gain.linearRampToValueAtTime(peak * 0.1, end);
			v.connect(vd).connect(tone.detune);
			v.connect(vt).connect(amp.gain);
			srcs.push(v);
			nodes.push(vd, vt);
		}
		const lp = this.filter('lowpass', far ? 1500 : 3400, 0.6);
		tone.connect(amp).connect(lp);
		// The breath: noise coloured around the second and third harmonics, a burst on the attack, then a thread.
		const n = this.noiseSrc();
		const bp = this.filter('bandpass', Math.min(7000, f * 2.6), 0.7);
		const hp = this.filter('highpass', 600, 0.7);
		const ng = this.gain(0);
		ng.gain.setValueAtTime(0, t);
		ng.gain.linearRampToValueAtTime(peak * (o.muraiki ? 0.9 : 0.4), t + 0.03);
		ng.gain.setTargetAtTime(peak * 0.1, t + 0.03, 0.09);
		ng.gain.setTargetAtTime(0, end, 0.06);
		n.connect(bp).connect(hp).connect(ng).connect(lp);
		srcs.push(n);
		nodes.push(amp, lp, bp, hp, ng, ...this.out(lp, far ? 0.3 : 0.9, far ? 0.95 : 0.4, o.pan ?? -0.15));
		this.run(srcs, nodes, t, end + 0.8);
		this.note('shaku', t, m);
	}

	/** The breath before a phrase: air drawn in, then cut. */
	inhale(t: number, vel: number, far = false): void {
		const n = this.noiseSrc();
		const bp = this.filter('bandpass', 1400, 0.6);
		const g = this.gain(0);
		g.gain.setValueAtTime(0, t);
		g.gain.linearRampToValueAtTime(0.05 * vel, t + 0.32);
		g.gain.linearRampToValueAtTime(0, t + 0.38);
		n.connect(bp).connect(g);
		this.run([n], [bp, g, ...this.out(g, far ? 0.3 : 0.7, far ? 0.9 : 0.4, -0.15)], t, t + 0.45);
	}

	/** A line on the shakuhachi, with a breath before it. */
	shakuLine(t: number, line: Line, vel: number, o: Breath = {}): void {
		this.inhale(t - 0.45, vel, o.far);
		line.forEach(([dt, m, len], i) => this.shaku(t + dt, m, len, vel, { ...o, muraiki: o.muraiki && i === 0 }));
	}

	// Koto.

	/** A Karplus-Strong string for note `m`: computed once per note and kept. */
	private kotoBuf(m: number): AudioBuffer {
		const hit = this.kotoBufs.get(m);
		if (hit) return hit;
		const sr = this.ctx.sampleRate;
		const f = mtof(m);
		const t60 = clamp(3.4 - (m - 50) * 0.06, 1.1, 3.6);
		const n = Math.floor(sr * Math.min(4.5, t60 * 1.2));
		const buf = this.ctx.createBuffer(1, n, sr);
		const out = buf.getChannelData(0);
		// The loop: a delay of the period, a loss filter weighing the last sample by `s` (bright: little loss up high),
		// and a first-order all-pass for the fraction of a sample left over, so the string is in tune.
		const s = 0.3;
		const period = sr / f;
		const D = Math.max(2, Math.floor(period - s - 0.1));
		const frac = period - s - D;
		const C = (1 - frac) / (1 + frac);
		const g = 0.001 ** (1 / (f * t60));
		// The pluck: a noise burst, a little smoothed, with a notch comb for plucking near the bridge (12% along).
		const line = new Float32Array(D);
		let y = 0;
		for (let i = 0; i < D; i++) {
			y += 0.6 * (this.rand() * 2 - 1 - y);
			line[i] = y;
		}
		const p = Math.max(1, Math.round(D * 0.12));
		const ex = line.map((v, i) => v - (line[(i - p + D) % D] ?? 0));
		let mean = 0;
		for (const v of ex) mean += v;
		mean /= D;
		for (let i = 0; i < D; i++) line[i] = (ex[i] ?? 0) - mean;
		let idx = 0;
		let last = 0;
		let apIn = 0;
		let apOut = 0;
		for (let i = 0; i < n; i++) {
			const x = line[idx] ?? 0;
			const lp = (1 - s) * x + s * last;
			last = x;
			const ap = C * lp + apIn - C * apOut;
			apIn = lp;
			apOut = ap;
			line[idx] = ap * g;
			idx = idx + 1 === D ? 0 : idx + 1;
			out[i] = x;
		}
		// The plectrum (tsume) on the string: a 3 ms click.
		const click = Math.floor(sr * 0.003);
		let hp = 0;
		for (let i = 0; i < click; i++) {
			const w = this.rand() * 2 - 1;
			out[i] = (out[i] ?? 0) + (w - hp) * 0.3 * (1 - i / click);
			hp = w;
		}
		const fade = Math.floor(sr * 0.08);
		for (let i = 0; i < fade; i++) out[n - 1 - i] = (out[n - 1 - i] ?? 0) * (i / fade);
		let peak = 0;
		for (const v of out) peak = Math.max(peak, Math.abs(v));
		const k = 0.8 / (peak || 1);
		for (let i = 0; i < n; i++) out[i] = (out[i] ?? 0) * k;
		this.kotoBufs.set(m, buf);
		return buf;
	}

	/** One pluck; `bend` presses the string up after it (ato-oshi), `damp` stops it. */
	koto(t: number, m: number, vel: number, o: Pluck = {}): void {
		const src = this.ctx.createBufferSource();
		const buf = this.kotoBuf(m);
		src.buffer = buf;
		if (o.bend) {
			const at = t + (o.bendAt ?? 0.25);
			src.detune.setValueAtTime(0, at);
			src.detune.setTargetAtTime(o.bend, at, 0.07);
		}
		// The body: a lift at 2.6 kHz for the twang, a little warmth low down.
		const body = this.filter('peaking', 2600, 1.1);
		body.gain.value = 4;
		const warm = this.filter('lowshelf', 220, 0.7);
		warm.gain.value = 2;
		const lp = this.filter('lowpass', o.far ? 1800 : 9000, 0.5);
		const g = this.gain(0.85 * vel);
		if (o.damp !== undefined) g.gain.setTargetAtTime(0, t + o.damp, 0.06);
		src.connect(body).connect(warm).connect(lp).connect(g);
		const end = t + Math.min(buf.duration, o.damp !== undefined ? o.damp + 0.5 : Infinity);
		this.run([src], [body, warm, lp, g, ...this.out(g, o.far ? 0.35 : 0.85, o.far ? 0.9 : 0.35, o.pan ?? 0.25 + (m - 66) / 60)], t, end);
		this.note('koto', t, m);
	}

	/** A sweep across the strings: `ms` in order, `step` seconds apart, growing to `vel`. */
	kotoSweep(t: number, ms: number[], step: number, vel: number, o: Pluck = {}): void {
		ms.forEach((m, i) => this.koto(t + i * step, m, vel * (0.55 + (0.45 * i) / Math.max(1, ms.length - 1)), o));
	}

	// Felt piano.

	/** An additive felt-piano note for `m`, stereo (one string per channel), computed once and kept. */
	private pianoBuf(m: number): AudioBuffer {
		const hit = this.pianoBufs.get(m);
		if (hit) return hit;
		const sr = this.ctx.sampleRate;
		const f0 = mtof(m);
		const t1 = clamp(7 * 2 ** (-(m - 48) / 20), 1.6, 9);
		const n = Math.floor(sr * Math.min(6, t1 * 0.8 + 0.6));
		const buf = this.ctx.createBuffer(2, n, sr);
		const inh = 0.00022 * 2 ** ((m - 60) / 18);
		for (let c = 0; c < 2; c++) {
			const d = buf.getChannelData(c);
			const cents = c ? 0.75 : -0.75;
			for (let k = 1; k <= 10; k++) {
				const fk = k * f0 * Math.sqrt(1 + inh * k * k) * 2 ** (cents / 1200);
				if (fk > 7000) break;
				// A soft hammer struck 13% along the string: few upper partials, and those die first.
				const a = (Math.abs(Math.sin(Math.PI * k * 0.13)) / k ** 1.3) * Math.exp(-(k - 1) * 0.25);
				const tk = t1 / (1 + 0.55 * (k - 1));
				const w = (2 * Math.PI * fk) / sr;
				const cw = Math.cos(w);
				const sw = Math.sin(w);
				let re = 1;
				let im = 0;
				let e1 = 0.6 * a;
				let e2 = 0.4 * a;
				const d1 = Math.exp(-1 / (sr * tk * 0.22));
				const d2 = Math.exp(-1 / (sr * tk));
				for (let i = 0; i < n; i++) {
					d[i] = (d[i] ?? 0) + (e1 + e2) * im;
					const r = re * cw - im * sw;
					im = re * sw + im * cw;
					re = r;
					e1 *= d1;
					e2 *= d2;
				}
			}
		}
		// The felt: a dull thump and a low knock under the first 30 ms, and a 6 ms attack.
		const thump = Math.floor(sr * 0.03);
		const att = Math.floor(sr * 0.006);
		const fade = Math.floor(sr * 0.3);
		let lp = 0;
		const add = new Float32Array(thump);
		for (let i = 0; i < thump; i++) {
			lp += 0.08 * (this.rand() * 2 - 1 - lp);
			add[i] = (lp * 0.5 + Math.sin((2 * Math.PI * 90 * i) / sr) * 0.05 * Math.exp(-i / (sr * 0.02))) * (1 - i / thump);
		}
		let peak = 0;
		for (let c = 0; c < 2; c++) {
			const d = buf.getChannelData(c);
			for (let i = 0; i < thump; i++) d[i] = (d[i] ?? 0) + (add[i] ?? 0);
			for (let i = 0; i < att; i++) d[i] = (d[i] ?? 0) * (i / att);
			for (let i = 0; i < fade; i++) d[n - 1 - i] = (d[n - 1 - i] ?? 0) * (i / fade);
			for (const v of d) peak = Math.max(peak, Math.abs(v));
		}
		const k = 0.8 / (peak || 1);
		for (let c = 0; c < 2; c++) {
			const d = buf.getChannelData(c);
			for (let i = 0; i < n; i++) d[i] = (d[i] ?? 0) * k;
		}
		this.pianoBufs.set(m, buf);
		return buf;
	}

	/** One felt-piano note; softer is darker; `damp` lifts the key. */
	piano(t: number, m: number, vel: number, o: Pluck = {}): void {
		const src = this.ctx.createBufferSource();
		const buf = this.pianoBuf(m);
		src.buffer = buf;
		const lp = this.filter('lowpass', o.far ? 1200 : 900 + 3600 * clamp(vel), 0.5);
		const g = this.gain(0.55 * vel);
		if (o.damp !== undefined) g.gain.setTargetAtTime(0, t + o.damp, 0.12);
		src.connect(lp).connect(g);
		const end = t + Math.min(buf.duration, o.damp !== undefined ? o.damp + 0.8 : Infinity);
		this.run([src], [lp, g, ...this.out(g, o.far ? 0.35 : 0.8, o.far ? 0.9 : 0.45, o.pan ?? (m - 62) / 70)], t, end);
		this.note('piano', t, m);
	}

	/** Notes struck together (a chord) or rolled `roll` seconds apart. */
	pianoChord(t: number, ms: number[], vel: number, roll = 0, o: Pluck = {}): void {
		ms.forEach((m, i) => this.piano(t + i * roll, m, vel, o));
	}

	// Sho.

	/** One reed, from `t` (swelling in over `attack`) to `end` (Infinity: until released). */
	reed(t: number, m: number, end: number, vel: number, attack: number, releaseFor = 1.2): Held {
		const srcs: Srcs = [];
		const nodes: AudioNode[] = [];
		const o = this.ctx.createOscillator();
		o.setPeriodicWave(this.shoWave);
		o.frequency.value = mtof(m);
		o.detune.value = (this.rand() - 0.5) * 8;
		srcs.push(o);
		this.drift(0.5, 4, o.detune, srcs, nodes);
		const g = this.gain(0);
		g.gain.setValueAtTime(0, t);
		g.gain.linearRampToValueAtTime(vel, t + attack);
		if (Number.isFinite(end)) g.gain.setTargetAtTime(0, end - releaseFor, releaseFor / 3);
		o.connect(g).connect(this.shoIn);
		nodes.push(g);
		this.run(srcs, nodes, t, end + 0.3);
		this.note('sho', t, m);
		return { g, srcs, nodes };
	}

	/** A cluster of reeds; with `stagger`, they enter one by one and the cluster rises. */
	sho(t: number, ms: number[], end: number, vel: number, attack: number, stagger = 0): Held[] {
		return ms.map((m, i) => this.reed(t + i * stagger, m, end, vel, attack));
	}

	// Low hummed choir.

	/** Three voices per note, a few cents apart, each with its own slow vibrato, through a closed-mouth vowel. */
	hum(t: number, ms: number[], end: number, vel: number, attack: number): Held {
		const srcs: Srcs = [];
		const nodes: AudioNode[] = [];
		const sum = this.gain(1 / ms.length);
		for (const m of ms)
			for (const c of [-7, 0, 6]) {
				const o = this.ctx.createOscillator();
				o.setPeriodicWave(this.humWave);
				o.frequency.value = mtof(m);
				o.detune.value = c + (this.rand() - 0.5) * 3;
				this.lfo(4.4 + this.rand() * 0.8, 7, o.detune, srcs, nodes);
				o.connect(sum);
				srcs.push(o);
			}
		const f1 = this.filter('bandpass', 320, 2.5);
		const f2 = this.filter('bandpass', 760, 5);
		const g2 = this.gain(0.35);
		const lp = this.filter('lowpass', 1100, 0.5);
		const g = this.gain(0);
		g.gain.setValueAtTime(0, t);
		g.gain.linearRampToValueAtTime(vel, t + attack);
		if (Number.isFinite(end)) g.gain.setTargetAtTime(0, end - 1, 0.35);
		sum.connect(f1).connect(g);
		sum.connect(f2).connect(g2).connect(g);
		g.connect(lp);
		nodes.push(sum, f1, f2, g2, lp, g, ...this.widen(lp, 0.8, 0.6));
		this.run(srcs, nodes, t, end + 0.3);
		this.note('hum', t, ms[0] ?? 0);
		return { g, srcs, nodes };
	}

	// Drums.

	/** An o-daiko: membrane modes with a pitch drop, the skin and the stick, a sub tail. `far`: one distant hit. */
	taiko(t: number, vel: number, o: { far?: boolean; f0?: number; tail?: number } = {}): void {
		const f0 = o.f0 ?? 60;
		const srcs: Srcs = [];
		const bus = this.gain(o.far ? 0.4 : 1);
		const lp = this.filter('lowpass', o.far ? 520 : 5000, 0.5);
		const wet = this.gain(o.far ? 1.4 : 0.45);
		bus.connect(lp).connect(this.mix.hits);
		lp.connect(wet).connect(this.mix.wet);
		const nodes: AudioNode[] = [bus, lp, wet];
		const modes: [number, number, number][] = [[1, 1, 0.42], [1.58, 0.45, 0.2], [2.14, 0.28, 0.13], [2.65, 0.18, 0.08], [3.4, 0.1, 0.05]];
		for (const [r, a, tau] of modes) {
			const f = f0 * r;
			const s = this.osc('sine', f);
			s.frequency.setValueAtTime(f * 1.45, t);
			s.frequency.exponentialRampToValueAtTime(f, t + 0.06);
			const g = this.env(this.gain(0), t, a * vel * 0.9, 0.002, tau);
			s.connect(g).connect(bus);
			srcs.push(s);
			nodes.push(g);
		}
		const skin = this.noiseSrc();
		const sb = this.filter('bandpass', 900, 0.7);
		const sg = this.env(this.gain(0), t, 0.5 * vel, 0.001, 0.025);
		skin.connect(sb).connect(sg).connect(bus);
		const stick = this.noiseSrc();
		const sh = this.filter('highpass', 3000, 0.7);
		const kg = this.env(this.gain(0), t, 0.12 * vel, 0.001, 0.012);
		stick.connect(sh).connect(kg).connect(bus);
		const sub = this.osc('sine', 40);
		const ug = this.env(this.gain(0), t, 0.22 * vel * (o.tail ?? 1) * (o.far ? 0.5 : 1), 0.01, 0.8);
		sub.connect(ug).connect(this.mix.hits);
		srcs.push(skin, stick, sub);
		nodes.push(sb, sg, sh, kg, ug);
		this.run(srcs, nodes, t, t + 3.5);
		this.note('taiko', t, 0);
	}

	/** The shime-daiko: a tight, high crack. */
	shime(t: number, vel: number): void {
		const s = this.osc('sine', 420);
		s.frequency.setValueAtTime(600, t);
		s.frequency.exponentialRampToValueAtTime(420, t + 0.012);
		const g = this.env(this.gain(0), t, 0.3 * vel, 0.001, 0.05);
		const n = this.noiseSrc();
		const bp = this.filter('bandpass', 3000, 0.9);
		const ng = this.env(this.gain(0), t, 0.25 * vel, 0.001, 0.015);
		const w = this.gain(0.25);
		s.connect(g).connect(this.mix.hits);
		n.connect(bp).connect(ng).connect(this.mix.hits);
		g.connect(w).connect(this.mix.wet);
		ng.connect(w);
		this.run([s, n], [g, bp, ng, w], t, t + 0.5);
		this.note('taiko', t, 0);
	}

	/** The kotsuzumi's pon: a tone that falls as it rings, and the palm's click. */
	pon(t: number, vel: number): void {
		const s = this.osc('sine', 330);
		s.frequency.setValueAtTime(330, t);
		s.frequency.exponentialRampToValueAtTime(255, t + 0.15);
		const g = this.env(this.gain(0), t, 0.35 * vel, 0.002, 0.2);
		const s2 = this.osc('sine', 760);
		const g2 = this.env(this.gain(0), t, 0.1 * vel, 0.001, 0.05);
		const n = this.noiseSrc();
		const bp = this.filter('bandpass', 1500, 1);
		const ng = this.env(this.gain(0), t, 0.2 * vel, 0.001, 0.01);
		const w = this.gain(0.6);
		s.connect(g).connect(this.mix.hits);
		s2.connect(g2).connect(this.mix.hits);
		n.connect(bp).connect(ng).connect(this.mix.hits);
		for (const x of [g, g2, ng]) x.connect(w);
		w.connect(this.mix.wet);
		this.run([s, s2, n], [g, g2, bp, ng, w], t, t + 1.2);
		this.note('taiko', t, 0);
	}

	/** The BOOM: two o-daiko, a pressure wave and a modest sub drop (a big sub holds the limiter down). */
	boom(t: number, vel = 1): void {
		this.taiko(t, vel, { f0: 52, tail: 1.3 });
		this.taiko(t + 0.012, 0.8 * vel, { f0: 68 });
		const n = this.noiseSrc();
		const lp = this.filter('lowpass', 300, 0.7);
		const g = this.env(this.gain(0), t, 0.5 * vel, 0.01, 0.6);
		const w = this.gain(0.4);
		n.connect(lp).connect(g).connect(this.mix.hits);
		g.connect(w).connect(this.mix.wet);
		const s = this.osc('sine', 72);
		s.frequency.setValueAtTime(72, t);
		s.frequency.exponentialRampToValueAtTime(34, t + 1.1);
		const sg = this.env(this.gain(0), t, 0.28 * vel, 0.01, 0.9);
		s.connect(sg).connect(this.mix.hits);
		this.run([n, s], [lp, g, w, sg], t, t + 5);
	}

	// The deep.

	/** A sub drone: a sine and its octave, breathing over 9 s; dry, below the hall. */
	drone(t: number, m: number, vel: number, attack: number, end = Infinity): Held {
		const srcs: Srcs = [];
		const nodes: AudioNode[] = [];
		const f = mtof(m);
		const a = this.osc('sine', f);
		const b = this.osc('sine', f * 2);
		const bg = this.gain(0.25);
		const sum = this.gain(1);
		a.connect(sum);
		b.connect(bg).connect(sum);
		const breathe = this.gain(1);
		this.lfo(1 / 9, 0.2, breathe.gain, srcs, nodes);
		const g = this.gain(0);
		g.gain.setValueAtTime(0, t);
		g.gain.linearRampToValueAtTime(vel, t + attack);
		if (Number.isFinite(end)) g.gain.setTargetAtTime(0, end - 1.5, 0.5);
		sum.connect(breathe).connect(g).connect(this.mix.dry);
		srcs.push(a, b);
		nodes.push(bg, sum, breathe, g);
		this.run(srcs, nodes, t, end + 0.5);
		this.note('drone', t, m);
		return { g, srcs, nodes };
	}

	// Water.

	/** The drop: a plink that settles onto `m` from a little below, a tick of impact, and a long hall. */
	drop(t: number, m = DROP_NOTE, vel = 1): void {
		const f = mtof(m);
		const s = this.osc('sine', f);
		s.frequency.setValueAtTime(f * 0.82, t);
		s.frequency.exponentialRampToValueAtTime(f, t + 0.018);
		s.frequency.setTargetAtTime(f * 1.002, t + 0.05, 0.4);
		const g = this.env(this.gain(0), t, 0.25 * vel, 0.002, 0.45);
		const s2 = this.osc('sine', f * 2);
		const g2 = this.env(this.gain(0), t, 0.03 * vel, 0.002, 0.08);
		const n = this.noiseSrc();
		const hp = this.filter('highpass', 3000, 0.7);
		const ng = this.env(this.gain(0), t, 0.04 * vel, 0.0005, 0.004);
		const sum = this.gain(1);
		s.connect(g).connect(sum);
		s2.connect(g2).connect(sum);
		n.connect(hp).connect(ng).connect(sum);
		this.run([s, s2, n], [g, g2, hp, ng, sum, ...this.out(sum, 0.8, 0.9, 0, this.mix.lone)], t, t + 3);
		this.note('drop', t, m);
	}

	/** A small drip on `m`: shorter and quieter than the drop. */
	drip(t: number, m: number, vel: number, pan = 0): void {
		const f = mtof(m);
		const s = this.osc('sine', f);
		s.frequency.setValueAtTime(f * 0.8, t);
		s.frequency.exponentialRampToValueAtTime(f, t + 0.012);
		const g = this.env(this.gain(0), t, 0.12 * vel, 0.002, 0.06 + this.rand() * 0.05);
		s.connect(g);
		this.run([s], [g, ...this.out(g, 0.8, 0.5, pan, this.mix.amb)], t, t + 0.8);
		this.note('drip', t, m);
	}

	/** The thin stream into the shishi-odoshi's bamboo: bubbling noise through the tube's resonance, which `fill`
	 *  raises as the tube fills. Returns the held trickle and the resonance's frequency. */
	trickle(t: number, vel: number): { held: Held; fill: AudioParam } {
		const srcs: Srcs = [];
		const nodes: AudioNode[] = [];
		const n = this.noiseSrc();
		const hp = this.filter('highpass', 1200, 0.7);
		const res = this.filter('bandpass', 450, 6);
		const bub = this.gain(0.5);
		this.drift(25, 0.5, bub.gain, srcs, nodes);
		const thin = this.noiseSrc();
		const th = this.filter('highpass', 3500, 0.7);
		const tg = this.gain(0.1);
		const g = this.gain(0);
		g.gain.setValueAtTime(0, t);
		g.gain.linearRampToValueAtTime(0.12 * vel, t + 1);
		n.connect(hp).connect(res).connect(bub).connect(g);
		thin.connect(th).connect(tg).connect(g);
		srcs.push(n, thin);
		nodes.push(hp, res, bub, th, tg, g, ...this.out(g, 0.9, 0.3, -0.25, this.mix.amb));
		this.run(srcs, nodes, t, Infinity);
		return { held: { g, srcs, nodes }, fill: res.frequency };
	}

	/** The tube filling from `from` to `to` (the knock): its resonance rises from 450 Hz to 1.15 kHz. */
	fill(p: AudioParam, from: number, to: number): void {
		p.setValueAtTime(450, from);
		p.linearRampToValueAtTime(1150, to);
	}

	/** The shishi-odoshi tips and pours (0.85 s before `t`), swings back and KNOCKS on the stone at `t`: a hollow
	 *  bamboo tone, a woody click and the stone's thud. */
	knock(t: number, vel: number): void {
		const tp = t - 0.85;
		const pn = this.noiseSrc();
		const pb = this.filter('bandpass', 1100, 0.8);
		const pg = this.gain(0);
		pg.gain.setValueAtTime(0, tp);
		pg.gain.linearRampToValueAtTime(0.06 * vel, tp + 0.03);
		pg.gain.setTargetAtTime(0, tp + 0.08, 0.14);
		pn.connect(pb).connect(pg);
		this.run([pn], [pb, pg, ...this.out(pg, 0.8, 0.4, -0.25, this.mix.amb)], tp, tp + 0.8);
		const sum = this.gain(1);
		const srcs: Srcs = [];
		const nodes: AudioNode[] = [sum];
		const tube: [number, number, number][] = [[470, 0.5, 0.08], [1180, 0.3, 0.045], [2350, 0.15, 0.025], [130, 0.35, 0.05]];
		for (const [f, a, tau] of tube) {
			const s = this.osc('sine', f);
			const g = this.env(this.gain(0), t, a * vel, 0.0008, tau);
			s.connect(g).connect(sum);
			srcs.push(s);
			nodes.push(g);
		}
		const n = this.noiseSrc();
		const bp = this.filter('bandpass', 2200, 1);
		const ng = this.env(this.gain(0), t, 0.4 * vel, 0.0005, 0.006);
		n.connect(bp).connect(ng).connect(sum);
		srcs.push(n);
		nodes.push(bp, ng, ...this.out(sum, 0.9, 0.85, -0.25, this.mix.amb));
		this.run(srcs, nodes, t, t + 1);
		this.note('knock', t, 0);
	}
}

// The demos: each voice alone, as it would sound in the film, through a master like the film's.

type Demo = { seconds: number; play(v: Voices, t: number): void };

/** Each voice alone, and `ensemble`: a short sketch with all of them, to judge the blend. */
export const VOICE_DEMOS: Record<string, Demo> = {
	shakuhachi: {
		seconds: 19,
		play: (v, t) => {
			v.shakuLine(t + 0.8, theme('yo', 1), 0.8, { muraiki: true });
			v.shakuLine(t + 0.8 + ANSWER, theme('yo', 2), 0.8);
			// Winter, across the valley: in, slow.
			v.shakuLine(t + 12, theme('in', 1, 0, 1.2), 0.8, { far: true });
		},
	},
	koto: {
		seconds: 15,
		play: (v, t) => {
			// The water running down the theme in eighths.
			const cells = [[3, 2, 1, 0], [4, 3, 2, 1], [3, 2, 1, 0], [1, 0, -1, -2]];
			let k = 0;
			for (let rep = 0; rep < 2; rep++)
				for (const cell of cells)
					for (const [j, d] of cell.entries()) {
						v.koto(t + 0.4 + k * 0.3, pitch('yo', d, 1), j === 0 ? 0.6 : 0.38);
						if (k % 8 === 0) v.koto(t + 0.4 + k * 0.3, k % 16 === 0 ? 50 : 45, 0.5);
						k++;
					}
			// A press up a whole step after the pluck, then a sweep up the strings into a low strike.
			v.koto(t + 10.4, 69, 0.7, { bend: 200, bendAt: 0.35 });
			v.kotoSweep(t + 12.2, [62, 64, 67, 69, 71, 74, 76, 79, 81, 83, 86], 0.03, 0.8);
			v.koto(t + 12.55, 50, 0.9);
			v.koto(t + 12.55, 57, 0.7);
		},
	},
	sho: {
		seconds: 15,
		play: (v, t) => {
			// First light: an aitake-like cluster in yo, held and breathing.
			v.sho(t + 0.3, [79, 83, 86, 88, 93], t + 6.6, 0.07, 2.5);
			// The last dawn: major, rising reed by reed.
			v.sho(t + 7, [74, 81, 76, 83, 78, 86, 93, 88], t + 14.4, 0.06, 1.8, 0.45);
		},
	},
	piano: {
		seconds: 16,
		play: (v, t) => {
			v.pianoChord(t + 0.5, [38, 45, 50], 0.45, 0.08);
			for (const [dt, m] of theme('yo', 1, 1)) v.piano(t + 0.5 + dt, m, 0.55);
			v.pianoChord(t + 0.5 + 2.7, [43, 50, 55], 0.35, 0.1);
			for (const [dt, m] of theme('yo', 2, 1)) v.piano(t + 0.5 + ANSWER + dt, m, 0.5);
			v.pianoChord(t + 0.5 + ANSWER, [40, 47, 55], 0.35, 0.1);
			v.pianoChord(t + 0.5 + ANSWER + 2.4, [38, 45, 50, 57], 0.4, 0.12);
		},
	},
	taiko: {
		seconds: 16,
		play: (v, t) => {
			v.taiko(t + 0.5, 0.5, { far: true });
			// o-daiko on a 0.6 s beat with space; the shime in eighths under it.
			const B = 0.6;
			const at = t + 3;
			for (let bar = 0; bar < 3; bar++)
				for (const [b, vel] of [[0, 1], [1.5, 0.6], [2, 0.8], [3, 0.7]] as const) v.taiko(at + (bar * 4 + b) * B, vel);
			for (let k = 0; k < 24; k++) v.shime(at + k * (B / 2), k % 2 ? 0.35 : 0.55);
			for (const b of [1, 5, 9]) v.pon(at + b * B, 0.6);
			v.boom(at + 12 * B);
		},
	},
	drone: {
		seconds: 10,
		play: (v, t) => {
			v.drone(t, 26, 0.2, 2.5, t + 9.5);
			v.drone(t + 1, 33, 0.09, 3, t + 9.5);
		},
	},
	drop: {
		seconds: 12,
		play: (v, t) => {
			v.drop(t + 0.5);
			[88, 86, 91, 83, 93, 88].forEach((m, i) => v.drip(t + 3 + i * 0.37 + (i % 2) * 0.11, m, 0.7, (i % 3) - 1));
			v.drop(t + 7);
		},
	},
	shishiodoshi: {
		seconds: 16,
		play: (v, t) => {
			const { fill } = v.trickle(t, 1);
			v.fill(fill, t, t + 4.15);
			v.knock(t + 5, 1);
			v.fill(fill, t + 5.4, t + 10.65);
			v.knock(t + 11.5, 1);
		},
	},
	hum: {
		seconds: 12,
		play: (v, t) => {
			v.hum(t + 0.3, [38, 45, 50], t + 10.5, 0.4, 3.5);
		},
	},
	ensemble: {
		seconds: 26,
		play: (v, t) => {
			v.drone(t, 26, 0.14, 4, t + 24);
			v.taiko(t + 0.8, 0.5, { far: true });
			v.sho(t + 1.5, [79, 83, 86, 88, 93], t + 11, 0.05, 3);
			v.drop(t + 4);
			for (const [dt, m] of theme('yo', 1, 1).slice(1)) v.piano(t + 4 + dt, m, 0.5);
			v.pianoChord(t + 6.7, [50, 57], 0.35, 0.1);
			v.shakuLine(t + 9.4, theme('yo', 2), 0.75);
			v.kotoSweep(t + 14.3, [62, 64, 67, 69, 71, 74, 76, 78, 81], 0.03, 0.75);
			v.boom(t + 14.6);
			for (const [b, vel] of [[1.5, 0.6], [2, 0.8], [3, 0.7], [4, 1], [5.5, 0.6], [6, 0.8], [7, 0.7]] as const) v.taiko(t + 14.6 + b * 0.6, vel);
			v.shakuLine(t + 15.2, theme('major', 1, 1, 0.8), 0.9, { muraiki: true });
			v.sho(t + 15.2, [74, 76, 78, 81, 83, 86], t + 22, 0.06, 1.2);
			v.pianoChord(t + 15.2, [38, 50, 57, 62], 0.6, 0.02);
			v.hum(t + 16, [38, 45], t + 22, 0.25, 2.5);
			v.drop(t + 23.2);
		},
	},
};

/** Play demo `name` on `ctx` from time 0, through a master like the film's (a hall, a gentle glue, a limiter, a
 *  soft clip). Returns the notes played, as they are played. */
export function voiceDemo(ctx: BaseAudioContext, name: string, seed = 7): { inst: Inst; t: number; m: number }[] {
	const demo = VOICE_DEMOS[name];
	if (!demo) throw new Error(`film-voices: no demo ${name} (there are ${Object.keys(VOICE_DEMOS).join(', ')})`);
	const rand = mulberry32(seed);
	const g = (v: number) => {
		const x = ctx.createGain();
		x.gain.value = v;
		return x;
	};
	const comp = (threshold: number, knee: number, ratio: number, attack: number, rel: number) => {
		const c = ctx.createDynamicsCompressor();
		c.threshold.value = threshold;
		c.knee.value = knee;
		c.ratio.value = ratio;
		c.attack.value = attack;
		c.release.value = rel;
		return c;
	};
	const pre = g(0.62);
	const clip = ctx.createWaveShaper();
	clip.curve = softClip();
	clip.oversample = '2x';
	pre.connect(comp(-14, 10, 1.6, 0.05, 0.6)).connect(comp(-4, 0, 20, 0.003, 0.35)).connect(g(0.86)).connect(clip).connect(ctx.destination);
	const wet = g(1);
	const hp = ctx.createBiquadFilter();
	hp.type = 'highpass';
	hp.frequency.value = 120;
	hp.Q.value = 0.6;
	const verb = ctx.createConvolver();
	verb.normalize = false;
	verb.buffer = hall(ctx, 9.5, rand);
	wet.connect(hp).connect(verb).connect(pre);
	const dry = g(1);
	const hits = g(0.6);
	const lone = g(1);
	const amb = g(1);
	for (const x of [dry, hits, lone, amb]) x.connect(pre);
	const v = new Voices(ctx, { dry, wet, hits, lone, amb }, rand);
	const played: { inst: Inst; t: number; m: number }[] = [];
	v.onNote = (inst, t, m) => played.push({ inst, t, m });
	demo.play(v, 0.05);
	return played;
}

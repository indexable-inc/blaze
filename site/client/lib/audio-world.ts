/**
 * Unified acoustic world for https://ix.dev/blaze/.
 *
 * One shared, lazily initialized Web Audio graph used by both:
 * - the continuous ambient felt-piano piece (`ambient-piano.ts`, starts gently ~10 s after page load)
 * - the interactive "First fire" hero scene SFX & ambience (`hero/sound.ts` + `hero/ear.ts`)
 *
 * Acoustic chain:
 *   [Dry sources] ──> dryBus ──────────────────────┐
 *                                                  ├──> warmTapeShaper (tanh 1.45, 2x) ──> gentleComp ──> destination
 *   [Wet sends]   ──> wetSend ──> darkHall (5.2s)  │
 *                     ──> 170 Hz HP ──> 2600 Hz LP │
 *                     ──> tapeWowDelay ──> wetRet ─┘
 *
 * Design guarantees:
 * - Zero AudioContext or buffer allocations at page load (t = 0) so opening-scene startup stays untouched.
 * - Early user gestures silently prime/unlock the shared AudioContext without generating the 5.2 s IR yet.
 * - Shared pink noise, brown noise, felt-hammer noise, and dark-hall IR buffers are pre-baked ONCE on first sound.
 * - Musical SFX helpers are harmonized to the exact F Major / Lydian palette (F, G, A, C, D, E) used by the piano.
 */

export const F_MAJOR_LYDIAN_SCALE = [53, 55, 57, 60, 62, 64, 65, 67, 69, 72, 74, 76] as const;

export function midiToFreq(midi: number): number {
	return 440 * 2 ** ((midi - 69) / 12);
}

export type SharedAudioGraph = {
	readonly ctx: AudioContext;
	/** Main dry bus entering the warm tape saturator + limiter. */
	readonly dryBus: GainNode;
	/** Shared 5.2 s dark wooden hall reverb send (with subtle tape wow/flutter). */
	readonly wetSend: GainNode;
	/** Pre-baked warm felt-hammer pink noise (80 ms, mono). */
	readonly hammerNoise: AudioBuffer;
	/** Pre-baked seamless warm pink noise (3 s, mono) for organic tactile SFX. */
	readonly pinkNoise: AudioBuffer;
	/** Pre-baked seamless soft brown noise (3 s, mono) for warm thumps, puffs & air. */
	readonly brownNoise: AudioBuffer;
	/** Pre-baked 5.2 s dark wooden hall impulse response (stereo). */
	readonly hallIR: AudioBuffer;
};

export type SharedAudioWorld = {
	readonly ctx: AudioContext | null;
	/** True while the ambient felt piano is actively playing (used by hero ambience for gentle ~2.5 dB mix breathing). */
	readonly pianoPlaying: boolean;
	/** Returns or creates the single shared AudioContext (lightweight — does not bake reverb IR yet). */
	ensureContext(): AudioContext | null;
	/** Silently unlocks/primes the shared AudioContext inside a user gesture with zero heavy buffer work. */
	prime(): AudioContext | null;
	/** Lazily builds and returns the shared acoustic master chain and pre-baked noise/IR buffers. */
	ensureGraph(): SharedAudioGraph | null;
	/** Subscribes to AudioContext state transitions (e.g. suspended -> running). */
	onStateChange(fn: (state: AudioContextState) => void): () => void;
	/** Updates whether the felt piano is currently playing and notifies subscribers. */
	setPianoPlaying(playing: boolean): void;
	/** Subscribes to felt-piano playback state for gentle ambient mix ducking. */
	onPianoChange(fn: (playing: boolean) => void): () => void;
};

function getAudioContextCtor(): typeof AudioContext | null {
	const g = globalThis as typeof globalThis & { webkitAudioContext?: typeof AudioContext };
	return g.AudioContext ?? g.webkitAudioContext ?? null;
}

export function createSoftClipCurve(amount: number): Float32Array<ArrayBuffer> {
	const samples = 1024;
	const curve = new Float32Array(new ArrayBuffer(samples * 4));
	const norm = Math.tanh(amount);
	for (let i = 0; i < samples; i++) {
		const x = (i * 2) / samples - 1;
		curve[i] = Math.tanh(x * amount) / norm;
	}
	return curve;
}

export function createDarkHallIR(audioCtx: BaseAudioContext, duration = 5.2): AudioBuffer {
	const rate = audioCtx.sampleRate;
	const length = Math.floor(rate * duration);
	const buffer = audioCtx.createBuffer(2, length, rate);
	const preDelaySamples = Math.floor(rate * 0.024);
	const bloomSamples = Math.floor(rate * 0.055);

	for (let ch = 0; ch < 2; ch++) {
		const data = buffer.getChannelData(ch);
		let lp = 0;
		let lp2 = 0;
		for (let i = 0; i < length; i++) {
			if (i < preDelaySamples) {
				data[i] = 0;
				continue;
			}
			const t = (i - preDelaySamples) / (length - preDelaySamples);
			const bloom = i - preDelaySamples < bloomSamples ? (i - preDelaySamples) / bloomSamples : 1;
			const decay = (1 - t) ** 2.75 * bloom;
			const white = Math.random() * 2 - 1;
			const alpha = 0.22 * (1 - t * 0.65) + 0.03;
			lp += alpha * (white - lp);
			lp2 += alpha * 0.85 * (lp - lp2);
			data[i] = lp2 * decay * 1.45;
		}
	}
	return buffer;
}

export function createPinkNoiseBuffer(audioCtx: BaseAudioContext, seconds = 3.0): AudioBuffer {
	const length = Math.max(1, Math.floor(audioCtx.sampleRate * seconds));
	const buffer = audioCtx.createBuffer(1, length, audioCtx.sampleRate);
	const data = buffer.getChannelData(0);
	let b0 = 0;
	let b1 = 0;
	let b2 = 0;
	let b3 = 0;
	let b4 = 0;
	let b5 = 0;
	let b6 = 0;
	let peak = 0;
	for (let i = 0; i < length; i++) {
		const w = Math.random() * 2 - 1;
		b0 = 0.99886 * b0 + w * 0.0555179;
		b1 = 0.99332 * b1 + w * 0.0750759;
		b2 = 0.969 * b2 + w * 0.153852;
		b3 = 0.8665 * b3 + w * 0.3104856;
		b4 = 0.55 * b4 + w * 0.5329522;
		b5 = -0.7616 * b5 - w * 0.016898;
		const sample = b0 + b1 + b2 + b3 + b4 + b5 + b6 + w * 0.5362;
		b6 = w * 0.115926;
		data[i] = sample;
		const a = Math.abs(sample);
		if (a > peak) peak = a;
	}
	if (peak > 0) {
		const inv = 0.9 / peak;
		for (let i = 0; i < length; i++) data[i] *= inv;
	}
	return buffer;
}

export function createBrownNoiseBuffer(audioCtx: BaseAudioContext, seconds = 3.0): AudioBuffer {
	const length = Math.max(1, Math.floor(audioCtx.sampleRate * seconds));
	const buffer = audioCtx.createBuffer(1, length, audioCtx.sampleRate);
	const data = buffer.getChannelData(0);
	let y = 0;
	let peak = 0;
	for (let i = 0; i < length; i++) {
		y = 0.994 * y + (Math.random() * 2 - 1) * 0.04;
		data[i] = y;
		const a = Math.abs(y);
		if (a > peak) peak = a;
	}
	if (peak > 0) {
		const inv = 0.9 / peak;
		for (let i = 0; i < length; i++) data[i] *= inv;
	}
	return buffer;
}

export function createHammerNoiseBuffer(audioCtx: BaseAudioContext): AudioBuffer {
	const length = Math.floor(audioCtx.sampleRate * 0.08);
	const buffer = audioCtx.createBuffer(1, length, audioCtx.sampleRate);
	const data = buffer.getChannelData(0);
	let b0 = 0;
	let b1 = 0;
	let b2 = 0;
	for (let i = 0; i < length; i++) {
		const w = Math.random() * 2 - 1;
		b0 = 0.997 * b0 + w * 0.029;
		b1 = 0.985 * b1 + w * 0.032;
		b2 = 0.95 * b2 + w * 0.048;
		data[i] = (b0 + b1 + b2 + w * 0.08) * 1.8;
	}
	return buffer;
}

/**
 * Plays a warm organic wooden/felt marimba-bell tone harmonized to F Major / Lydian.
 * Zero harsh harmonics, smooth non-clicking attack, gentle micro-randomization, automatic node disconnect.
 */
export function playHarmonicTone(
	ctx: BaseAudioContext,
	dryTo: AudioNode,
	wetTo: AudioNode | null,
	opts: {
		at: number;
		midi: number;
		gain: number;
		dur?: number;
		attack?: number;
		warmth?: number;
		wetSend?: number;
		pan?: number;
		rand?: () => number;
	},
): void {
	const r = opts.rand ?? Math.random;
	const now = Math.max(ctx.currentTime, opts.at);
	const dur = opts.dur ?? 0.55;
	const attack = Math.max(0.004, opts.attack ?? 0.008);
	const warmth = opts.warmth ?? 0.72;
	const freq = midiToFreq(opts.midi) * (1 + (r() - 0.5) * 0.006); // subtle ±0.3% organic pitch breath
	const gainVal = opts.gain * (0.94 + r() * 0.12);

	const out = ctx.createGain();
	out.gain.setValueAtTime(0.0001, now);
	out.gain.linearRampToValueAtTime(gainVal, now + attack);
	out.gain.exponentialRampToValueAtTime(Math.max(0.0001, gainVal * 0.22), now + attack + dur * 0.32);
	out.gain.exponentialRampToValueAtTime(0.0001, now + dur);

	const lp = ctx.createBiquadFilter();
	lp.type = 'lowpass';
	lp.Q.value = 0.55;
	const peakCut = Math.min(3400, Math.max(520, freq * (2.6 - warmth * 1.1) + 450));
	lp.frequency.setValueAtTime(peakCut, now);
	lp.frequency.exponentialRampToValueAtTime(Math.max(320, peakCut * 0.45), now + Math.min(dur * 0.7, 0.9));

	// Fundamental triangle + gentle octave/fifth wood overtone (felt-damped)
	const osc1 = ctx.createOscillator();
	osc1.type = 'triangle';
	osc1.frequency.setValueAtTime(freq, now);
	const g1 = ctx.createGain();
	g1.gain.value = 0.72;

	const osc2 = ctx.createOscillator();
	osc2.type = 'sine';
	osc2.frequency.setValueAtTime(freq * 2.001, now);
	const g2 = ctx.createGain();
	g2.gain.setValueAtTime(0.2 * (1 - warmth * 0.45), now);
	g2.gain.exponentialRampToValueAtTime(0.0001, now + Math.max(0.08, dur * 0.42));

	osc1.connect(g1).connect(lp);
	osc2.connect(g2).connect(lp);

	const panner = typeof ctx.createStereoPanner === 'function' ? ctx.createStereoPanner() : null;
	if (panner) {
		panner.pan.value = Math.max(-0.5, Math.min(0.5, opts.pan ?? (r() - 0.5) * 0.18));
		lp.connect(out).connect(panner);
		panner.connect(dryTo);
	} else {
		lp.connect(out).connect(dryTo);
	}

	let wetGain: GainNode | null = null;
	if (wetTo && (opts.wetSend ?? 0.35) > 0.001) {
		wetGain = ctx.createGain();
		wetGain.gain.value = opts.wetSend ?? 0.35;
		(panner ?? out).connect(wetGain).connect(wetTo);
	}

	osc1.start(now);
	osc2.start(now);
	osc1.stop(now + dur + 0.04);
	osc2.stop(now + Math.max(0.12, dur * 0.46));
	osc1.addEventListener(
		'ended',
		() => {
			out.disconnect();
			lp.disconnect();
			panner?.disconnect();
			wetGain?.disconnect();
		},
		{ once: true },
	);
}

const SHARED_AUDIO_WORLD_KEY = Symbol.for('blaze.sharedAudioWorld');

type GlobalWithAudioWorld = typeof globalThis & {
	[SHARED_AUDIO_WORLD_KEY]?: SharedAudioWorld;
};

export function getSharedAudioWorld(): SharedAudioWorld {
	const g = globalThis as GlobalWithAudioWorld;
	if (g[SHARED_AUDIO_WORLD_KEY]) return g[SHARED_AUDIO_WORLD_KEY];

	let ctx: AudioContext | null = null;
	let graph: SharedAudioGraph | null = null;
	let primed = false;
	let pianoPlaying = false;
	const listeners = new Set<(state: AudioContextState) => void>();
	const pianoListeners = new Set<(playing: boolean) => void>();

	const ensureContext = (): AudioContext | null => {
		if (ctx && ctx.state !== 'closed') return ctx;
		const Ctor = getAudioContextCtor();
		if (!Ctor) return null;
		try {
			ctx = new Ctor({ latencyHint: 'interactive' });
		} catch {
			try {
				ctx = new Ctor();
			} catch {
				return null;
			}
		}
		ctx.addEventListener('statechange', () => {
			if (!ctx) return;
			const st = ctx.state;
			for (const fn of listeners) fn(st);
		});
		return ctx;
	};

	const prime = (): AudioContext | null => {
		const audioCtx = ensureContext();
		if (!audioCtx) return null;
		if (!primed) {
			primed = true;
			try {
				const buf = audioCtx.createBuffer(1, 1, 22050);
				const src = audioCtx.createBufferSource();
				src.buffer = buf;
				src.connect(audioCtx.destination);
				src.start(0);
			} catch {
				// Ignore if AudioContext rejects silent pulse before resume.
			}
		}
		if (audioCtx.state === 'suspended') void audioCtx.resume().catch(() => {});
		return audioCtx;
	};

	const ensureGraph = (): SharedAudioGraph | null => {
		const audioCtx = ensureContext();
		if (!audioCtx) return null;
		if (graph && graph.ctx === audioCtx) return graph;

		const dryBus = audioCtx.createGain();
		const wetSend = audioCtx.createGain();
		const wetReturn = audioCtx.createGain();
		wetReturn.gain.value = 0.92;

		// Warm tape saturation + gentle master limiter shared across piano & hero game SFX
		const shaper = audioCtx.createWaveShaper();
		shaper.curve = createSoftClipCurve(1.45);
		shaper.oversample = '2x';

		const comp = audioCtx.createDynamicsCompressor();
		comp.threshold.value = -14;
		comp.knee.value = 18;
		comp.ratio.value = 2.5;
		comp.attack.value = 0.015;
		comp.release.value = 0.28;

		// Dark wooden 5.2 s hall reverb with subtle wow/flutter tape drift
		const hallIR = createDarkHallIR(audioCtx, 5.2);
		const convolver = audioCtx.createConvolver();
		convolver.buffer = hallIR;

		const wetHP = audioCtx.createBiquadFilter();
		wetHP.type = 'highpass';
		wetHP.frequency.value = 170;

		const wetLP = audioCtx.createBiquadFilter();
		wetLP.type = 'lowpass';
		wetLP.frequency.value = 2600;

		const wowDelay = audioCtx.createDelay(0.05);
		wowDelay.delayTime.value = 0.012;
		const wowLfo = audioCtx.createOscillator();
		const wowDepth = audioCtx.createGain();
		wowLfo.type = 'sine';
		wowLfo.frequency.value = 0.31;
		wowDepth.gain.value = 0.00055;
		wowLfo.connect(wowDepth);
		wowDepth.connect(wowDelay.delayTime);
		wowLfo.start();

		wetSend.connect(convolver);
		convolver.connect(wetHP);
		wetHP.connect(wetLP);
		wetLP.connect(wowDelay);
		wowDelay.connect(wetReturn);

		dryBus.connect(shaper);
		wetReturn.connect(shaper);
		shaper.connect(comp);
		comp.connect(audioCtx.destination);

		const hammerNoise = createHammerNoiseBuffer(audioCtx);
		const pinkNoise = createPinkNoiseBuffer(audioCtx, 3.0);
		const brownNoise = createBrownNoiseBuffer(audioCtx, 3.0);

		graph = { ctx: audioCtx, dryBus, wetSend, hammerNoise, pinkNoise, brownNoise, hallIR };
		return graph;
	};

	const world: SharedAudioWorld = {
		get ctx() {
			return ctx;
		},
		get pianoPlaying() {
			return pianoPlaying;
		},
		ensureContext,
		prime,
		ensureGraph,
		onStateChange(fn) {
			listeners.add(fn);
			return () => listeners.delete(fn);
		},
		setPianoPlaying(playing: boolean) {
			if (pianoPlaying === playing) return;
			pianoPlaying = playing;
			for (const fn of pianoListeners) fn(playing);
		},
		onPianoChange(fn) {
			pianoListeners.add(fn);
			return () => pianoListeners.delete(fn);
		},
	};
	g[SHARED_AUDIO_WORLD_KEY] = world;
	return world;
}

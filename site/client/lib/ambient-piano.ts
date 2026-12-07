/**
 * Ambient felt-piano engine ("Morning Mist", inspired by C418's "Key") for https://ix.dev/blaze/.
 *
 * Plugs directly into the site's unified acoustic world (`audio-world.ts`): shares the single AudioContext,
 * dark 5.2-second wooden hall convolution reverb with tape wow/flutter, warm tape soft-clipper, and gentle
 * limiter with the hero scene's sound effects so music and world audio inhabit one calm physical space.
 *
 * Playback lifecycle:
 * - Zero AudioContext or reverb-buffer work at page load (protects opening-scene startup budgets).
 * - Does NOT auto-start on a fixed page-load timer by default (`autoStart: false`). On `/`, `home.ts` calls
 *   `trigger()` once after 10 continuous seconds of active rainfall during the hero's first rain/storm.
 * - Opens with a gentle ~8-second Minecraft-like sunrise bloom (`0.0001 -> 0.07` over 3.2 s, then smooth
 *   exponential approach to `MASTER_LEVEL = 0.50`).
 * - Plays **2 passes** of the 6 phrases (~1.5 min total, keeping the delicate octave shimmer on pass 2 and ending
 *   on `lingering note`'s lone echoing `C5`), then gently fades pad & master gain to silence and settles into `'idle'`.
 * - If autoplay is blocked (`ctx.state === 'suspended'`), arms a one-shot gesture listener so playback fades in on
 *   the visitor's first interaction.
 * - Clicking a toggle button anytime starts/replays immediately when idle/muted, or mutes when playing and persists
 *   the opt-out in `localStorage` (`bz.piano.mute`).
 * - Pauses scheduling and fades quietly when the tab is hidden (`document.hidden`) or while the Film plays,
 *   resuming cleanly on return if the piece had not yet finished.
 */

import { type SharedAudioGraph, getSharedAudioWorld, midiToFreq } from './audio-world';

type NoteEvent = { t: number; midi: number; vel: number; dur: number };
type Phrase = { name: string; chord: string; pad: [number, number]; events: NoteEvent[]; length: number };

export type PianoState = 'idle' | 'playing' | 'muted';

export type AmbientPiano = {
	readonly state: PianoState;
	/** Toggles playback (starts/replays immediately if idle/muted, mutes if playing). */
	toggle(): void;
	/** One-shot cue (e.g. hero's first storm): fades the piece in once unless muted, already playing, or already triggered. */
	trigger(): void;
	/** Temporarily pauses playback while another media experience (e.g. the film) is active. */
	setExternalPause(paused: boolean): void;
	/** Cleans up timers and listeners (keeps the shared AudioContext alive for any other audio). */
	destroy(): void;
};

export type MountOptions = {
	buttons: HTMLButtonElement[];
	/** When true, arms a delayed auto-start after `delayMs`. Defaults to `false` (click-to-play or explicit `trigger()`). */
	autoStart?: boolean;
	delayMs?: number;
	onState?: (state: PianoState, info: { awaitingGesture: boolean; pastDelay: boolean }) => void;
};

const STORAGE_KEY = 'bz.piano.mute';
const DEFAULT_DELAY_MS = 10_000;
/** Gentle background reading level clearly audible alongside rain & campfire ambience without overpowering them. */
const MASTER_LEVEL = 0.5;
/** One-shot song arc: play 2 passes of the 6 phrases (~1.5 min), then fade cleanly to silence. */
const TOTAL_PASSES = 2;
/** Lush hall distance and warm wool-felt damping (matching Nuance's sweet spot). */
const DISTANCE = 0.74;
const FELT = 0.7;

const PHRASES: readonly Phrase[] = [
	{
		name: 'first light',
		chord: 'Fmaj9',
		pad: [53, 60], // F3, C4
		events: [
			{ t: 0.0, midi: 41, vel: 0.34, dur: 5.8 }, // F2
			{ t: 0.55, midi: 57, vel: 0.28, dur: 4.8 }, // A3
			{ t: 1.45, midi: 64, vel: 0.33, dur: 5.2 }, // E4
			{ t: 3.1, midi: 67, vel: 0.3, dur: 5.0 }, // G4
			{ t: 4.85, midi: 60, vel: 0.25, dur: 4.5 }, // C4
		],
		length: 7.4,
	},
	{
		name: 'empty hall',
		chord: 'Dm9',
		pad: [50, 57], // D3, A3
		events: [
			{ t: 0.0, midi: 38, vel: 0.33, dur: 6.0 }, // D2
			{ t: 0.7, midi: 53, vel: 0.26, dur: 4.8 }, // F3
			{ t: 1.55, midi: 64, vel: 0.31, dur: 5.2 }, // E4
			{ t: 2.85, midi: 69, vel: 0.29, dur: 5.4 }, // A4
			{ t: 4.6, midi: 65, vel: 0.24, dur: 4.6 }, // F4
		],
		length: 7.6,
	},
	{
		name: 'fog over grass',
		chord: 'Bbmaj7',
		pad: [46, 53], // Bb2, F3
		events: [
			{ t: 0.0, midi: 46, vel: 0.31, dur: 5.8 }, // Bb2
			{ t: 0.65, midi: 58, vel: 0.24, dur: 4.6 }, // Bb3
			{ t: 1.35, midi: 62, vel: 0.3, dur: 5.0 }, // D4
			{ t: 2.95, midi: 69, vel: 0.32, dur: 5.6 }, // A4
			{ t: 4.45, midi: 67, vel: 0.26, dur: 4.8 }, // G4
			{ t: 5.8, midi: 65, vel: 0.22, dur: 4.6 }, // F4
		],
		length: 8.2,
	},
	{
		name: 'warm air',
		chord: 'C6/9',
		pad: [48, 55], // C3, G3
		events: [
			{ t: 0.0, midi: 48, vel: 0.32, dur: 5.6 }, // C3
			{ t: 0.8, midi: 55, vel: 0.25, dur: 4.5 }, // G3
			{ t: 1.75, midi: 62, vel: 0.3, dur: 5.2 }, // D4
			{ t: 3.3, midi: 64, vel: 0.29, dur: 5.2 }, // E4
			{ t: 5.1, midi: 69, vel: 0.23, dur: 4.9 }, // A4
		],
		length: 7.8,
	},
	{
		name: 'distant memory',
		chord: 'Am7',
		pad: [45, 52], // A2, E3
		events: [
			{ t: 0.0, midi: 45, vel: 0.31, dur: 5.8 }, // A2
			{ t: 0.6, midi: 55, vel: 0.24, dur: 4.8 }, // G3
			{ t: 1.5, midi: 60, vel: 0.29, dur: 5.0 }, // C4
			{ t: 3.0, midi: 64, vel: 0.3, dur: 5.2 }, // E4
			{ t: 4.7, midi: 67, vel: 0.24, dur: 5.0 }, // G4
		],
		length: 7.4,
	},
	{
		name: 'lingering note',
		chord: 'Fmaj7',
		pad: [53, 60], // F3, C4
		events: [
			{ t: 0.0, midi: 41, vel: 0.3, dur: 6.8 }, // F2
			{ t: 0.9, midi: 57, vel: 0.24, dur: 5.6 }, // A3
			{ t: 2.1, midi: 60, vel: 0.26, dur: 5.8 }, // C4
			{ t: 4.3, midi: 72, vel: 0.27, dur: 7.5 }, // Lone high echoing C5
		],
		length: 9.2,
	},
];

/** Captured at module load so the delayed start tracks real page-load elapsed time. */
const pageStart = typeof performance !== 'undefined' ? performance.now() : Date.now();

function readMuted(): boolean {
	try {
		return localStorage.getItem(STORAGE_KEY) === '1';
	} catch {
		return false;
	}
}

function writeMuted(muted: boolean): void {
	try {
		if (muted) localStorage.setItem(STORAGE_KEY, '1');
		else localStorage.removeItem(STORAGE_KEY);
	} catch {
		// Private browsing or disabled storage: preference lasts for this page only.
	}
}

type PianoBus = {
	shared: SharedAudioGraph;
	pianoMaster: GainNode;
	pianoDry: GainNode;
	pianoWet: GainNode;
	padVoices: [OscillatorNode, OscillatorNode];
	padLfo: OscillatorNode;
	padGain: GainNode;
};

/**
 * Mounts the ambient felt-piano controller onto one or more toggle buttons on the page.
 * Safe to call once per document; does zero audio allocation until gesture or the 10-second start.
 */
export function mountAmbientPiano(opts: MountOptions): AmbientPiano {
	const world = getSharedAudioWorld();
	const buttons = opts.buttons;
	const delayMs = opts.delayMs ?? DEFAULT_DELAY_MS;

	let bus: PianoBus | null = null;
	let userMuted = readMuted();
	let isPlaying = false;
	let pastDelay = false;
	let awaitingGesture = false;
	let pausedByHidden = false;
	let pausedByExternal = false;
	let externalPause = false;
	let autoTriggered = false;
	let songFinished = false;
	let destroyed = false;
	let phraseIdx = 0;
	let passCount = 0;
	let scheduledTimers: ReturnType<typeof setTimeout>[] = [];
	let startTimer: ReturnType<typeof setTimeout> | undefined;
	let earlyListenersArmed = false;
	let fallbackListenersArmed = false;

	const currentState = (): PianoState => (isPlaying ? 'playing' : userMuted ? 'muted' : 'idle');

	const syncUI = () => {
		const st = currentState();
		const pressed = st === 'playing' ? 'true' : 'false';
		for (const b of buttons) {
			b.setAttribute('aria-pressed', pressed);
			b.dataset.pianoState = st;
		}
		world.setPianoPlaying(st === 'playing');
		opts.onState?.(st, { awaitingGesture, pastDelay });
	};

	const clearSchedule = () => {
		for (const id of scheduledTimers) clearTimeout(id);
		scheduledTimers = [];
	};

	const unsubState = world.onStateChange((state) => {
		if (destroyed) return;
		if (state === 'running' && awaitingGesture && !userMuted && !externalPause && !document.hidden) {
			awaitingGesture = false;
			disarmFallbackListeners();
			beginPlaying();
		}
	});

	const ensurePianoBus = (): PianoBus | null => {
		const shared = world.ensureGraph();
		if (!shared) return null;
		if (bus && bus.shared === shared) return bus;
		const audioCtx = shared.ctx;

		// Independent piano dry/wet mix routed through pianoMaster into the shared tape + hall chain
		const pianoMaster = audioCtx.createGain();
		pianoMaster.gain.value = 0.0001;

		const pianoDry = audioCtx.createGain();
		pianoDry.gain.value = 0.88 - DISTANCE * 0.48;

		const pianoWet = audioCtx.createGain();
		pianoWet.gain.value = 0.18 + DISTANCE * 0.92;

		pianoDry.connect(pianoMaster);
		pianoMaster.connect(shared.dryBus);

		// Wet send scaled by pianoMaster's level through a mirrored wet master gain
		// so muting/fading pianoMaster cleanly fades BOTH dry and wet sends without affecting hero SFX.
		const pianoWetMaster = audioCtx.createGain();
		pianoWetMaster.gain.value = 1;
		pianoWet.connect(pianoWetMaster);
		pianoWetMaster.connect(shared.wetSend);

		// Subtle Absynth-like background air/pad drone tucked far back in the shared hall
		const padGain = audioCtx.createGain();
		padGain.gain.value = 0.0001;
		const padFilter = audioCtx.createBiquadFilter();
		padFilter.type = 'lowpass';
		padFilter.frequency.value = 420;
		padFilter.Q.value = 0.6;

		const padLfo = audioCtx.createOscillator();
		const padLfoGain = audioCtx.createGain();
		padLfo.frequency.value = 0.09;
		padLfoGain.gain.value = 130;
		padLfo.connect(padLfoGain);
		padLfoGain.connect(padFilter.frequency);
		padLfo.start();

		const makePadOsc = (midi: number, idx: number): OscillatorNode => {
			const osc = audioCtx.createOscillator();
			osc.type = idx === 0 ? 'triangle' : 'sine';
			osc.frequency.value = midiToFreq(midi);
			osc.detune.value = idx === 0 ? -4 : 4;
			const gNode = audioCtx.createGain();
			gNode.gain.value = idx === 0 ? 0.45 : 0.35;
			osc.connect(gNode);
			gNode.connect(padFilter);
			osc.start();
			return osc;
		};
		const padVoices: [OscillatorNode, OscillatorNode] = [makePadOsc(53, 0), makePadOsc(60, 1)];

		padFilter.connect(padGain);
		padGain.connect(pianoWet);

		// Route pianoDry and pianoWet BOTH downstream of pianoMaster:
		// Rewire cleanly: voice -> pianoMaster -> { pianoDry -> shared.dryBus, pianoWet -> shared.wetSend }
		pianoDry.disconnect();
		pianoMaster.disconnect();
		pianoWet.disconnect();
		pianoWetMaster.disconnect();

		pianoMaster.connect(pianoDry);
		pianoDry.connect(shared.dryBus);
		pianoMaster.connect(pianoWet);
		pianoWet.connect(shared.wetSend);

		// Pad feeds pianoWet directly via pianoMaster so fading pianoMaster fades pad too, while staying wet-only
		padGain.disconnect();
		const padWetTrim = audioCtx.createGain();
		padWetTrim.gain.value = 1;
		padGain.connect(padWetTrim);
		padWetTrim.connect(pianoWet);

		bus = { shared, pianoMaster, pianoDry, pianoWet, padVoices, padLfo, padGain };
		return bus;
	};

	const setPadNotes = (midis: readonly [number, number] | null, active: boolean, fadeTau?: number) => {
		if (!bus) return;
		const now = bus.shared.ctx.currentTime;
		if (midis) {
			bus.padVoices[0].frequency.setTargetAtTime(midiToFreq(midis[0]), now, 1.4);
			bus.padVoices[1].frequency.setTargetAtTime(midiToFreq(midis[1]), now, 1.4);
		}
		const target = active ? 0.042 * (0.55 + DISTANCE * 0.65) * MASTER_LEVEL : 0.0001;
		bus.padGain.gain.setTargetAtTime(target, now, fadeTau ?? (active ? 2.4 : 0.6));
	};

	const playFeltPiano = (midi: number, velocity = 0.35, duration = 5.0) => {
		if (!bus) return;
		const audioCtx = bus.shared.ctx;
		if (audioCtx.state !== 'running') return;
		const now = audioCtx.currentTime + 0.005;
		const freq = midiToFreq(midi);
		const vel = Math.max(0.08, Math.min(0.95, velocity));

		const voiceGain = audioCtx.createGain();
		const panner = typeof audioCtx.createStereoPanner === 'function' ? audioCtx.createStereoPanner() : null;
		const panVal = Math.max(-0.32, Math.min(0.32, ((midi - 60) / 36) * 0.28));

		const filter = audioCtx.createBiquadFilter();
		filter.type = 'lowpass';
		filter.Q.value = 0.55;
		const baseCutoff = (1 - FELT * 0.68) * (900 + vel * 2100) + freq * 1.15;
		const peakCutoff = Math.min(6500, Math.max(360, baseCutoff));
		const tailCutoff = Math.min(peakCutoff * 0.8, Math.max(260, 340 + (1 - FELT) * 420));
		filter.frequency.setValueAtTime(peakCutoff, now);
		filter.frequency.exponentialRampToValueAtTime(tailCutoff, now + Math.min(2.2, duration * 0.5));

		const bodyEQ = audioCtx.createBiquadFilter();
		bodyEQ.type = 'peaking';
		bodyEQ.frequency.value = 260;
		bodyEQ.Q.value = 0.9;
		bodyEQ.gain.value = 2.2 + FELT * 1.5;

		const attack = 0.008 + FELT * 0.016;
		const registerScale = Math.max(0.65, Math.min(1.45, 1.32 - (midi - 40) * 0.014));
		const totalDur = duration * registerScale;

		voiceGain.gain.setValueAtTime(0.0001, now);
		voiceGain.gain.linearRampToValueAtTime(vel * 0.42, now + attack);
		voiceGain.gain.exponentialRampToValueAtTime(vel * 0.14, now + attack + totalDur * 0.28);
		voiceGain.gain.exponentialRampToValueAtTime(0.0001, now + totalDur);

		const partials: readonly { ratio: number; detune: number; type: OscillatorType; gain: number; decayMul: number }[] = [
			{ ratio: 1.0, detune: -0.7, type: 'triangle', gain: 0.62, decayMul: 1.0 },
			{ ratio: 1.0, detune: 0.8, type: 'sine', gain: 0.52, decayMul: 0.96 },
			{ ratio: 2.0007, detune: 0.0, type: 'sine', gain: 0.24 * (1 - FELT * 0.35), decayMul: 0.68 },
			{ ratio: 3.0022, detune: 0.0, type: 'sine', gain: 0.095 * (1 - FELT * 0.55) * (0.5 + vel), decayMul: 0.44 },
			{ ratio: 4.0055, detune: 0.0, type: 'sine', gain: 0.038 * (1 - FELT * 0.72) * vel, decayMul: 0.28 },
		];

		let longestOsc: OscillatorNode | null = null;
		let longestDur = 0;

		for (const p of partials) {
			if (p.gain < 0.004) continue;
			const osc = audioCtx.createOscillator();
			const pGain = audioCtx.createGain();
			osc.type = p.type;
			osc.frequency.setValueAtTime(freq * p.ratio, now);
			osc.detune.setValueAtTime(p.detune + (Math.random() - 0.5) * 1.2, now);

			const pDur = Math.max(0.35, totalDur * p.decayMul);
			pGain.gain.setValueAtTime(p.gain, now);
			pGain.gain.exponentialRampToValueAtTime(0.0001, now + pDur);

			osc.connect(pGain);
			pGain.connect(filter);
			osc.start(now);
			osc.stop(now + pDur + 0.05);
			if (pDur > longestDur) {
				longestDur = pDur;
				longestOsc = osc;
			}
		}

		// Soft felt hammer thump (muffled wool contact on string)
		const thump = audioCtx.createBufferSource();
		thump.buffer = bus.shared.hammerNoise;
		const thumpFilter = audioCtx.createBiquadFilter();
		thumpFilter.type = 'bandpass';
		thumpFilter.frequency.value = Math.min(1100, 220 + freq * 0.55);
		thumpFilter.Q.value = 1.1;

		const thumpGain = audioCtx.createGain();
		const thumpAmt = vel * (0.045 + FELT * 0.05);
		thumpGain.gain.setValueAtTime(0.0001, now);
		thumpGain.gain.linearRampToValueAtTime(thumpAmt, now + 0.004);
		thumpGain.gain.exponentialRampToValueAtTime(0.0001, now + 0.036);

		thump.connect(thumpFilter);
		thumpFilter.connect(thumpGain);
		thumpGain.connect(bodyEQ);
		thump.start(now);
		thump.stop(now + 0.05);

		filter.connect(bodyEQ);
		bodyEQ.connect(voiceGain);

		if (panner) {
			panner.pan.value = panVal;
			voiceGain.connect(panner);
			panner.connect(bus.pianoMaster);
		} else {
			voiceGain.connect(bus.pianoMaster);
		}

		if (longestOsc) {
			longestOsc.addEventListener(
				'ended',
				() => {
					voiceGain.disconnect();
					panner?.disconnect();
					bodyEQ.disconnect();
					filter.disconnect();
				},
				{ once: true },
			);
		}
	};

	const schedulePhrase = () => {
		if (!isPlaying || destroyed) return;
		const phrase = PHRASES[phraseIdx % PHRASES.length]!;
		setPadNotes(phrase.pad, true);

		phrase.events.forEach((ev, idx) => {
			const rubato = (Math.random() - 0.5) * 0.14;
			const delay = Math.max(0, (ev.t + rubato) * 1000);
			const id = setTimeout(() => {
				if (!isPlaying || destroyed) return;
				let noteMidi = ev.midi;
				if (passCount > 0 && idx >= 2 && ev.midi <= 67 && Math.random() < 0.22) {
					noteMidi += 12;
				}
				const velJitter = ev.vel * (0.9 + Math.random() * 0.2);
				playFeltPiano(noteMidi, velJitter, ev.dur);
			}, delay);
			scheduledTimers.push(id);
		});

		// One-shot song arc: play TOTAL_PASSES (2) passes of the 6 phrases, then let the final echoing C5
		// bloom and fade pad + master gain gently to silence, settling cleanly back into `'idle'`.
		const isFinalPhrase = phraseIdx === PHRASES.length - 1 && passCount >= TOTAL_PASSES - 1;
		const nextDelayMs = (phrase.length + (Math.random() - 0.4) * 0.6) * 1000;
		const nextId = setTimeout(() => {
			if (!isPlaying || destroyed) return;
			if (isFinalPhrase) {
				if (bus) {
					const now = bus.shared.ctx.currentTime;
					bus.pianoMaster.gain.cancelScheduledValues(now);
					bus.pianoMaster.gain.setTargetAtTime(0.0001, now, 2.0);
					setPadNotes(null, false, 2.0);
				}
				const settleId = setTimeout(() => {
					if (!isPlaying || destroyed) return;
					clearSchedule();
					isPlaying = false;
					songFinished = true;
					phraseIdx = 0;
					passCount = 0;
					syncUI();
				}, 5_500);
				scheduledTimers.push(settleId);
				return;
			}
			phraseIdx = (phraseIdx + 1) % PHRASES.length;
			if (phraseIdx === 0) passCount += 1;
			schedulePhrase();
		}, nextDelayMs);
		scheduledTimers.push(nextId);
	};

	const beginPlaying = (sunriseBloom = true) => {
		if (destroyed || isPlaying || userMuted || externalPause || document.hidden) return;
		const b = ensurePianoBus();
		if (!b) return;
		isPlaying = true;
		songFinished = false;
		pausedByHidden = false;
		pausedByExternal = false;
		awaitingGesture = false;
		disarmEarlyListeners();
		disarmFallbackListeners();
		const now = b.shared.ctx.currentTime;
		b.pianoMaster.gain.cancelScheduledValues(now);
		if (sunriseBloom) {
			// Slow ~8-second Minecraft-like sunrise bloom from silence to MASTER_LEVEL (0.50).
			b.pianoMaster.gain.setValueAtTime(0.0001, now);
			b.pianoMaster.gain.linearRampToValueAtTime(0.07, now + 3.2);
			b.pianoMaster.gain.setTargetAtTime(MASTER_LEVEL, now + 3.2, 2.6);
		} else {
			b.pianoMaster.gain.setTargetAtTime(MASTER_LEVEL, now, 1.2);
		}
		syncUI();
		schedulePhrase();
	};

	const pauseQuietly = (fadeTau = 0.28) => {
		clearSchedule();
		isPlaying = false;
		if (bus) {
			const now = bus.shared.ctx.currentTime;
			bus.pianoMaster.gain.cancelScheduledValues(now);
			bus.pianoMaster.gain.setTargetAtTime(0.0001, now, fadeTau);
			setPadNotes(null, false);
		}
		syncUI();
	};

	const isToggleEvent = (e: Event): boolean =>
		e.target instanceof Node && buttons.some((b) => b.contains(e.target as Node));

	const onEarlyGesture = (e: Event) => {
		if (destroyed || userMuted || isPlaying || isToggleEvent(e)) return;
		disarmEarlyListeners();
		world.prime();
	};

	const armEarlyListeners = () => {
		if (earlyListenersArmed) return;
		earlyListenersArmed = true;
		document.addEventListener('pointerdown', onEarlyGesture, { capture: true, passive: true });
		document.addEventListener('keydown', onEarlyGesture, { capture: true, passive: true });
		document.addEventListener('touchstart', onEarlyGesture, { capture: true, passive: true });
	};

	const disarmEarlyListeners = () => {
		if (!earlyListenersArmed) return;
		earlyListenersArmed = false;
		document.removeEventListener('pointerdown', onEarlyGesture, { capture: true });
		document.removeEventListener('keydown', onEarlyGesture, { capture: true });
		document.removeEventListener('touchstart', onEarlyGesture, { capture: true });
	};

	const onFallbackGesture = (e: Event) => {
		if (destroyed || userMuted || externalPause || document.hidden || isToggleEvent(e)) return;
		disarmFallbackListeners();
		awaitingGesture = false;
		const audioCtx = world.prime();
		if (!audioCtx) return;
		if (audioCtx.state === 'suspended') {
			void audioCtx
				.resume()
				.then(() => {
					if (!destroyed && !userMuted && !externalPause && !document.hidden && audioCtx.state === 'running') {
						beginPlaying();
					}
				})
				.catch(() => {});
		}
		if (audioCtx.state === 'running') beginPlaying();
	};

	const armFallbackListeners = () => {
		if (fallbackListenersArmed) return;
		fallbackListenersArmed = true;
		document.addEventListener('pointerdown', onFallbackGesture, { capture: true, passive: true });
		document.addEventListener('keydown', onFallbackGesture, { capture: true, passive: true });
		document.addEventListener('touchstart', onFallbackGesture, { capture: true, passive: true });
	};

	const disarmFallbackListeners = () => {
		if (!fallbackListenersArmed) return;
		fallbackListenersArmed = false;
		document.removeEventListener('pointerdown', onFallbackGesture, { capture: true });
		document.removeEventListener('keydown', onFallbackGesture, { capture: true });
		document.removeEventListener('touchstart', onFallbackGesture, { capture: true });
	};

	const tryAutoStart = () => {
		pastDelay = true;
		if (destroyed || userMuted || externalPause || document.hidden || isPlaying || songFinished) {
			syncUI();
			return;
		}
		const audioCtx = world.ensureContext();
		if (!audioCtx) {
			syncUI();
			return;
		}
		if (audioCtx.state === 'running') {
			beginPlaying(true);
			return;
		}
		// Browser may allow autoplay after resume() or stay suspended until a gesture.
		// Never await resume() blindly (Chrome leaves the promise pending when blocked).
		awaitingGesture = true;
		disarmEarlyListeners();
		armFallbackListeners();
		syncUI();
		void audioCtx
			.resume()
			.then(() => {
				if (!destroyed && !userMuted && !externalPause && !document.hidden && !isPlaying && !songFinished && audioCtx.state === 'running') {
					beginPlaying(true);
				}
			})
			.catch(() => {});
	};

	const trigger = () => {
		if (destroyed || autoTriggered || userMuted || isPlaying || songFinished) return;
		autoTriggered = true;
		phraseIdx = 0;
		passCount = 0;
		if (externalPause) {
			pausedByExternal = true;
			return;
		}
		if (document.hidden) {
			pausedByHidden = true;
			return;
		}
		tryAutoStart();
	};

	const toggle = () => {
		if (destroyed) return;
		clearTimeout(startTimer);
		startTimer = undefined;
		if (isPlaying) {
			userMuted = true;
			awaitingGesture = false;
			pausedByHidden = false;
			pausedByExternal = false;
			writeMuted(true);
			disarmEarlyListeners();
			disarmFallbackListeners();
			pauseQuietly(0.22);
			return;
		}
		userMuted = false;
		pastDelay = true;
		songFinished = false;
		phraseIdx = 0;
		passCount = 0;
		awaitingGesture = false;
		writeMuted(false);
		disarmEarlyListeners();
		disarmFallbackListeners();
		const audioCtx = world.prime();
		if (!audioCtx) return;
		if (audioCtx.state === 'suspended') {
			void audioCtx
				.resume()
				.then(() => {
					if (!destroyed && !userMuted && !externalPause && !document.hidden && !isPlaying && audioCtx.state === 'running') {
						beginPlaying(true);
					}
				})
				.catch(() => {});
		}
		if (audioCtx.state === 'running') {
			beginPlaying(true);
		} else {
			awaitingGesture = true;
			syncUI();
		}
	};

	const onButtonClick = (e: MouseEvent) => {
		e.stopPropagation();
		toggle();
	};

	for (const b of buttons) b.addEventListener('click', onButtonClick);

	const onVisibility = () => {
		if (destroyed) return;
		if (document.hidden) {
			if (isPlaying) {
				pausedByHidden = true;
				pauseQuietly(0.25);
			}
			return;
		}
		if (userMuted || externalPause || songFinished) return;
		if (pausedByHidden) {
			pausedByHidden = false;
			if (world.ctx?.state === 'running') beginPlaying(false);
			else tryAutoStart();
		}
	};
	document.addEventListener('visibilitychange', onVisibility);

	const setExternalPause = (paused: boolean) => {
		if (destroyed || externalPause === paused) return;
		externalPause = paused;
		if (paused) {
			if (isPlaying) {
				pausedByExternal = true;
				pauseQuietly(0.2);
			}
		} else if (!userMuted && !document.hidden && !songFinished && pausedByExternal && !isPlaying) {
			pausedByExternal = false;
			if (world.ctx?.state === 'running') beginPlaying(false);
			else tryAutoStart();
		}
	};

	// Default is click-to-play (or explicit `trigger()` on first storm). Only arm a delayed page-load timer
	// when a caller explicitly opts into `autoStart: true`.
	syncUI();
	if (opts.autoStart && !userMuted) {
		armEarlyListeners();
		const elapsed = (typeof performance !== 'undefined' ? performance.now() : Date.now()) - pageStart;
		const remaining = Math.max(0, delayMs - elapsed);
		startTimer = setTimeout(tryAutoStart, remaining);
	}

	return {
		get state() {
			return currentState();
		},
		toggle,
		trigger,
		setExternalPause,
		destroy() {
			destroyed = true;
			clearTimeout(startTimer);
			clearSchedule();
			disarmEarlyListeners();
			disarmFallbackListeners();
			unsubState();
			document.removeEventListener('visibilitychange', onVisibility);
			for (const b of buttons) b.removeEventListener('click', onButtonClick);
			if (bus) {
				pauseQuietly(0.05);
				try {
					bus.padVoices[0].stop();
					bus.padVoices[1].stop();
					bus.padLfo.stop();
				} catch {
					// already stopped
				}
				bus.pianoMaster.disconnect();
				bus.pianoDry.disconnect();
				bus.pianoWet.disconnect();
				bus.padGain.disconnect();
				bus = null;
			}
		},
	};
}

/**
 * The sound of "First fire": a quiet clearing, made in Web Audio from noise (no samples, no network, no worklet).
 *
 * The rule is restraint. A listener should hear a place, never a synthesizer, and never smile at a sound effect:
 * - Everything is noise but the keyboard (the robot's typing: a solid object close by, struck, so it rings: damped
 *   modes, made once at load; see "The keyboard"). No oscillator, no other resonator that rings, no band-pass with a Q that gives a pitch. A one-shot
 *   is a fresh slice of a long noise buffer (a random offset each time, so nothing repeats), shaped by a soft
 *   envelope (a few milliseconds of attack at least: nothing starts abruptly) and gentle filters (Q at most 0.7).
 * - What could only be done as a pitched toy is left out: no bird calls, no insects, no crickets, no frogs, no fly,
 *   no robot servos or beeps, no CRT whine, no lamp buzz, no steam, no fox voice.
 * - The bed sits low; events sit only a little above it; the random processes are sparse, so the silence between
 *   them is part of the place. Rain is the most soothing state, not the busiest: a dense even bed, and the events in
 *   it thinned out.
 *
 * The sound is driven by the simulation, never a loop on its own: ear.ts turns each rendered frame into a
 * `SoundFrame` (plain numbers: the hour, the wind's gust field where the grass is bending, each fire's level and
 * place on the screen, the machine's power, where the robot and the fox are, the weather) and the instants between
 * two frames into `event`s (a foot down, a key pressed, the firebox catching, a needle ticking, a bird leaving its
 * wire). `frame` eases every running voice toward those numbers; `event` plays a one-shot at the place it names.
 * Random processes (the fire's crackle, leaves touching, drops) run at rates the frame sets, a few milliseconds ahead
 * on the audio clock.
 *
 * Space (space.ts): every source has a place in the world, from the same numbers the picture is drawn from, and is
 * heard from a head standing back along the view: a sphere head's two ears (each ear's delay and head shadow), 1/r
 * from the head, darker with distance and fog, dulled when the machine or a tree stands between, and sent to a short
 * outdoor reverb (early reflections off the machine's iron, the cabinets and the treeline from where they stand, a
 * dark 0.6 s tail, no hall). Wind and rain are beds: wide, two ears apart above 500 Hz and one below, leaning toward
 * where the gusts are; thunder's crack comes from its stroke's bearing and height, its roll wide and leaning that way.
 *
 * Families, each its own set of voices, so a render can solo one (`only`):
 * - wind: broadband air in three bands across the picture whose energy follows the gust field, the grass's hiss at
 *   the listener's feet, the pointer brushing through it, the canopy's rustle (answering later than the grass), now
 *   and then a leaf touching a leaf; brighter as the air clears after rain;
 * - fire: the firebox's low breath and a soft crackle (its rate and size from the flame's level), embers' ticks, a
 *   soft rush as it catches, the stack's puff, the camp stove's and the tail flame's soft rush;
 * - machine: a low thrum felt more than heard while it runs, soft key clicks, dull knocks (a gauge's needle, a lamp
 *   clunking on, the kettle's lid), the iron's ticks as it warms and cools, the kettle's simmer;
 * - life: footfalls (soft thuds: on stone with a little grit, in grass with a crush of blades), the fox's paws;
 * - wild: wing beats when a bird leaves or lands (no call), a drip into the puddle when it is wet;
 * - weather: rain as a dense, even bed whose level and brightness follow the rain rate (far air, the canopy's
 *   patter, a fine spatter at the listener's feet; denser and closer in a dark storm), separate drops on stone as soft
 *   unpitched ticks, a dull low drumming on the cabinets, soft plops in the puddles as they fill, and drips after it
 *   eases that slow over a minute. Gusts follow the weather's wind and rise with a storm cell.
 * - thunder, all filtered noise, distance / 343 s after its flash: near, a short tearing crack toward the bearing (a
 *   few bursts, a softened attack, an echo off the machine and trees) running into a wide roll of 6 to 12 s that swells
 *   unevenly and sinks lower as it decays, the rain ducked 2 to 3 dB for a second and a faint tick from the iron; mid,
 *   a dull thump then the roll; far, only a long soft darker roll. The first stroke of a cell is always far.
 *
 * The master: everything through a high-pass at 22 Hz, a gentle glue compressor and a limiter, then the level (in
 * from silence over 1.5 s on start; scripts/hero-sound-render.ts measures it), then the reader's presence (`presence`:
 * leaving the scene is walking away from a place: the level falls on a dB curve, a low-pass closes so the highs go
 * first and the fire's breath and far thunder linger, the picture narrows, the one-shots drop out before the beds,
 * the reverb's share grows; coming back reverses it), then the button's and the hidden tab's own soft fades. The
 * clock stops only once nothing could be heard for a while, and wakes ahead of the scene coming back.
 *
 * Thunder comes from the world's lightning strokes (`SoundFrame.strike`), distance / 343 s after the flash.
 *
 * `createHeroSound()` makes its own AudioContext, so call it inside a user gesture; scripts pass an
 * OfflineAudioContext. Buffers are made in slices with yields between (`ready`), so a click never blocks a frame.
 */
import { type SharedAudioGraph, F_MAJOR_LYDIAN_SCALE, getSharedAudioWorld, midiToFreq, playHarmonicTone } from '../audio-world';
import { mulberry32 } from '../film-voices';
import type { Beat, FoxAct } from './behave';
import { BARK, GROWL, HAPPY, JUMP, SHAKE, SHIVER, SNEEZE, SNIFF, YAWN } from './foxacts';
import type { V3 } from './math';
import type { Strike, Weather } from './sky';
import { Bed, type BedAt, type EarLaw, type Head, type Spot, Voice, dirSpot, lateral, spotOf, strikeDir } from './space';

export type Family = 'wind' | 'fire' | 'machine' | 'life' | 'wild' | 'weather';
export const FAMILIES: readonly Family[] = ['wind', 'fire', 'machine', 'life', 'wild', 'weather'];

export type SoundFrame = {
	/** The scene's clock, seconds. */
	time: number;
	/** The listener's head this frame (space.ts): every `Spot` below is where its source is to it. */
	head: Head;
	/** The hour, 0..1 of the day, and how much of each time of day it is (0..1 each). */
	hour: number;
	night: number;
	dawn: number;
	noon: number;
	dusk: number;
	/** The wind's strength, 1 a breeze. */
	wind: number;
	/** The gust field where the grass is: the mean (0..1), the gust front's screen x, and the mean in the left, middle and right thirds. */
	gust: number;
	gustX: number;
	gusts: [number, number, number];
	/** The gust in the grass in front of the robot (the listener's feet). */
	near: number;
	/** The gust in the tree's crown, and where the crown is. */
	canopy: number;
	canopyAt: Spot;
	/** Where the wind's three bands are: the gust field's left, middle and right thirds of the grass. */
	winds: [Spot, Spot, Spot];
	/** The pointer moving through the grass: how hard (0..1) and where. */
	brush: number;
	brushAt: Spot;
	/** The fires: the firebox, the camp stove, the fox's tail. Level 0 out to 1 burning (the firebox flares past 1). */
	fires: [Spot & { level: number }, Spot & { level: number }, Spot & { level: number }];
	/** The glow left in the grate when the fire is out. */
	embers: number;
	/** The spark running down the cable, while it runs. */
	spark: Spot & { level: number };
	/** The machine's power (0 cold .. 1 running) and the reels' turn rate, radians a second. */
	power: number;
	reels: number;
	/** The post lamp, 0 off .. 1 on (it dips). */
	lamp: number;
	robot: Spot & { move: number };
	fox: Spot & { move: number };
	/** The two birds: where, and whether on their perch. */
	birds: [Spot & { here: number }, Spot & { here: number }];
	/** Fixed things, where they are on the screen this frame. */
	at: {
		screen: Spot;
		reels: Spot;
		panel: Spot;
		post: Spot;
		kettle: Spot;
		door: Spot;
		machine: Spot;
		puddle: Spot;
		pond: Spot;
	};
	weather: Weather;
	/** The lightning stroke now (null between strokes); its sound comes from its bearing (space.ts `strikeDir`). */
	strike: Strike | null;
	/** World-reactive robot projects (optional so synthetic renders without builds stay valid). */
	works?: {
		/** Nest roof is built & standing: rain patters softly on its corrugated tin awning. */
		roof: boolean;
		roofAt: Spot;
		/** Cup spinner vane speed (0..1) once fitted: ultra-subtle airy bearing whisper. */
		spinner: number;
		spinnerAt: Spot;
	};
};

/**
 * The instants. `step-stone`/`step-grass`: a robot foot down. `paw-stone`/`paw-grass`/`paw-splash`: a fox's paw
 * down on a slab, in grass, in a puddle. The fox's moments (behave.ts `FoxAct`, on their act's clock: `ActCue`): a
 * yawn, a shake, a shiver, a sniff, `alert` (ears up: a huff, now and then a soft bark), `happy`, `sleepyLook`,
 * `chirp`, `flinch`, a `breath` asleep. `key`: a key pressed. `press`: the terminal or the firebox pressed by the
 * visitor; `poke-fox`, `poke-robot`: one of them pressed (the fox answers in its own voice, from the simulation). `spark`: the tail touches the terminal and the spark leaves. `igniter`: the
 * firebox's gas burner lit (behave.ts `Igniter`, on its own clock: the gas, the igniter's ticks, the catch). `ignite`: the
 * firebox catches (lit any way; after an `igniter`, only its first crackles). `puff`: the first puff from the stack. `gauge`: a needle ticks. `tap`: a knuckle on a gauge's
 * glass. `lamp`: a machine lamp switched (strength 1 on, small off). `relay`: a panel lamp flips. `lid`: the kettle's
 * lid drops back. `takeoff`, `land`: a bird leaves or comes back; `to` is the far end of its flight.
 * `drip`: a drop into the puddle. Some are heard as nothing at all (`poke-fox`, `poke-robot`, `relay`).
 * The thorn scene's moments (behave.ts `Beat`, on the beat's clock): `thorn-yelp` and `thorn-whimper`, the fox's
 * yelp as the thorn goes in and its whimper as it asks for help, both recorded (static/sound/thorn.wav,
 * `THORN_BANK`); `lick`, its tongue on its paw or the robot's hand; `thorn-tink`, the thorn landing on the ground;
 * `bandage-wrap`, the cloth wound round the paw; `bandage-pull`, the fox tugging it off.
 */
/** The page's menu, in the scene's world (`HeroSound.ui`): a choice taken, the cursor moved. */
export type UiKind = 'select' | 'tick';

export type SoundKind =
	| 'step-stone'
	| 'step-grass'
	| 'paw-stone'
	| 'paw-grass'
	| 'paw-splash'
	| FoxAct
	| 'key'
	| 'press'
	| 'poke-fox'
	| 'poke-robot'
	| 'spark'
	| 'igniter'
	| 'ignite'
	| 'puff'
	| 'gauge'
	| 'tap'
	| 'lamp'
	| 'relay'
	| 'lid'
	| 'takeoff'
	| 'land'
	| 'drip'
	| 'fizz'
	| 'thorn-yelp'
	| 'thorn-whimper'
	| 'lick'
	| 'thorn-tink'
	| 'bandage-wrap'
	| 'bandage-pull'
	| 'sq-chatter'
	| 'sq-scold'
	| 'sq-crack'
	| 'sq-baffle'
	| 'robot-chime';

const FAMILY_OF: Record<SoundKind, Family> = {
	'step-stone': 'life',
	'step-grass': 'life',
	'paw-stone': 'life',
	'paw-grass': 'life',
	'paw-splash': 'life',
	yawn: 'life',
	shake: 'life',
	shiver: 'life',
	sniff: 'life',
	excited: 'life',
	pawLift: 'life',
	dig: 'life',
	sneeze: 'life',
	pounce: 'life',
	rear: 'life',
	hackles: 'life',
	growl: 'life',
	bark: 'life',
	// (The stalk of a bird on the ground, behave.ts `Fox.stalkPart`: its moments.)
	stalk: 'life',
	freeze: 'life',
	shimmy: 'life',
	wiggle: 'life',
	dash: 'life',
	snap: 'life',
	huff: 'life',
	hop: 'life',
	jump: 'life',
	alert: 'life',
	happy: 'life',
	sleepyLook: 'life',
	chirp: 'life',
	flinch: 'life',
	breath: 'life',
	'poke-fox': 'life',
	'poke-robot': 'life',
	key: 'machine',
	press: 'machine',
	gauge: 'machine',
	tap: 'machine',
	lamp: 'machine',
	relay: 'machine',
	lid: 'machine',
	spark: 'fire',
	igniter: 'fire',
	ignite: 'fire',
	puff: 'fire',
	takeoff: 'wild',
	land: 'wild',
	drip: 'wild',
	fizz: 'weather',
	'thorn-yelp': 'life',
	'thorn-whimper': 'life',
	lick: 'life',
	'thorn-tink': 'life',
	'bandage-wrap': 'life',
	'bandage-pull': 'life',
	// The squirrel (squirrel.ts `SqSound`), wild as the birds are.
	'sq-chatter': 'wild',
	'sq-scold': 'wild',
	'sq-crack': 'wild',
	'sq-baffle': 'wild',
	'robot-chime': 'machine',
};

/**
 * The thorn scene's beats that are heard (ear.ts plays them as these cues); the others are silent: the paw shaken,
 * taken, tested and the thorn drawn are too small to hear over the place.
 */
export const THORN_HEARD: Partial<Record<Beat, SoundKind>> = {
	thorn_yelp: 'thorn-yelp',
	fox_whimper: 'thorn-whimper',
	paw_lick: 'lick',
	hand_lick: 'lick',
	thorn_tink: 'thorn-tink',
	bandage_wrap: 'bandage-wrap',
	bandage_pull: 'bandage-pull',
};

/** What is sounding: each running voice's gain now, and how many one-shots of each kind have played. */
export type SoundDebug = { loops: Record<string, number>; hits: Record<string, number>; weather: Weather | null; presence: number; state: string };

export type HeroSound = {
	readonly ctx: BaseAudioContext;
	/** Resolves when every buffer is made; frames and events before then are dropped. */
	readonly ready: Promise<void>;
	/** Starts the context and fades in from silence over 1.5 s. Call from a user gesture. */
	start(): Promise<void>;
	/**
	 * Where the reader is, the one input for leaving and coming back to the place: `p` 0..1, how much of the scene is
	 * on the screen (eased), smoothed here over about 1.5 s; `near`, the scene is close to the screen (the clock wakes
	 * ahead of the fade-in). Presence sets the level on a dB curve, closes a low-pass (the highs go first), narrows the
	 * picture, drops the one-shots before the beds and leans toward the reverb. Nothing for 3 s stops the clock.
	 */
	presence(p: number, near: boolean): void;
	/** The speaker button: out over 0.4 s, in over 0.8 s. */
	setMuted(muted: boolean): void;
	/** The tab hidden: out over 0.3 s, in over 1 s on return. */
	setHidden(hidden: boolean): void;
	/** The clock runs and frames are heard (false while it sleeps: the ear forgets, so no burst of events on return). */
	readonly awake: boolean;
	frame(s: SoundFrame): void;
	/** An instant at a place; a key's extras (which hand, how far ahead it lands) in `key`; the fox's, in `act`. */
	event(kind: SoundKind, at: Spot, strength: number, to?: Spot, key?: KeyCue, act?: ActCue): void;
	/**
	 * The page's menu (client/home.ts, through ear.ts): `select`, a choice taken, a relay pulling in with a soft rush of
	 * air under the page's glide that dies away as it lands (`glide` seconds; none for 0); `tick`, the cursor moved,
	 * smaller and quieter. Each time a different variant at a slightly different level and rate. Into the limiter beside
	 * the scene, so the level, presence, the speaker button and the hidden tab hold it as they hold the scene.
	 */
	ui(kind: UiKind, glide?: number): void;
	/** What is sounding (for `?hero-sound-debug` and the render script). */
	debug(): SoundDebug;
	/** Stops everything and closes a context it made. */
	close(): void;
};

export type SoundOpts = {
	/** A context to play into (an OfflineAudioContext for a render); by default a new AudioContext. */
	ctx?: BaseAudioContext;
	/** Shared live acoustic world (`audio-world.ts`): routes hero SFX into the same AudioContext, warm tape bus, and dark wooden hall as the ambient felt piano. */
	shared?: SharedAudioGraph;
	/** Only these families (a render's solo); all by default. */
	only?: readonly Family[];
	seed?: number;
	/** How a head hears a spot (space.ts `earsOf`; scripts/hero-space-check.ts plants a wrong one to see its checks fail). */
	law?: EarLaw;
	/**
	 * The bytes of static/sound/igniter.wav (`IGNITER_BANK`), fetched by the caller: the page's ear.ts, or a render's
	 * script. `ready` waits for them; without them an `igniter` cue throws.
	 */
	igniter?: Promise<ArrayBuffer>;
	/**
	 * The bytes of static/sound/thorn.wav (`THORN_BANK`), fetched by the caller as `igniter` is. `ready` waits for them;
	 * without them a `thorn-yelp` or `thorn-whimper` cue throws.
	 */
	thorn?: Promise<ArrayBuffer>;
	/**
	 * The bytes of static/sound/squirrel.wav (`SQUIRREL_BANK`), fetched by the caller as `igniter` is. `ready` waits for
	 * them; without them a squirrel's cue (`sq-chatter`, `sq-scold`, `sq-crack`) throws.
	 */
	squirrel?: Promise<ArrayBuffer>;
	/**
	 * The planted control of scripts/hero-sound-render.ts: the splice's cracks scheduled where they fell, past or not
	 * (c2917fd47e's bug: a render begun just after a fizz scheduled one before its zero, and the render stalled).
	 */
	untrimmed?: boolean;
};

/** The whole place's level after the limiter: the one knob for how loud the page is. */
const MASTER = 0.48;
/** The keyboard's level (a medium letter's press peaks here before its place): under the fire's breath and the rain. */
const KEYS_LEVEL = 0.07;
/**
 * The fox's sounds, each one's peak before its place (the fox's, panned and lowered by where it stands): its voice
 * under the keyboard, its breath asleep and its paws barely there.
 */
/** The firebox's igniter (the gas, the ticks, the catch), its peak before its place: as quiet as the fox's voice. */
const IGNITER_LEVEL = 0.05;
const FOX_LEVEL = { growl: 0.035, bark: 0.13, yawn: 0.042, sniff: 0.045, breath: 0.018, shake: 0.055, shiver: 0.018, huff: 0.039, yip: 0.045, chirp: 0.037, happy: 0.034, sleepy: 0.025, whimper: 0.022 } as const;
/**
 * The thorn scene's sounds before their places: the fox's recorded yelp and whimper, peaks set so neither is louder
 * than its own voice (a recording is denser than the synthesised calls: at 0.04, under its yip's 0.045, the yelp's
 * loudest 400 ms stood 2.5 dB over the fox's loudest moment; scripts/hero-sound-render.ts holds them under it); the
 * thorn's tink a peak, the licks and the bandage `hit` gains, all barely there, as its paws are.
 */
const THORN_LEVEL = { yelp: 0.024, whimper: 0.02, lick: 0.004, tink: 0.006, wrap: 0.003, pull: 0.005 } as const;
/**
 * The squirrel's recorded sounds, each one's peak before its place: small and up in the yard, under the birds' wings
 * and the fox's voice (scripts/hero-sound-render.ts holds them under the fox's voice).
 */
const SQUIRREL_LEVEL = { chatter: 0.014, scold: 0.016, crack: 0.03 } as const;
/** How far ahead of the audio clock frame-driven events are scheduled, seconds. */
const LEAD = 0.012;
/** The page's menu (`ui`), peaks before the master's level: the choice's relay, the cursor's tick, the air under the glide. */
const UI_SELECT = 0.16;
const UI_TICK = 0.045;
const UI_AIR = 0.035;
/** Seconds: the first start's fade in; the speaker button out and in; the tab hidden and back; presence's smoothing. */
const START_IN = 1.5;
const MUTE_OUT = 0.4;
const MUTE_IN = 0.8;
const HIDE_OUT = 0.3;
const HIDE_IN = 1;
/**
 * Presence is smoothed by two stages of this time constant (critically damped: it starts and ends gently, is halfway
 * in about 1.8 s, and even a jump of the whole page moves the level about 1 dB per 50 ms at most).
 */
const PRESENCE_TAU = 1.1;
/** Presence this close to 0 for this long stops the clock. */
const ASLEEP_AFTER = 3;

const clamp = (x: number, a = 0, b = 1) => (x < a ? a : x > b ? b : x);
const TAU = Math.PI * 2;

// ---------------------------------------------------------------------------------------------------------------
// Making buffers. Everything here is plain arithmetic into Float32Arrays; nothing touches the audio graph.

type Rand = () => number;

/** An RBJ low- or high-pass run over `x` in place (Q at most 0.7 here: no peak, no pitch). */
function biquad(x: Float32Array, type: 'lp' | 'hp', f: number, q: number, sr: number): Float32Array {
	const w = (TAU * Math.min(f, sr * 0.45)) / sr;
	const c = Math.cos(w);
	const a = Math.sin(w) / (2 * q);
	const [b0, b1, b2] = type === 'lp' ? [(1 - c) / 2, 1 - c, (1 - c) / 2] : [(1 + c) / 2, -(1 + c), (1 + c) / 2];
	const a0 = 1 + a;
	const a1 = -2 * c;
	const a2 = 1 - a;
	let x1 = 0;
	let x2 = 0;
	let y1 = 0;
	let y2 = 0;
	for (let i = 0; i < x.length; i++) {
		const x0 = x[i];
		const y0 = (b0 * x0 + b1 * x1 + b2 * x2 - a1 * y1 - a2 * y2) / a0;
		x2 = x1;
		x1 = x0;
		y2 = y1;
		y1 = y0;
		x[i] = y0;
	}
	return x;
}

const white = (n: number, r: Rand) => {
	const x = new Float32Array(n);
	for (let i = 0; i < n; i++) x[i] = r() * 2 - 1;
	return x;
};
/** Brownish noise: integrated white, leaking so it stays centred. */
function brown(n: number, r: Rand): Float32Array {
	const x = new Float32Array(n);
	let b = 0;
	for (let i = 0; i < n; i++) {
		b = (b + 0.04 * (r() * 2 - 1)) * 0.996;
		x[i] = b * 6;
	}
	return x;
}
/** Pink-ish noise (Paul Kellet's three-pole filter on white): the even, natural spectrum of a far, wide source. */
function pink(n: number, r: Rand): Float32Array {
	const x = new Float32Array(n);
	let b0 = 0;
	let b1 = 0;
	let b2 = 0;
	for (let i = 0; i < n; i++) {
		const w = r() * 2 - 1;
		b0 = 0.99765 * b0 + w * 0.099046;
		b1 = 0.963 * b1 + w * 0.2965164;
		b2 = 0.57 * b2 + w * 1.0526913;
		x[i] = (b0 + b1 + b2 + w * 0.1848) * 0.25;
	}
	return x;
}
/** A slow random wobble, 0..1, about `hz` turns a second (smoothed held values). */
function wobble(n: number, sr: number, hz: number, r: Rand): Float32Array {
	const x = new Float32Array(n);
	const hold = Math.max(1, Math.floor(sr / hz));
	let v = r();
	let target = r();
	const k = 1 - Math.exp(-3 / hold);
	for (let i = 0; i < n; i++) {
		if (i % hold === 0) target = r();
		v += (target - v) * k;
		x[i] = v;
	}
	return x;
}
/** Makes a buffer loop without a seam: `x` is `n + fade` long; the tail is cross-faded into the head. */
function seamless(x: Float32Array, n: number, fade: number): Float32Array {
	const out = x.slice(0, n);
	for (let i = 0; i < fade; i++) {
		const k = i / fade;
		out[i] = x[i] * Math.sqrt(k) + x[n + i] * Math.sqrt(1 - k);
	}
	return out;
}
const peakOf = (x: Float32Array) => {
	let p = 0;
	for (let i = 0; i < x.length; i++) p = Math.max(p, Math.abs(x[i]));
	return p;
};
const rmsOf = (x: Float32Array) => {
	let e = 0;
	for (let i = 0; i < x.length; i++) e += x[i] * x[i];
	return Math.sqrt(e / Math.max(1, x.length));
};
function scaleTo(x: Float32Array, k: number): Float32Array {
	for (let i = 0; i < x.length; i++) x[i] *= k;
	return x;
}
const toPeak = (x: Float32Array, p = 1) => scaleTo(x, p / (peakOf(x) || 1));
const toRms = (x: Float32Array, r: number) => scaleTo(x, r / (rmsOf(x) || 1));
/** Pareto-ish sizes: mostly small, now and then bigger, at most `cap`. */
const size = (r: Rand, k = 0.8, cap = 6) => Math.min(cap, (1 - r()) ** -k);
/**
 * A field of tiny noise grains (each a burst of `dur` seconds with a soft 0.3 ms attack), `perSec` of them, sized
 * Pareto up to `cap`, spread across the two ears: leaves touching, rain on many surfaces. Dense and small, so no
 * single grain is heard and the loop has nothing to recognise.
 */
function grains(n: number, sr: number, r: Rand, perSec: number, dur: [number, number], ch: number, cap: number): Float32Array {
	const x = new Float32Array(n);
	const count = Math.floor((n / sr) * perSec);
	for (let k = 0; k < count; k++) {
		const at = Math.floor(r() * n);
		const side = r();
		const g = (ch === 0 ? Math.cos(side * Math.PI * 0.5) : Math.sin(side * Math.PI * 0.5)) * size(r, 0.6, cap);
		const d = dur[0] + r() * (dur[1] - dur[0]);
		const len = Math.min(n - at, Math.floor(sr * d * 5));
		for (let i = 0; i < len; i++) {
			const t = i / sr;
			x[at + i] += g * (r() * 2 - 1) * Math.exp(-t / d) * Math.min(1, t / 0.0003);
		}
	}
	return x;
}

// ---------------------------------------------------------------------------------------------------------------
// The keyboard: the one thing here that rings, because it is a solid object an arm's length from the listener and a
// keyboard that does not ring is a box of noise. The board is the enthusiast's "thock" build: Holy Panda tactile
// switches (the switch with the cult following: a Halo stem in a Panda housing, a big rounded bump right at the top
// of the travel), lubed (no spring ping, no scratch), thick PBT caps, a gasket-mounted plate in a solid foamed case,
// lubed and clipped stabilizers (no rattle). What that sounds like, and what is modelled here:
// - a press: the stem's legs snapping over the leaf near the top (the tactile bump, a soft dull "tock" some 20 dB
//   under the rest, 8 to 25 ms before the bottom: the faster the press, the sooner), then the bottom-out: the cap,
//   driven by a finger, lands on the stem pole; that soft, broad force rings the board's low modes (the case and the
//   desk around 110 to 230 Hz, the plate 380 to 600, the cap's hollow 650 to 900; each damped within 5 to 25 ms by
//   the gasket and the foam) and a short hard tick of plastic on nylon rings the housing (1.6 to 2 kHz) and the stem
//   (3 kHz and up) a little: the muted mid "clack". Bottom-out energy sits mostly under 1.5 kHz.
// - a release (`hold` after): the spring throws the slider up into the top housing: quieter (about 10 dB), a little
//   higher and shorter (less of the board, more of the cap and housing), with the Holy Panda's return bump just before.
// - each key its own: the cap's hollow by its row (the profile's height), the case's and plate's share by its column
//   (the middle of the plate gives more low end than its ends), a few per cent of random spread in every mode, two
//   hardnesses (a soft press is a wider, darker pulse). The spacebar is a long bar on three stems (two of them the
//   stabilizers', landing within a couple of milliseconds): deeper (a bar mode near 150 Hz), longer, a broader onset.
//   Enter and Backspace are 2u-sized stabilized keys: between the two, heavier than a letter.
// Each strike at play time: one of its key's variants (never the one just played), a playback rate within a couple
// of per cent, its own gain and bump timing, so no two strikes in a row are the same sound.

/** Which key is heard: a letter, the spacebar, Enter, Backspace. */
export type Keycap = 'alpha' | 'space' | 'enter' | 'back';
/** A key cue's extras: which hand landed it (none: the line's Enter), how many seconds from now it lands, the key if it is known. */
export type KeyCue = { hand?: 0 | 1; delay?: number; cap?: Keycap };
/**
 * A fox cue's extras: how many seconds from now its act's clock reads 0 (it may have begun up to a step ago: what is
 * already past is skipped, the rest keeps its place), and how long the act runs. The firebox's lighting is one too:
 * `dur` is its catch, `ticks` its igniter's (seconds on the same clock).
 */
export type ActCue = { delay: number; dur: number; ticks?: readonly number[] };
/** A mode of the board: frequency (Hz), decay time constant (s), amplitude for a slow push (unit-area force). */
type Mode = { f: number; tau: number; a: number };

/**
 * A collision, added into `out` from sample `at`: a raised-cosine force pulse `width` seconds long (with `rough`
 * relative noise on it, the contact's grain), one per stem `[delay s, weight]`, ringing `modes` (two-pole resonators,
 * each giving amplitude `a` to a push slower than its period; a pulse shorter than the period excites it less, so a
 * soft wide pulse is a dark sound and a short hard one a bright one).
 */
function collide(out: Float32Array, at: number, sr: number, modes: readonly Mode[], width: number, rough: number, r: Rand, gain: number, stems: readonly (readonly [number, number])[] = [[0, 1]]) {
	const W = Math.max(2, Math.round(width * sr));
	const span = W + Math.round(Math.max(...stems.map(([d]) => d)) * sr) + 1;
	const e = new Float32Array(span);
	for (const [d, w] of stems) {
		const o = Math.round(d * sr);
		for (let i = 0; i < W; i++) e[o + i] += ((w * (0.5 - 0.5 * Math.cos((TAU * (i + 0.5)) / W))) / (W / 2)) * (1 + rough * (r() * 2 - 1));
	}
	for (const m of modes) {
		const R = Math.exp(-1 / (m.tau * sr));
		const th = (TAU * Math.min(m.f, sr * 0.45)) / sr;
		const c1 = 2 * R * Math.cos(th);
		const c2 = -R * R;
		const b = gain * m.a * Math.sin(th);
		const len = Math.min(out.length - at, span + Math.ceil(m.tau * sr * 8));
		let y1 = 0;
		let y2 = 0;
		for (let i = 0; i < len; i++) {
			const y = (i < span ? b * e[i] : 0) + c1 * y1 + c2 * y2;
			out[at + i] += y;
			y2 = y1;
			y1 = y;
		}
	}
}
/** Grain of a contact: a short burst of band-limited noise (soft 0.3 ms rise, `dur` s decay), added into `out` from `at`. */
function grit(out: Float32Array, at: number, sr: number, dur: number, hp: number, lp: number, gain: number, r: Rand) {
	const n = Math.min(out.length - at, Math.ceil(dur * sr * 7));
	if (n <= 0) return;
	const x = new Float32Array(n);
	for (let i = 0; i < n; i++) x[i] = (r() * 2 - 1) * Math.exp(-i / (dur * sr)) * Math.min(1, i / (0.0003 * sr));
	biquad(biquad(x, 'hp', hp, 0.6, sr), 'lp', lp, 0.6, sr);
	for (let i = 0; i < n; i++) out[at + i] += gain * x[i];
}

/** The letters, row by row (top, home, bottom), with each row's stagger in key widths, and how often each is typed (English, per cent). */
const ROWS = ['qwertyuiop', 'asdfghjkl', 'zxcvbnm'] as const;
const STAGGER = [0.25, 0.5, 0.75];
const FREQ: Record<string, number> = { e: 12.7, t: 9.1, a: 8.2, o: 7.5, i: 7, n: 6.7, s: 6.3, h: 6.1, r: 6, d: 4.3, l: 4, c: 2.8, u: 2.8, m: 2.4, w: 2.4, f: 2.2, g: 2, y: 2, p: 1.9, b: 1.5, v: 1, k: 0.8, j: 0.15, x: 0.15, q: 0.1, z: 0.07 };
/** Which hand types a letter (touch typing): the left up to t, g, b. */
const LEFT = new Set('qwertasdfgzxcvb');
/** The keycap's hollow by row: the profile's caps are tallest on the top row (lower), lowest on the home row (higher). */
const CAP_HZ = [690, 820, 760];
type Letter = { ch: string; row: number; u: number; hand: 0 | 1; w: number };
const LETTERS: Letter[] = ROWS.flatMap((row, ri) => [...row].map((ch, ci) => ({ ch, row: ri, u: (ci + STAGGER[ri] - 5) / 5.5, hand: LEFT.has(ch) ? (0 as const) : (1 as const), w: FREQ[ch] ?? 0.1 })));

/** The board's modes for a key: `j` spreads a value by a fraction at random (each variant its own). */
function keyModes(cap: Keycap, row: number, u: number, r: Rand): { body: Mode[]; tick: Mode[] } {
	const j = (x: number, s: number) => x * (1 + s * (r() * 2 - 1));
	const m = (f: number, tau: number, a: number): Mode => ({ f: j(f, 0.035), tau: j(tau, 0.15), a: j(a, 0.18) });
	const edge = u * u;
	switch (cap) {
		case 'alpha':
			return {
				body: [m(118, 0.022, 0.38), m(215 * (1 + 0.05 * edge), 0.014, 1 - 0.25 * edge), m(390 + 22 * row, 0.009, 0.8 * (0.85 + 0.3 * (1 - edge))), m(560, 0.007, 0.55), m(CAP_HZ[row], 0.006, 0.78), m(1050, 0.004, 0.35)],
				tick: [m(1450, 0.0026, 0.65), m(2150, 0.0018, 0.35), m(2850, 0.0011, 0.16)],
			};
		case 'space':
			// A warm, velvety thocky spacebar: soft low resonance, zero metallic ping.
			return {
				body: [m(110, 0.028, 0.5), m(156, 0.022, 0.92), m(220, 0.017, 0.8), m(410, 0.011, 0.7), m(580, 0.007, 0.48), m(960, 0.004, 0.25)],
				tick: [m(1320, 0.003, 0.7), m(1980, 0.002, 0.35), m(2650, 0.0011, 0.14)],
			};
		case 'enter':
			return {
				body: [m(114, 0.024, 0.42), m(192, 0.017, 1), m(365, 0.011, 0.72), m(590, 0.007, 0.78), m(980, 0.004, 0.32)],
				tick: [m(1400, 0.0028, 0.62), m(2050, 0.0018, 0.32), m(2750, 0.0011, 0.12)],
			};
		case 'back':
			return {
				body: [m(116, 0.022, 0.38), m(200, 0.016, 0.92), m(380, 0.01, 0.72), m(620, 0.0065, 0.76), m(1020, 0.004, 0.32)],
				tick: [m(1420, 0.0026, 0.62), m(2100, 0.0018, 0.32), m(2800, 0.0011, 0.12)],
			};
	}
}
/** The stems that land for a key: the spacebar's two stabilizers either side, a 2u key's one. */
function stemsOf(cap: Keycap, r: Rand): [number, number][] {
	if (cap === 'space') return [[0, 1], [0.0004 + 0.0014 * r(), 0.55], [0.0004 + 0.0014 * r(), 0.55]];
	if (cap === 'enter' || cap === 'back') return [[0, 1], [0.0003 + 0.0009 * r(), 0.5]];
	return [[0, 1]];
}
/** Seconds of ring kept after a strike's start (each buffer ends faded, under -60 dB of its peak). */
const RING = { alpha: 0.12, space: 0.2, enter: 0.16, back: 0.15 } as const;
/**
 * A felt-damped key press (`hard` 0 soft .. 1 hard): warm wooden-desk thock with soft wool damping,
 * rounded upper spectrum (<= 3 kHz) so typing sits peacefully under the ambient felt piano.
 */
function pressOf(cap: Keycap, row: number, u: number, hard: number, sr: number, r: Rand): Float32Array {
	const out = new Float32Array(Math.round(RING[cap] * sr));
	const { body, tick } = keyModes(cap, row, u, r);
	const stems = stemsOf(cap, r);
	const wide = cap === 'space' ? 1.3 : 1.08;
	collide(out, 0, sr, body, (0.0009 - 0.00024 * hard) * wide, 0.2, r, 1, stems);
	collide(out, 0, sr, tick, 0.00028, 0.28, r, 0.42 + 0.28 * hard, stems);
	grit(out, 0, sr, 0.001, 500, 2900, 0.04 + 0.03 * hard, r);
	biquad(out, 'lp', 3000, 0.55, sr);
	return fadeOut(out, sr);
}
/** A release: gentle felt-damped return bump, warmer and softer. */
function releaseOf(cap: Keycap, row: number, u: number, sr: number, r: Rand): Float32Array {
	const out = new Float32Array(Math.round(RING[cap] * 0.8 * sr));
	const { body, tick } = keyModes(cap, row, u, r);
	const up = (ms: Mode[], f: number, a: number, tau: number) => ms.map((m) => ({ f: m.f * f, a: m.a * a, tau: m.tau * tau }));
	const lead = Math.round((0.004 + 0.003 * r()) * sr);
	grit(out, 0, sr, 0.0015, 450, 2000, 0.004, r);
	const low = body.map((m, i) => ({ f: m.f * (i < 2 ? 1 : 1.08), a: m.a * (i < 2 ? 0.25 : 0.5), tau: m.tau * 0.7 }));
	collide(out, lead, sr, low, 0.0006, 0.22, r, 0.28, stemsOf(cap, r));
	collide(out, lead, sr, up(tick, 1.08, 0.7, 0.75), 0.0003, 0.3, r, 0.1, stemsOf(cap, r));
	biquad(out, 'lp', 2800, 0.55, sr);
	return fadeOut(out, sr);
}
/** The tactile bump on the way down: soft, warm, lubed felt-switch scuff. */
function bumpOf(sr: number, r: Rand): Float32Array {
	const out = new Float32Array(Math.round(0.03 * sr));
	grit(out, 0, sr, 0.002, 320, 2100, 0.08, r);
	collide(out, 0, sr, [{ f: 620 * (0.92 + 0.16 * r()), tau: 0.0035, a: 0.5 }, { f: 1250 * (0.92 + 0.16 * r()), tau: 0.0018, a: 0.24 }, { f: 260, tau: 0.0045, a: 0.32 }], 0.0008, 0.3, r, 0.3);
	biquad(out, 'lp', 2400, 0.55, sr);
	return fadeOut(out, sr);
}
/** Fades the last 3 ms to nothing (a buffer that stops on a sample that is not zero clicks). */
function fadeOut(x: Float32Array, sr: number): Float32Array {
	const n = Math.min(x.length, Math.round(0.003 * sr));
	for (let i = 0; i < n; i++) x[x.length - 1 - i] *= i / n;
	return x;
}

/**
 * Handcrafted warm wooden/felt UI tones (`HeroSound.ui`), harmonized to F Major / Lydian:
 * - `tick` (cursor move): delicate muted wooden key-cap tap with a whisper-soft Fmaj9 harmonic breath (no metallic ping).
 * - `select` (choice taken): warm felt-marimba fifth/ninth double-stop over a soft wooden body knock, smoothly faded
 *   and low-passed so it feels part of the same calm acoustic room as the felt piano.
 */
function relayOf(sr: number, r: Rand, kind: UiKind): Float32Array<ArrayBuffer> {
	const v = () => 0.96 + 0.08 * r();
	const dur = kind === 'select' ? 0.34 : 0.075;
	const out = new Float32Array(Math.round(dur * sr));
	const addFeltNote = (midi: number, atSec: number, amp: number, tau: number) => {
		const f0 = midiToFreq(midi) * (0.996 + 0.008 * r());
		const o = Math.round(atSec * sr);
		const attack = Math.max(1, Math.round(0.005 * sr));
		for (let i = 0; o + i < out.length; i++) {
			const u = i / sr;
			const env = (i < attack ? i / attack : 1) * Math.exp(-u / tau);
			const sig = Math.sin(TAU * f0 * u) + 0.24 * Math.sin(TAU * f0 * 2.001 * u) * Math.exp(-u / (tau * 0.45));
			out[o + i] += amp * env * sig;
		}
	};
	if (kind === 'tick') {
		// Soft wooden felt tap + tiny Fmaj9 upper-voice ghost (C5 / D5 / E5 / G5)
		const notes = [72, 74, 76, 79];
		const midi = notes[Math.floor(r() * notes.length)]!;
		collide(out, 0, sr, [{ f: 420 * v(), tau: 0.004, a: 0.65 }, { f: 980 * v(), tau: 0.0022, a: 0.38 }], 0.0007, 0.22, r, 0.55);
		grit(out, 0, sr, 0.0012, 350, 1900, 0.08, r);
		addFeltNote(midi, 0.002, 0.34, 0.022);
		biquad(out, 'lp', 2200, 0.55, sr);
	} else {
		// Warm wooden body tap + open Fmaj9 / Lydian fifth-ninth felt-marimba bloom
		const pairs: readonly [number, number][] = [
			[65, 72], // F4 + C5
			[69, 76], // A4 + E5
			[67, 74], // G4 + D5
			[60, 69], // C4 + A4
		];
		const [root, top] = pairs[Math.floor(r() * pairs.length)]!;
		collide(out, 0, sr, [{ f: 185 * v(), tau: 0.016, a: 0.85 }, { f: 440 * v(), tau: 0.007, a: 0.45 }], 0.0014, 0.18, r, 0.42);
		grit(out, 0, sr, 0.0018, 280, 1600, 0.06, r);
		addFeltNote(root, 0.003, 0.58, 0.095);
		addFeltNote(top, 0.018 + 0.006 * r(), 0.42, 0.115);
		biquad(out, 'lp', 2600, 0.55, sr);
	}
	let m = 0;
	for (let i = 0; i < out.length; i++) {
		out[i] = Math.tanh(1.15 * out[i]);
		m = Math.max(m, Math.abs(out[i]));
	}
	if (m > 0) for (let i = 0; i < out.length; i++) out[i] /= m;
	fadeOut(out, sr);
	return out;
}

// ---------------------------------------------------------------------------------------------------------------
// The fox. Its paws and its fur are noise like everything else; its voice is the one other thing here with a pitch
// (the keyboard's modes are the first): a small canid's throat, a glottal tone and breath through a short tract's
// resonances (a fox's tract is short, so they sit high: the first near 1 kHz), kept breathy, short and quiet. Each
// sound is made when its moment comes, from the fox's own random stream, so no two are the same; each is laid out on
// its act's clock (foxacts.ts), the same seconds the pose keeps to.

/** A contour: [seconds, value] knots, straight between, held past the ends. */
type Knots = readonly (readonly [number, number])[];
function valueAt(k: Knots, t: number): number {
	if (t <= k[0][0]) return k[0][1];
	for (let i = 1; i < k.length; i++) {
		const [t1, v1] = k[i];
		if (t <= t1) {
			const [t0, v0] = k[i - 1];
			return v0 + ((v1 - v0) * (t - t0)) / (t1 - t0 || 1);
		}
	}
	return k[k.length - 1][1];
}
/** Adds `x`, scaled so its peak is `peak`, into `out` from second `at` (each part of a sound made alone and set at its own level). */
function put(out: Float32Array, x: Float32Array, at: number, peak: number, sr: number) {
	const m = peakOf(x);
	const o = Math.round(at * sr);
	if (!(m > 0) || !(peak > 0)) return;
	const n = Math.min(x.length, out.length - o);
	for (let i = Math.max(0, -o); i < n; i++) out[o + i] += (x[i] / m) * peak;
}
/** Breath without voice: `dur` seconds of noise, loudness `amp`, through a low-pass at `lp` Hz (both contours) and a high-pass at `hp`. */
function hiss(sr: number, r: Rand, dur: number, amp: Knots, lp: Knots, hp: number): Float32Array {
	const n = Math.max(1, Math.round(dur * sr));
	const x = new Float32Array(n);
	let a1 = 0;
	let a2 = 0;
	let k = 0;
	for (let i = 0; i < n; i++) {
		if (i % 32 === 0) k = 1 - Math.exp((-TAU * valueAt(lp, i / sr)) / sr);
		a1 += k * (r() * 2 - 1 - a1);
		a2 += k * (a1 - a2);
		x[i] = a2 * valueAt(amp, i / sr);
	}
	return biquad(x, 'hp', hp, 0.6, sr);
}
/**
 * A throat: `dur` seconds of a glottal tone at `f0` Hz, loudness `amp`, `air` how much of it is breath (0..1), all
 * contours, through the tract's resonances (each a centre contour in Hz, a width and a gain: the mouth opened wider,
 * the first one higher). Each period's length wanders by `jitter` and its loudness with it; `rough` lowers every other
 * period (a hoarse, doubled voice: the bark's); `tilt`, how fast the harmonics fall (2 a near-pure whine, 1 a bright
 * bark). The breath is pulsed with the glottis, stronger as it opens.
 */
type Throat = { dur: number; f0: Knots; amp: Knots; air: Knots; formants: readonly { f: Knots; bw: number; g: number }[]; jitter: number; rough: number; tilt: number };
function throat(sr: number, r: Rand, v: Throat): Float32Array {
	const n = Math.round(v.dur * sr);
	const src = new Float32Array(n);
	const H = 12;
	const w = Array.from({ length: H + 1 }, (_, k) => (k ? k ** -v.tilt : 0));
	let ph = 0;
	let j = 1;
	let odd = false;
	for (let i = 0; i < n; i++) {
		const t = i / sr;
		const f = valueAt(v.f0, t) * j;
		ph += f / sr;
		if (ph >= 1) {
			ph -= 1;
			j = 1 + v.jitter * (r() * 2 - 1);
			odd = !odd;
		}
		const th = TAU * ph;
		const c2 = 2 * Math.cos(th);
		let prev = 0;
		let cur = Math.sin(th);
		let tone = w[1] * cur;
		// Softened harmonic series capped at 3.2 kHz (warm, breathy, never raspy or buzzy).
		for (let k = 2; k <= H && k * f < 3200; k++) {
			const next = c2 * cur - prev;
			prev = cur;
			cur = next;
			tone += w[k] * cur;
		}
		const air = valueAt(v.air, t);
		const voiced = tone * (2 - j) * (odd ? 1 - 0.35 * v.rough : 1);
		src[i] = valueAt(v.amp, t) * ((1 - air) * voiced + air * (r() * 2 - 1) * (0.6 + 0.4 * Math.cos(th)));
	}
	const out = new Float32Array(n);
	for (const fm of v.formants) {
		const R = Math.exp((-Math.PI * fm.bw) / sr);
		let c1 = 0;
		let b0 = 0;
		let y1 = 0;
		let y2 = 0;
		for (let i = 0; i < n; i++) {
			if (i % 32 === 0) {
				const th = (TAU * Math.min(valueAt(fm.f, i / sr), sr * 0.45)) / sr;
				c1 = 2 * R * Math.cos(th);
				// About unit gain at the centre.
				b0 = fm.g * (1 - R) * 2 * Math.sin(th);
			}
			const y = b0 * src[i] + c1 * y1 - R * R * y2;
			y2 = y1;
			y1 = y;
			out[i] += y;
		}
	}
	biquad(out, 'lp', 2800, 0.55, sr);
	return fadeOut(out, sr);
}
/** A small soft contact (teeth meeting, a claw on stone, a lick's tap): warm damped modes with subtle air. */
function tick(sr: number, r: Rand, modes: readonly number[], tau: number): Float32Array {
	const x = new Float32Array(Math.round((tau * 8 + 0.004) * sr));
	collide(x, 0, sr, modes.map((f, i) => ({ f: Math.min(2800, f * 0.72) * (0.94 + 0.12 * r()), tau: tau * (0.85 + 0.3 * r()), a: 1 / (1 + i) })), 0.00055, 0.28, r, 1);
	grit(x, 0, sr, 0.0008, 800, 3200, 0.16 * peakOf(x), r);
	return fadeOut(x, sr);
}
/** The short whines: gentle, breathy vocal contours harmonized softly to F Major / Lydian so they blend with the piano. */
type Whine = 'chirp' | 'happy' | 'sleepy' | 'whimper';
export function whineOf(sr: number, r: Rand, kind: Whine): Float32Array {
	const f = 0.98 + 0.04 * r();
	const d = 0.92 + 0.16 * r();
	const F = (t: number, a: number, b: number): { f: Knots; bw: number; g: number }[] => [
		{ f: [[0, a], [t, b]], bw: 420, g: 1 },
		{ f: [[0, 1850 * f]], bw: 560, g: 0.35 },
	];
	switch (kind) {
		case 'chirp': {
			// Curious warm rise along A4 -> D5 -> C5 (Fmaj9)
			const T = 0.24 * d;
			return throat(sr, r, { dur: T, f0: [[0, midiToFreq(69) * f], [T * 0.6, midiToFreq(74) * f], [T, midiToFreq(72) * f]], amp: [[0, 0], [0.035, 0.85], [T * 0.55, 1], [T, 0]], air: [[0, 0.55], [T * 0.4, 0.35], [T, 0.5]], formants: F(T, 850, 1150), jitter: 0.008, rough: 0, tilt: 2.1 });
		}
		case 'happy': {
			// Gentle affectionate bounce on C5 -> E5 -> D5
			const T = 0.14 * d;
			return throat(sr, r, { dur: T, f0: [[0, midiToFreq(72) * f], [T * 0.6, midiToFreq(76) * f], [T, midiToFreq(74) * f]], amp: [[0, 0], [0.024, 1], [T, 0]], air: [[0, 0.45], [T, 0.5]], formants: F(T, 950, 1100), jitter: 0.008, rough: 0, tilt: 2.2 });
		}
		case 'sleepy': {
			// Warm low breathy sigh on F4 -> D4
			const T = 0.42 * d;
			return throat(sr, r, { dur: T, f0: [[0, midiToFreq(65) * f], [T, midiToFreq(62) * f]], amp: [[0, 0], [0.09, 1], [T * 0.6, 0.7], [T, 0]], air: [[0, 0.72], [T, 0.82]], formants: [{ f: [[0, 600]], bw: 320, g: 1 }, { f: [[0, 1350]], bw: 520, g: 0.32 }], jitter: 0.014, rough: 0.1, tilt: 1.9 });
		}
		case 'whimper': {
			// Soft gentle sigh on A4 -> C5 -> G4
			const T = (0.18 + 0.08 * r()) * d;
			return throat(sr, r, { dur: T, f0: [[0, midiToFreq(69) * f], [T * 0.45, midiToFreq(72) * f], [T, midiToFreq(67) * f]], amp: [[0, 0], [0.035, 1], [T * 0.6, 0.6], [T, 0]], air: [[0, 0.52], [T, 0.6]], formants: F(T, 900, 820), jitter: 0.012, rough: 0, tilt: 2.2 });
		}
	}
}
/** A huff: out hard through the nose (ears up, a start), a small push of the chest under it. `sharp`, shorter and brighter. */
function huffOf(sr: number, r: Rand, sharp: boolean): Float32Array {
	const T = (sharp ? 0.05 : 0.08) * (0.9 + 0.2 * r());
	const out = new Float32Array(Math.round((T + 0.05) * sr));
	put(out, hiss(sr, r, T, [[0, 0], [0.005, 1], [T * 0.4, 0.45], [T, 0]], [[0, sharp ? 5500 : 4200], [T, 2000]], sharp ? 700 : 450), 0, 1, sr);
	const chest = new Float32Array(Math.round(0.05 * sr));
	collide(chest, 0, sr, [{ f: 140 * (0.9 + 0.2 * r()), tau: 0.01, a: 1 }, { f: 320, tau: 0.006, a: 0.4 }], 0.004, 0.3, r, 1);
	put(out, chest, 0.002, 0.35, sr);
	return out;
}
/** A fox's bark is a short hoarse "wow": a single soft one, after a little huff. `high`, a startled yip. */
export function yipOf(sr: number, r: Rand, high: boolean): Float32Array {
	const f = (high ? 1.7 : 1) * (0.9 + 0.2 * r());
	const T = (high ? 0.1 : 0.16) * (0.9 + 0.2 * r());
	const out = new Float32Array(Math.round((T + 0.08) * sr));
	put(out, huffOf(sr, r, true), 0, 0.35, sr);
	const voice = throat(sr, r, {
		dur: T,
		f0: [[0, 480 * f], [T * 0.3, 680 * f], [T, 430 * f]],
		amp: [[0, 0], [0.012, 1], [T * 0.55, 0.7], [T, 0]],
		air: [[0, 0.5], [T, 0.45]],
		formants: [
			{ f: [[0, 800], [T * 0.3, 1150], [T, 700]], bw: 320, g: 1 },
			{ f: [[0, 1900]], bw: 420, g: 0.7 },
			{ f: [[0, 3300]], bw: 600, g: 0.4 },
		],
		jitter: 0.035,
		rough: high ? 0.2 : 0.6,
		tilt: 1.1,
	});
	put(out, voice, 0.03, 1, sr);
	return out;
}
/**
 * A growl (foxacts.ts `GROWL`, at a night visitor): low and quiet, a threat meant for one close by, made to what red
 * foxes' growls measure (scripts/fox-voice-reference.json; Newton-Fisher et al. 1993, Bioacoustics 5: 1-31: 1.17 s, the
 * lowest band 120 Hz, the loudest 190 Hz, its energy under 375 Hz; Gogoleva et al. 2008: 180..200 Hz, pulsed 22..35
 * times a second). A rough low voice through a nearly shut mouth (the tract's first resonance low, the higher ones
 * faint), breath under it, and its loudness beaten into pulses (the "churr"), each a little different; it swells in and
 * dies away on the pose's ease. `scripts/fox-voice-check.ts` holds it to the range.
 */
export function growlOf(sr: number, r: Rand): Float32Array {
	const T = GROWL.dur - 0.05;
	const f = 0.92 + 0.16 * r();
	const v = throat(sr, r, {
		dur: T,
		f0: [[0, 135 * f], [0.18, 165 * f], [T * 0.7, 150 * f], [T, 125 * f]],
		amp: [[0, 0], [GROWL.ease, 1], [T - GROWL.ease, 0.85], [T, 0]],
		air: [[0, 0.45], [T, 0.55]],
		formants: [
			{ f: [[0, 260], [T, 230]], bw: 200, g: 1 },
			{ f: [[0, 650]], bw: 320, g: 0.35 },
			{ f: [[0, 1500]], bw: 600, g: 0.12 },
		],
		jitter: 0.06,
		rough: 0.45,
		tilt: 1.9,
	});
	const rate = 27 * (0.9 + 0.2 * r());
	let ph = 0;
	let depth = 0.8;
	for (let i = 0; i < v.length; i++) {
		ph += (rate * (0.97 + 0.06 * Math.sin(i / sr * 5.1))) / sr;
		if (ph >= 1) {
			ph -= 1;
			depth = 0.7 + 0.25 * r();
		}
		v[i] *= 1 - depth + depth * (0.5 - 0.5 * Math.cos(TAU * ph)) ** 1.4;
	}
	const out = new Float32Array(Math.round((T + 0.05) * sr));
	put(out, v, 0.02, 1, sr);
	return out;
}
/**
 * The alarm bark (foxacts.ts `BARK`): one harsh "wow", loud for a fox, as its jaw drops; made to what real ones
 * measure (scripts/fox-voice-reference.json: three CC0 and public-domain recordings of red foxes barking, each bark's
 * pitch 1.0..1.17 kHz and its loudest band there too, 0.17..0.57 s; Newton-Fisher et al. 1993: the lowest band 0.95 kHz,
 * the loudest 1.02 kHz). A strained voice rising a little and falling, harsh as theirs is (much breath, the periods
 * uneven and every other one low: the noisy band over 1..2 kHz a real bark's spectrogram shows) through an open
 * mouth, a push of breath at its start.
 */
export function barkOf(sr: number, r: Rand): Float32Array {
	const f = 0.93 + 0.14 * r();
	const T = (0.2 + 0.06 * r()) * (BARK.open / 0.16);
	const out = new Float32Array(Math.round((T + 0.06) * sr));
	put(out, huffOf(sr, r, true), 0, 0.3, sr);
	const v = throat(sr, r, {
		dur: T,
		f0: [[0, 920 * f], [T * 0.25, 1120 * f], [T * 0.7, 1060 * f], [T, 880 * f]],
		amp: [[0, 0], [0.012, 1], [T * 0.5, 0.8], [T, 0]],
		air: [[0, 0.6], [T, 0.7]],
		formants: [
			{ f: [[0, 1100], [T * 0.3, 1250], [T, 1050]], bw: 520, g: 1 },
			{ f: [[0, 1900]], bw: 650, g: 0.5 },
			{ f: [[0, 3200]], bw: 800, g: 0.15 },
		],
		jitter: 0.09,
		rough: 0.75,
		tilt: 1.5,
	});
	put(out, v, 0.015, 1, sr);
	return out;
}
/**
 * A yawn on its pose's clock (`YAWN`): in through the mouth as the jaw drops; a breathy open-mouthed whine rising
 * while it is wide; mostly, as it closes, a squeak up and away (else a falling sigh); the teeth meeting as it shuts;
 * a lick of the lips.
 */
function yawnOf(sr: number, r: Rand): Float32Array {
	const out = new Float32Array(Math.round((YAWN.lick + 0.3) * sr));
	const opens = YAWN.open + YAWN.ease;
	const closing = YAWN.shut - YAWN.ease;
	put(out, hiss(sr, r, opens + 0.05, [[0, 0], [opens * 0.6, 1], [opens * 0.85, 0.8], [opens + 0.05, 0]], [[0, 1300], [opens, 2600]], 300), YAWN.open * (0.8 + 0.3 * r()), 0.22, sr);
	const f = 0.85 + 0.3 * r();
	const squeak = r() < 0.75;
	const voiced = r() < 0.88;
	const T0 = opens - 0.08 + 0.06 * r();
	// Times inside the voice, from T0: the closing starts at c, the jaw is shut at e.
	const c = closing - T0;
	const e = YAWN.shut - T0;
	const voice = throat(sr, r, {
		dur: e + 0.03,
		f0: squeak ? [[0, 380 * f], [c * 0.5, 640 * f], [c, 900 * f], [c + 0.05, 1650 * f * (0.9 + 0.2 * r())], [c + 0.2, 1300 * f], [e, 950 * f]] : [[0, 420 * f], [c * 0.55, 700 * f], [c, 760 * f], [e, 430 * f]],
		amp: [[0, 0], [c * 0.3, 0.6], [c * 0.65, 1], [c, 0.95], [c + 0.07, squeak ? 1 : 0.8], [e - 0.08, 0.35], [e, 0]],
		air: voiced ? [[0, 0.92], [c * 0.55, 0.6], [c, 0.45], [c + 0.05, squeak ? 0.2 : 0.6], [e, 0.5]] : [[0, 0.95]],
		formants: [
			{ f: [[0, 1000], [c * 0.5, 1350], [c, 1300], [e, 750]], bw: 350, g: 1 },
			{ f: [[0, 2500], [e, 2200]], bw: 450, g: 0.6 },
			{ f: [[0, 4300]], bw: 700, g: 0.3 },
		],
		jitter: 0.012,
		rough: 0,
		tilt: 1.6,
	});
	put(out, voice, T0, 1, sr);
	// The teeth meet as the jaw shuts; the tongue over the lips.
	if (r() < 0.8) put(out, tick(sr, r, [2300, 3500, 5200], 0.002), YAWN.shut + 0.02 + 0.03 * r(), 0.25, sr);
	const licks = r() < 0.85 ? 1 + Math.floor(r() * 2.5) : 0;
	for (let i = 0; i < licks; i++) {
		const x = hiss(sr, r, 0.012, [[0, 0], [0.002, 1], [0.012, 0]], [[0, 5000]], 1200);
		put(x, tick(sr, r, [900, 1700], 0.0025), 0, 0.6, sr);
		put(out, x, YAWN.lick - 0.05 + i * (0.05 + 0.03 * r()) + 0.02 * r(), 0.14 * (1 - 0.3 * i), sr);
	}
	return fadeOut(out, sr);
}
/** Nosing the ground for `dur` seconds: a burst of two to four quick sniffs at each dip of the nose (`SNIFF`), now and then a little puff out. */
function sniffOf(sr: number, r: Rand, dur: number): Float32Array {
	const out = new Float32Array(Math.round((dur + 0.2) * sr));
	for (let n = 0; ; n++) {
		const dip = ((3 * Math.PI) / 2 + TAU * n) / SNIFF.bob;
		if (dip > dur - SNIFF.ease) break;
		if (dip < SNIFF.ease || r() < 0.2) continue;
		const count = 2 + (r() < 0.55 ? 1 : 0) + (r() < 0.2 ? 1 : 0);
		const gap = 0.07 + 0.03 * r();
		let t = dip - (gap * (count - 1)) / 2 - 0.03 * r();
		const loud = 0.6 + 0.4 * r();
		for (let i = 0; i < count; i++) {
			const T = 0.05 * (0.8 + 0.4 * r());
			const x = hiss(sr, r, T, [[0, 0], [0.009, 1], [T * 0.5, 0.55], [T, 0]], [[0, 6500]], 1800);
			put(x, hiss(sr, r, T, [[0, 0], [0.01, 1], [T, 0]], [[0, 1400]], 350), 0, 0.3 * peakOf(x), sr);
			put(out, x, t, loud * (0.75 + 0.25 * r()), sr);
			t += gap * (0.85 + 0.3 * r());
		}
		if (r() < 0.3) put(out, hiss(sr, r, 0.06, [[0, 0], [0.008, 1], [0.06, 0]], [[0, 2200]], 350), t + 0.02, 0.35, sr);
	}
	return out;
}
/**
 * A breath asleep, `dur` seconds from the chest's lowest: in through the nose while it rises (the first half), out
 * a little louder, quicker to start and slow to die. A sigh: the out-breath longer and fuller, a low breathy voice in
 * it. `whimpers`: a dream's tiny whines in the out-breath.
 */
function breathOf(sr: number, r: Rand, dur: number, sigh: boolean, whimpers: number): Float32Array {
	const h = dur / 2;
	const out = new Float32Array(Math.round((dur + 0.6) * sr));
	const In = h * 0.85;
	put(out, hiss(sr, r, In, [[0, 0], [In * 0.5, 1], [In, 0]], [[0, 700], [In * 0.6, 1000]], 140), 0.08 * h, 0.35 * (0.85 + 0.3 * r()), sr);
	const ex = sigh ? h * 1.15 : h * 0.85;
	put(out, hiss(sr, r, ex, [[0, 0], [0.12, 1], [ex * 0.5, 0.5], [ex, 0]], [[0, sigh ? 1100 : 800], [ex, 450]], 110), h + 0.02, (sigh ? 0.8 : 0.5) * (0.85 + 0.3 * r()), sr);
	if (sigh) {
		const T = 0.55;
		const v = throat(sr, r, { dur: T, f0: [[0, 280], [T, 205]], amp: [[0, 0], [0.1, 1], [T, 0]], air: [[0, 0.85]], formants: [{ f: [[0, 700]], bw: 300, g: 1 }, { f: [[0, 1800]], bw: 500, g: 0.4 }], jitter: 0.025, rough: 0.2, tilt: 1.5 });
		put(out, v, h + 0.05, 0.22, sr);
	}
	for (let i = 0; i < whimpers; i++) put(out, whineOf(sr, r, 'whimper'), h + 0.25 + i * (0.28 + 0.1 * r()), 0.3 * (1 - 0.25 * i), sr);
	return out;
}
/**
 * A shake on its pose's clock (`SHAKE`, `dur` seconds): the coat rattling as it swings, strongest midway; a slap of
 * fur and the ears' flap at each turn of the swing; `wet` (0..1), water flung off at each turn, falling as fine
 * spatter a moment later.
 */
function shakeOf(sr: number, r: Rand, dur: number, wet: number): Float32Array {
	const out = new Float32Array(Math.round((dur + 0.4) * sr));
	const n = Math.round(dur * sr);
	const k = (t: number) => (t > 0 && t < dur ? Math.sin((Math.PI * t) / dur) ** 0.6 : 0);
	const coat = new Float32Array(n);
	for (let i = 0; i < n; i++) {
		const t = i / sr;
		coat[i] = (r() * 2 - 1) * k(t) * (0.3 + 0.7 * Math.abs(Math.cos(SHAKE.swing * t)));
	}
	put(out, biquad(biquad(coat, 'hp', 350, 0.6, sr), 'lp', 5000, 0.6, sr), 0, 0.45, sr);
	for (let m = 0; ; m++) {
		const at = (Math.PI / 2 + Math.PI * m) / SHAKE.swing;
		if (at >= dur) break;
		const kk = k(at);
		const slap = hiss(sr, r, 0.03, [[0, 0], [0.004, 1], [0.03, 0]], [[0, 3500]], 250);
		put(out, slap, at - 0.004, kk * (0.7 + 0.3 * r()), sr);
		if (r() < 0.8) {
			const ear = new Float32Array(Math.round(0.05 * sr));
			collide(ear, 0, sr, [{ f: 160 * (0.85 + 0.3 * r()), tau: 0.012, a: 1 }, { f: 420 * (0.85 + 0.3 * r()), tau: 0.006, a: 0.5 }], 0.002, 0.3, r, 1);
			grit(ear, 0, sr, 0.002, 900, 5000, 0.5 * peakOf(ear), r);
			put(out, ear, at + 0.01 * r(), 0.45 * kk, sr);
		}
		if (wet > 0.05) {
			put(out, hiss(sr, r, 0.05, [[0, 0], [0.004, 1], [0.05, 0]], [[0, 8000]], 2000), at, 0.3 * wet * kk, sr);
			const drops = Math.round(wet * kk * (3 + 5 * r()));
			for (let d = 0; d < drops; d++) {
				const x = new Float32Array(Math.round(0.02 * sr));
				grit(x, 0, sr, 0.0006 + 0.0014 * r(), 2500, 9000, 1, r);
				put(out, x, at + 0.03 + 0.27 * r(), wet * (0.08 + 0.17 * r()), sr);
			}
		}
	}
	return fadeOut(out, sr);
}
/** A shiver (`SHIVER`, `dur` seconds): the coat trembling, faint. */
function shiverOf(sr: number, r: Rand, dur: number): Float32Array {
	const n = Math.round(dur * sr);
	const x = new Float32Array(n);
	for (let i = 0; i < n; i++) {
		const t = i / sr;
		const k = clamp(t / SHIVER.ease) * clamp((dur - t) / SHIVER.ease);
		x[i] = (r() * 2 - 1) * k * (0.2 + 0.8 * Math.abs(Math.cos(SHIVER.swing * t)));
	}
	return fadeOut(biquad(biquad(x, 'hp', 600, 0.6, sr), 'lp', 5000, 0.6, sr), sr);
}

// ---------------------------------------------------------------------------------------------------------------
// The firebox's gas burner, lit as a gas stove's is: the gas opens, the spark module ticks until it takes, and it
// catches with a soft whumph that settles into the fire's own bed. The ticks and the catch are recorded
// (static/sound/igniter.wav); the gas is made here.

/**
 * The layout of static/sound/igniter.wav (cut by scripts/igniter-bank.ts from one CC0 recording of a gas stove lit,
 * named in static/sound/LICENSE.txt): mono; `clicks` spark snaps, each in its own `slot` seconds from 0 with its crack
 * `pre` into it; then from `catchAt`, `catchLen` seconds of the gas taking, from 0.03 s after the recording's last
 * tick. Snaps and catch keep their recorded levels.
 */
export const IGNITER_BANK = { clicks: 6, slot: 0.04, pre: 0.001, catchAt: 0.24, catchLen: 0.7 } as const;
/** The bank decoded at the context's rate: the snaps, the catch, and the loudest half millisecond of a snap (RMS). */
type IgniterBank = { clicks: Float32Array[]; catch: Float32Array; clickRms: number };
/**
 * The gas under the ticks, dB: its RMS this far under a snap's loudest half millisecond. Recordings of stoves measure
 * 32 to 53 (scripts/igniter-reference.json `hissUnderDb`): the gas is faint, the snaps stand far out of it.
 */
const GAS_UNDER = 45;

async function bankOf(ctx: BaseAudioContext, bytes: ArrayBuffer): Promise<IgniterBank> {
	const b = await ctx.decodeAudioData(bytes);
	const B = IGNITER_BANK;
	if (b.duration < B.catchAt + B.catchLen - 0.005) throw new Error(`static/sound/igniter.wav: ${b.duration.toFixed(3)} s, shorter than IGNITER_BANK's ${B.catchAt + B.catchLen} s`);
	const x = b.getChannelData(0);
	const sr = b.sampleRate;
	const cut = (a: number, d: number) => x.slice(Math.round(a * sr), Math.min(x.length, Math.round((a + d) * sr)));
	const clicks = Array.from({ length: B.clicks }, (_, k) => cut(k * B.slot, B.slot));
	const h = Math.max(1, Math.round(0.0005 * sr));
	let clickRms = 0;
	for (const c of clicks)
		for (let i = 0; i + h <= c.length; i += h) {
			let s = 0;
			for (let j = i; j < i + h; j++) s += c[j] ** 2;
			clickRms = Math.max(clickRms, Math.sqrt(s / h));
		}
	return { clicks, catch: cut(B.catchAt, B.catchLen), clickRms };
}

/** Adds `x` times `gain` into `out` from second `at`. */
function addAt(out: Float32Array, x: Float32Array, at: number, gain: number, sr: number) {
	const o = Math.round(at * sr);
	const n = Math.min(x.length, out.length - o);
	for (let i = Math.max(0, -o); i < n; i++) out[o + i] += x[i] * gain;
}

/**
 * A lighting (behave.ts `Igniter`), seconds from the gas opening: the gas, a faint high hiss `GAS_UNDER` dB under the
 * snaps; on each of `ticks` a recorded snap of the spark (the bank's in turn from a random one, each a little louder or
 * softer, as one spark is to the next); at `at` (0.03 s after the last tick) the recorded catch.
 */
function igniterOf(sr: number, r: Rand, bank: IgniterBank, ticks: readonly number[], at: number): Float32Array {
	const B = IGNITER_BANK;
	const out = new Float32Array(Math.round((at + B.catchLen + 0.05) * sr));
	// The gas: a broad high hiss, up in a tenth of a second, steady, swallowed as it catches.
	const gas = hiss(sr, r, at + 0.3, [[0, 0], [0.12, 1], [at, 1], [at + 0.3, 0]], [[0, 11000]], 1800);
	let s = 0;
	const a = Math.round(0.15 * sr);
	const z = Math.max(a + 1, Math.round(at * sr));
	for (let i = a; i < z; i++) s += gas[i] ** 2;
	addAt(out, gas, 0, (bank.clickRms * 10 ** (-GAS_UNDER / 20)) / (Math.sqrt(s / (z - a)) || 1), sr);
	const first = Math.floor(r() * bank.clicks.length);
	ticks.forEach((t, i) => addAt(out, bank.clicks[(first + i) % bank.clicks.length], t - B.pre, 0.85 + 0.3 * r(), sr));
	addAt(out, bank.catch, at, 1, sr);
	return fadeOut(out, sr);
}

// ---------------------------------------------------------------------------------------------------------------
// The thorn scene: the fox's yelp and whimper are recorded (static/sound/thorn.wav); the thorn landing, the bandage
// and the licks are made here.

/**
 * The layout of static/sound/thorn.wav (cut by scripts/thorn-bank.ts from two CC0 recordings of red foxes, named in
 * static/sound/thorn-LICENSE.txt): mono; the yelp from `yelp.at` for `yelp.len` seconds, the whimper likewise, each
 * from just before its onset, faded out at its end.
 */
export const THORN_BANK = { yelp: { at: 0, len: 0.5 }, whimper: { at: 0.5, len: 1.3 } } as const;
type ThornBank = { yelp: Float32Array; whimper: Float32Array };

async function thornBankOf(ctx: BaseAudioContext, bytes: ArrayBuffer): Promise<ThornBank> {
	const b = await ctx.decodeAudioData(bytes);
	const B = THORN_BANK;
	if (b.duration < B.whimper.at + B.whimper.len - 0.005) throw new Error(`static/sound/thorn.wav: ${b.duration.toFixed(3)} s, shorter than THORN_BANK's ${B.whimper.at + B.whimper.len} s`);
	const x = b.getChannelData(0);
	const cut = (c: { at: number; len: number }) => x.slice(Math.round(c.at * b.sampleRate), Math.round((c.at + c.len) * b.sampleRate));
	return { yelp: cut(B.yelp), whimper: cut(B.whimper) };
}

/**
 * The layout of static/sound/squirrel.wav (cut by scripts/squirrel-bank.ts from two CC0 recordings, named in
 * static/sound/squirrel-LICENSE.txt): mono; a red squirrel's rattle (`scold`, a stretch of it: each burst of a scold
 * is a piece of it), a few of its chucks (`chatter`), a hazelnut's shell cracked and the bits crunched (`crack`).
 */
export const SQUIRREL_BANK = { scold: { at: 0, len: 1.6 }, chatter: { at: 1.6, len: 0.9 }, crack: { at: 2.5, len: 1.45 } } as const;
type SquirrelBank = Record<keyof typeof SQUIRREL_BANK, Float32Array>;

async function squirrelBankOf(ctx: BaseAudioContext, bytes: ArrayBuffer): Promise<SquirrelBank> {
	const b = await ctx.decodeAudioData(bytes);
	const B = SQUIRREL_BANK;
	if (b.duration < B.crack.at + B.crack.len - 0.005) throw new Error(`static/sound/squirrel.wav: ${b.duration.toFixed(3)} s, shorter than SQUIRREL_BANK's ${B.crack.at + B.crack.len} s`);
	const x = b.getChannelData(0);
	const cut = (c: { at: number; len: number }) => x.slice(Math.round(c.at * b.sampleRate), Math.round((c.at + c.len) * b.sampleRate));
	return { scold: cut(B.scold), chatter: cut(B.chatter), crack: cut(B.crack) };
}

/** A piece `len` seconds long of `x` from `from` (s), faded in and out over `fade`. */
function pieceOf(x: Float32Array, sr: number, from: number, len: number, fade: number): Float32Array {
	const a = Math.round(from * sr);
	const n = Math.min(Math.round(len * sr), x.length - a);
	const f = Math.max(1, Math.round(fade * sr));
	const y = x.slice(a, a + n);
	for (let i = 0; i < f && i < n; i++) {
		y[i] *= i / f;
		y[n - 1 - i] *= i / f;
	}
	return y;
}

/** The thorn landing: a tiny warm wooden-glass chime harmonized to F Lydian (E5 / A5), with a soft micro-bounce. */
function tinkOf(sr: number, r: Rand): Float32Array {
	const x = new Float32Array(Math.round(0.11 * sr));
	const f0 = midiToFreq(76) * (0.98 + 0.04 * r()); // E5
	const f1 = midiToFreq(81) * (0.98 + 0.04 * r()); // A5
	for (const [at, g] of [[0, 1], [0.038 + 0.014 * r(), 0.28]]) {
		const o = Math.round(at * sr);
		const atk = Math.max(1, Math.round(0.002 * sr));
		for (let i = 0; o + i < x.length; i++) {
			const u = i / sr;
			const env = (i < atk ? i / atk : 1) * Math.exp(-u / 0.016);
			x[o + i] += g * env * (Math.sin(TAU * f0 * u) + 0.32 * Math.sin(TAU * f1 * u) * Math.exp(-u / 0.008));
		}
	}
	return fadeOut(x, sr);
}

/** A key's sounds: presses (soft and hard) and releases, variants of each. */
type KeySet ={ press: AudioBuffer[]; hard: AudioBuffer[]; release: AudioBuffer[] };
type Board = { letters: KeySet[]; space: KeySet; enter: KeySet; back: KeySet; bumps: AudioBuffer[] };

async function makeBoard(ctx: BaseAudioContext, r: Rand, yieldNow: () => Promise<void>): Promise<Board> {
	const sr = ctx.sampleRate;
	// One scale for every buffer (the board's own balance between keys stays as modelled): a medium letter's press peaks near 1.
	let scale = 0;
	const mono = (x: Float32Array) => {
		if (!scale) scale = 0.9 / (peakOf(x) || 1);
		const b = ctx.createBuffer(1, x.length, sr);
		b.getChannelData(0).set(scaleTo(x, scale));
		return b;
	};
	const set = (cap: Keycap, row: number, u: number, n: number): KeySet => ({
		press: Array.from({ length: n }, () => mono(pressOf(cap, row, u, 0.25 * r(), sr, r))),
		hard: Array.from({ length: n }, () => mono(pressOf(cap, row, u, 0.6 + 0.4 * r(), sr, r))),
		release: Array.from({ length: n }, () => mono(releaseOf(cap, row, u, sr, r))),
	});
	const letters: KeySet[] = [];
	for (const [i, l] of LETTERS.entries()) {
		letters.push(set('alpha', l.row, l.u, 2));
		if (i % 8 === 7) await yieldNow();
	}
	const space = set('space', 3, 0, 4);
	const enter = set('enter', 1, 1.2, 3);
	await yieldNow();
	const back = set('back', 0, 1.3, 3);
	const bumps = Array.from({ length: 8 }, () => mono(bumpOf(sr, r)));
	return { letters, space, enter, back, bumps };
}

/**
 * Which key each landing is: the robot's hands land, the typist (this) says what they hit. Letters by English
 * frequency on the landing hand's side; a space after the word's few letters, at the first little pause (or after
 * nine without one); now and then a slip and one or two Backspaces with the right hand; a landing with no hand is
 * the line's Enter. A new burst after a pause starts a word.
 */
class Typist {
	private last = -1e9;
	private sinceSpace = 0;
	private backs = 0;
	private prev = -1;
	constructor(private readonly r: Rand) {}
	next(hand: 0 | 1 | undefined, t: number): { cap: Keycap; letter: number } {
		const gap = t - this.last;
		this.last = t;
		if (hand === undefined) {
			this.sinceSpace = 0;
			this.backs = 0;
			return { cap: 'enter', letter: -1 };
		}
		if (gap > 0.6) {
			this.sinceSpace = 0;
			this.backs = 0;
		} else if (this.backs > 0 && hand === 1) {
			this.backs--;
			return { cap: 'back', letter: -1 };
		} else if (this.sinceSpace >= 3 && (gap > 0.11 || this.sinceSpace >= 9)) {
			this.sinceSpace = 0;
			return { cap: 'space', letter: -1 };
		} else if (hand === 1 && this.sinceSpace >= 2 && this.r() < 0.025) {
			this.backs = this.r() < 0.4 ? 1 : 0;
			return { cap: 'back', letter: -1 };
		}
		this.sinceSpace++;
		let total = 0;
		for (const [i, l] of LETTERS.entries()) if (l.hand === hand && i !== this.prev) total += l.w;
		let pick = this.r() * total;
		let letter = 0;
		for (const [i, l] of LETTERS.entries()) {
			if (l.hand !== hand || i === this.prev) continue;
			letter = i;
			pick -= l.w;
			if (pick <= 0) break;
		}
		this.prev = letter;
		return { cap: 'alpha', letter };
	}
}

type Bufs = {
	/** White noise to cut one-shots from. */
	noise: AudioBuffer;
	board: Board;
	wind: AudioBuffer;
	rustle: AudioBuffer;
	grass: AudioBuffer;
	breath: AudioBuffer;
	hiss: AudioBuffer;
	rainFar: AudioBuffer;
	rainNear: AudioBuffer;
	patter: AudioBuffer;
	flutter: AudioBuffer;
	roll: AudioBuffer;
	room: AudioBuffer;
	crickets: AudioBuffer;
	tinRoof: AudioBuffer;
	spinner: AudioBuffer;
	loonWail: AudioBuffer[];
	loonTremolo: AudioBuffer;
	owlHoot: AudioBuffer[];
	sparrow: AudioBuffer[];
};

/** Every buffer, made a few at a time with a yield between, so the page keeps its frames. */
async function makeBufs(ctx: BaseAudioContext, r: Rand, yieldNow: () => Promise<void>): Promise<Bufs> {
	const sr = ctx.sampleRate;
	const S = (s: number) => Math.floor(sr * s);
	const mono = (x: Float32Array) => {
		const b = ctx.createBuffer(1, x.length, sr);
		b.getChannelData(0).set(x);
		return b;
	};
	const stereo = (l: Float32Array, rr: Float32Array) => {
		const b = ctx.createBuffer(2, l.length, sr);
		b.getChannelData(0).set(l);
		b.getChannelData(1).set(rr);
		return b;
	};
	const loop2 = (seconds: number, make: (n: number, ch: number) => Float32Array) => {
		const n = S(seconds);
		const fade = S(0.4);
		return stereo(seamless(make(n + fade, 0), n, fade), seamless(make(n + fade, 1), n, fade));
	};

	const noise = mono(toRms(pink(S(6), r), 0.32));
	// Air: brown noise with some pink in it; the bands' low-passes shape it live.
	const wind = loop2(11, (n) => {
		const b = brown(n, r);
		const p = pink(n, r);
		for (let i = 0; i < n; i++) b[i] = b[i] * 0.8 + p[i] * 0.35;
		return toRms(b, 0.25);
	});
	await yieldNow();
	// The canopy: leaves brushing leaves, many tiny grains, nothing tonal.
	const rustle = loop2(9, (n, ch) => toRms(biquad(biquad(grains(n, sr, r, 260, [0.002, 0.01], ch, 3), 'hp', 500, 0.6, sr), 'lp', 5000, 0.6, sr), 0.2));
	await yieldNow();
	// Grass blades at the listener's feet: finer, higher.
	const grass = loop2(7, (n, ch) => {
		const x = grains(n, sr, r, 500, [0.0006, 0.003], ch, 2.5);
		const h = pink(n, r);
		for (let i = 0; i < n; i++) x[i] += h[i] * 0.3;
		return toRms(biquad(biquad(x, 'hp', 1800, 0.6, sr), 'lp', 8000, 0.6, sr), 0.18);
	});
	await yieldNow();
	// Fire: a low breath that rises and falls slowly, and a soft rush of hot air.
	const breath = loop2(8, (n) => {
		const b = biquad(brown(n, r), 'lp', 380, 0.6, sr);
		const m = wobble(n, sr, 2.2, r);
		const m2 = wobble(n, sr, 0.4, r);
		for (let i = 0; i < n; i++) b[i] *= 0.45 + 0.35 * m[i] + 0.2 * m2[i];
		return toRms(b, 0.25);
	});
	const hiss = loop2(6, (n) => toRms(biquad(biquad(pink(n, r), 'hp', 900, 0.6, sr), 'lp', 5000, 0.6, sr), 0.2));
	await yieldNow();

	// Rain far off: pink air with a dense field of tiny grains in it, no grain ever big enough to stand out. The live
	// low-pass sets how bright it is (rain at a distance rolls off above a few kHz).
	const rainFar = loop2(13, (n, ch) => {
		const x = grains(n, sr, r, 3200, [0.0003, 0.0015], ch, 1.6);
		const p = pink(n, r);
		for (let i = 0; i < n; i++) x[i] = x[i] * 0.55 + p[i] * 0.9;
		return toRms(biquad(x, 'hp', 220, 0.6, sr), 0.2);
	});
	await yieldNow();
	// Rain near: a fine spatter on the slabs at the listener's feet.
	const rainNear = loop2(11, (n, ch) => toRms(biquad(biquad(grains(n, sr, r, 900, [0.0002, 0.001], ch, 2), 'hp', 1400, 0.6, sr), 'lp', 7000, 0.6, sr), 0.2));
	await yieldNow();
	// Rain in the canopy: softer, rounder taps on leaves.
	const patter = loop2(9, (n, ch) => toRms(biquad(biquad(grains(n, sr, r, 1100, [0.0008, 0.003], ch, 2), 'hp', 700, 0.6, sr), 'lp', 4500, 0.6, sr), 0.2));
	await yieldNow();
	// Wing beats: a burst of soft flaps, slowing as the bird climbs away.
	const flutter = (() => {
		const x = new Float32Array(S(1.4));
		const w = white(x.length, r);
		let t = 0;
		while (t < 1.25) {
			const at = S(t);
			const a = Math.exp(-t / 0.5) * (0.6 + 0.4 * r());
			for (let i = 0; i < S(0.05) && at + i < x.length; i++) {
				const u = i / sr;
				x[at + i] += a * w[at + i] * Math.min(1, u / 0.006) * Math.exp(-u / 0.012);
			}
			t += 1 / (16 - 6 * (t / 1.3)) + r() * 0.006;
		}
		biquad(x, 'hp', 250, 0.6, sr);
		biquad(x, 'lp', 2200, 0.6, sr);
		return mono(toPeak(x, 1));
	})();
	// Thunder's roll: long dark noise, the two ears apart (wide, not phasey). Each stroke shapes its own from it.
	const roll = loop2(16, (n) => {
		const b = brown(n, r);
		const p = pink(n, r);
		for (let i = 0; i < n; i++) b[i] = b[i] * 0.85 + p[i] * 0.4;
		return toRms(b, 0.25);
	});
	await yieldNow();

	// The place's reverb, as the home view's head hears a source where the robot stands (space.ts; the numbers are
	// that geometry's, the head fixed on the page): early reflections off the cabinets, the flank pipe and the
	// machine's iron faces from 11 to 23 ms, each from its own side (the far ear later and duller), the great tree's
	// trunk, then the treeline all round from 50 to 145 ms, scattered by leaves; then a dark diffuse tail (0.6 s below
	// 700 Hz, half that above), the two ears alike in its lows as a diffuse field is (space.ts `Bed`).
	const room = (() => {
		const n = S(0.6);
		const L = new Float32Array(n);
		const R = new Float32Array(n);
		/** [ms after the direct sound, lateral sine (-1 left), gain, top Hz, scatter s] */
		const taps: [number, number, number, number, number][] = [
			[11.4, -0.14, 0.46, 6000, 0.0007],
			[11.8, 0.09, 0.39, 5000, 0.0007],
			[17.6, 0.11, 0.5, 7000, 0.0007],
			[18.0, -0.22, 0.5, 7000, 0.0007],
			[21.9, 0.38, 0.25, 3000, 0.002],
			[22.8, 0.03, 0.39, 6000, 0.0009],
			[49.8, -0.54, 0.11, 2500, 0.005],
			[62.5, 0.77, 0.09, 2500, 0.005],
			[76.3, -0.98, 0.08, 2200, 0.006],
			[99.4, 0.96, 0.06, 2200, 0.006],
			[111.9, -0.75, 0.06, 2000, 0.007],
			[130.2, 0.66, 0.05, 2000, 0.007],
			[137.2, -0.31, 0.05, 1800, 0.008],
			[144.0, 0.19, 0.05, 1800, 0.008],
		];
		for (const [ms, lat, g, top, scatter] of taps) {
			const a = biquad(white(S(scatter * 6 + 0.002), r), 'lp', top, 0.6, sr);
			const dull = biquad(Float32Array.from(a), 'lp', 1200, 0.6, sr);
			// The far ear: later by the head's delay (space.ts), and its highs shadowed in proportion.
			const w = Math.abs(lat);
			const itd = Math.round(((0.0875 / 343) * (Math.asin(w) + w)) * sr);
			const at = S(ms / 1000);
			for (let i = 0; i < a.length; i++) {
				const e = g * Math.exp(-i / (sr * scatter));
				const near = a[i] * e;
				const far = ((1 - w) * a[i] + w * dull[i]) * e;
				const [ln, rn] = lat < 0 ? [near, far] : [far, near];
				const [li, ri] = lat < 0 ? [at + i, at + i + itd] : [at + i + itd, at + i];
				if (li < n) L[li] += ln;
				if (ri < n) R[ri] += rn;
			}
		}
		const from = S(0.025);
		const lo = [white(n, r), white(n, r), white(n, r)].map((x) => biquad(biquad(x, 'lp', 700, 0.5, sr), 'lp', 700, 0.5, sr));
		const hi = [white(n, r), white(n, r)].map((x) => biquad(biquad(biquad(x, 'hp', 700, 0.5, sr), 'hp', 700, 0.5, sr), 'lp', 4500, 0.6, sr));
		for (const [c, ch] of [L, R].entries()) {
			for (let i = from; i < n; i++) {
				const t = i / sr - 0.025;
				const env = 0.12 * Math.min(1, t / 0.02);
				// Below 700 Hz mostly one field at both ears (coherence about 0.7), above it the ears apart.
				ch[i] += env * ((0.85 * lo[0][i] + 0.53 * lo[1 + c][i]) * Math.exp(-t / 0.085) - hi[c][i] * Math.exp(-t / 0.045));
			}
		}
		let e = 0;
		for (let i = 0; i < n; i++) e += L[i] * L[i] + R[i] * R[i];
		const k = 1 / Math.sqrt(e / 2 || 1);
		return stereo(scaleTo(L, k), scaleTo(R, k));
	})();

	await yieldNow();
	const board = await makeBoard(ctx, r, yieldNow);

	// ---- Northern Minnesota / Boundary Waters 24-hour acoustic buffers + world-reactive build acoustics ----
	// Uses its own deterministic stream so every core buffer above stays bit-identical.
	const nr = mulberry32(0x6047_4b1d);
	const smoothEdge = (x: Float32Array, fadeInS: number, fadeOutS: number) => {
		const a = Math.min(x.length, Math.round(fadeInS * sr));
		const b = Math.min(x.length, Math.round(fadeOutS * sr));
		for (let i = 0; i < a; i++) x[i] *= 0.5 - 0.5 * Math.cos((Math.PI * i) / Math.max(1, a));
		for (let i = 0; i < b; i++) x[x.length - 1 - i] *= 0.5 - 0.5 * Math.cos((Math.PI * i) / Math.max(1, b));
		return x;
	};
	// Velvety Northwoods twilight crickets (4 s stereo loop): soft pure-sine rhythmic chirps around 3.95-4.25 kHz,
	// low-passed softly so there is zero harsh tinnitus hiss.
	const crickets = loop2(4, (n, ch) => {
		const x = new Float32Array(n);
		const voices = [
			{ f: 3960, rate: 2.75, phase: 0.1, pan: 0.25 },
			{ f: 4110, rate: 3.1, phase: 0.45, pan: 0.78 },
			{ f: 4240, rate: 2.5, phase: 0.72, pan: 0.52 },
		];
		for (const v of voices) {
			const g = ch === 0 ? Math.cos(v.pan * Math.PI * 0.5) : Math.sin(v.pan * Math.PI * 0.5);
			const period = sr / v.rate;
			const start = Math.floor(v.phase * period);
			for (let base = start; base < n; base += Math.floor(period)) {
				// 3-4 soft raised-cosine micro-pulses per chirp
				const pulses = 3 + (nr() < 0.4 ? 1 : 0);
				for (let p = 0; p < pulses; p++) {
					const at = base + Math.floor(p * 0.022 * sr);
					const len = Math.floor(0.015 * sr);
					const freq = v.f * (0.996 + 0.008 * nr());
					for (let i = 0; i < len && at + i < n; i++) {
						const u = i / len;
						const env = Math.sin(Math.PI * u) ** 2;
						x[at + i] += g * env * 0.35 * Math.sin((TAU * freq * i) / sr);
					}
				}
			}
		}
		biquad(x, 'hp', 3400, 0.65, sr);
		biquad(x, 'lp', 4600, 0.6, sr);
		return toRms(x, 0.06);
	});
	// Cozy rain on the corrugated-tin Nest Roof (3 s stereo loop): warm hollow muffled tin patter.
	const tinRoof = loop2(3, (n, ch) => {
		const x = grains(n, sr, nr, 420, [0.0018, 0.0055], ch, 2.2);
		const body = grains(n, sr, nr, 140, [0.006, 0.014], ch, 1.8);
		biquad(biquad(body, 'hp', 240, 0.6, sr), 'lp', 950, 0.65, sr);
		biquad(biquad(x, 'hp', 480, 0.6, sr), 'lp', 2400, 0.6, sr);
		for (let i = 0; i < n; i++) x[i] = x[i] * 0.65 + body[i] * 0.85;
		return toRms(x, 0.14);
	});
	// Cup Spinner breeze whisper (2.5 s mono loop): airy soft tin bearing flutter/shimmer.
	const spinner = (() => {
		const len = S(2.5);
		const fade = S(0.25);
		const x = pink(len + fade, nr);
		biquad(biquad(x, 'hp', 650, 0.6, sr), 'lp', 2200, 0.6, sr);
		for (let i = 0; i < x.length; i++) {
			const t = i / sr;
			// Gentle 3-cup rhythmic breeze modulation
			x[i] *= 0.65 + 0.35 * Math.sin(TAU * 1.2 * t);
		}
		return mono(toRms(seamless(x, len, fade), 0.1));
	})();
	await yieldNow();

	// Distant Common Loon wails (2 variants in F Major / Lydian: F5->C6->A5 and G5->D6->A5)
	const makeLoonWail = (fStart: number, fPeak: number, fEnd: number): AudioBuffer => {
		const dur = 3.1;
		const n = S(dur);
		const x = new Float32Array(n);
		const breath = biquad(biquad(pink(n, nr), 'hp', fStart * 0.7, 0.6, sr), 'lp', fPeak * 1.35, 0.6, sr);
		let ph = 0;
		for (let i = 0; i < n; i++) {
			const t = i / sr;
			let f: number;
			let env: number;
			if (t < 0.55) {
				const u = t / 0.55;
				const s = u * u * (3 - 2 * u);
				f = fStart + (fPeak - fStart) * s;
				env = Math.sin((Math.PI / 2) * u) ** 1.5;
			} else if (t < 1.65) {
				const u = (t - 0.55) / 1.1;
				const vib = 1 + 0.011 * Math.sin(TAU * 5.1 * t) * Math.min(1, u * 3);
				f = (fPeak - (fPeak - fEnd) * 0.12 * u) * vib;
				env = 1 - 0.08 * u;
			} else {
				const u = (t - 1.65) / (dur - 1.65);
				const s = u * u * (3 - 2 * u);
				const vib = 1 + 0.008 * Math.sin(TAU * 4.8 * t) * (1 - u);
				f = (fPeak * 0.88 + fEnd * 0.12 + (fEnd - (fPeak * 0.88 + fEnd * 0.12)) * s) * vib;
				env = 0.92 * Math.cos((Math.PI / 2) * Math.min(1, u)) ** 1.6;
			}
			ph += (TAU * f) / sr;
			const tone = Math.sin(ph) + 0.07 * Math.sin(ph * 2) + 0.045 * breath[i];
			x[i] = env * tone;
		}
		biquad(x, 'lp', 2200, 0.55, sr);
		return mono(toPeak(smoothEdge(x, 0.04, 0.12), 0.9));
	};
	const loonWail = [
		makeLoonWail(midiToFreq(77), midiToFreq(84), midiToFreq(81)), // F5 -> C6 -> A5
		makeLoonWail(midiToFreq(79), midiToFreq(86), midiToFreq(81)), // G5 -> D6 -> A5
	];
	// Rare distant loon tremolo (6 shimmering laughing vibrato pulses across dark water)
	const loonTremolo = (() => {
		const dur = 2.4;
		const n = S(dur);
		const x = new Float32Array(n);
		const breath = biquad(biquad(pink(n, nr), 'hp', 600, 0.6, sr), 'lp', 1800, 0.6, sr);
		let ph = 0;
		const fHi = midiToFreq(81); // A5
		const fLo = midiToFreq(77); // F5
		for (let i = 0; i < n; i++) {
			const t = i / sr;
			const u = t / dur;
			const arch = Math.sin(Math.PI * u) ** 1.3;
			const pulse = 0.45 + 0.55 * (0.5 + 0.5 * Math.sin(TAU * 6.8 * t));
			const f = (fHi - (fHi - fLo) * 0.55 * u) * (1 + 0.045 * Math.sin(TAU * 6.8 * t));
			ph += (TAU * f) / sr;
			x[i] = arch * pulse * (Math.sin(ph) + 0.06 * Math.sin(ph * 2) + 0.04 * breath[i]);
		}
		biquad(x, 'lp', 2000, 0.55, sr);
		return mono(toPeak(smoothEdge(x, 0.05, 0.15), 0.85));
	})();
	// Distant Northwoods Owl (2 variants: Great Horned `hoo... hoo-hoo... hooo` & gentle Barred cadence around F4/D4)
	const makeOwl = (notes: readonly { at: number; dur: number; midi: number; drop?: number }[]): AudioBuffer => {
		const dur = 3.0;
		const n = S(dur);
		const x = new Float32Array(n);
		const air = biquad(biquad(pink(n, nr), 'hp', 220, 0.6, sr), 'lp', 750, 0.6, sr);
		for (const note of notes) {
			const o = S(note.at);
			const len = Math.min(n - o, S(note.dur));
			const f0 = midiToFreq(note.midi);
			const drop = note.drop ?? 0.02;
			let ph = 0;
			for (let i = 0; i < len; i++) {
				const u = i / Math.max(1, len);
				const env = Math.sin(Math.PI * Math.min(1, u / 0.25)) ** 1.2 * (u < 0.25 ? 1 : Math.cos((Math.PI / 2) * ((u - 0.25) / 0.75)) ** 1.5);
				const f = f0 * (1 - drop * u * u);
				ph += (TAU * f) / sr;
				x[o + i] += env * (Math.sin(ph) + 0.04 * Math.sin(ph * 2) + 0.08 * air[o + i]);
			}
		}
		biquad(x, 'lp', 920, 0.55, sr);
		return mono(toPeak(smoothEdge(x, 0.03, 0.1), 0.9));
	};
	const owlHoot = [
		makeOwl([
			{ at: 0.05, dur: 0.42, midi: 65, drop: 0.015 }, // hoo (F4)
			{ at: 0.78, dur: 0.2, midi: 65, drop: 0.01 }, // hoo
			{ at: 1.06, dur: 0.24, midi: 65, drop: 0.01 }, // hoo
			{ at: 1.58, dur: 0.82, midi: 62, drop: 0.045 }, // hooo (D4)
		]),
		makeOwl([
			{ at: 0.05, dur: 0.3, midi: 65, drop: 0.01 },
			{ at: 0.46, dur: 0.28, midi: 64, drop: 0.015 },
			{ at: 0.95, dur: 0.34, midi: 62, drop: 0.02 },
			{ at: 1.48, dur: 0.9, midi: 60, drop: 0.05 }, // gentle C4 sigh
		]),
	];
	// Dawn White-throated Sparrow (2 variants: rising 2-note pure whistle + delicate triplet shimmer in F Major)
	const makeSparrow = (m0: number, m1: number): AudioBuffer => {
		const dur = 2.6;
		const n = S(dur);
		const x = new Float32Array(n);
		const breath = biquad(biquad(pink(n, nr), 'hp', 1400, 0.6, sr), 'lp', 3400, 0.6, sr);
		const addWhistle = (atS: number, durS: number, midi: number, amp: number, shimmer = false) => {
			const o = S(atS);
			const len = Math.min(n - o, S(durS));
			const f0 = midiToFreq(midi);
			let ph = 0;
			for (let i = 0; i < len; i++) {
				const u = i / Math.max(1, len);
				const rise = Math.min(1, u / 0.12);
				const fall = Math.min(1, (1 - u) / 0.18);
				const env = rise * fall * (shimmer ? 0.8 + 0.2 * Math.sin(TAU * 18 * (i / sr)) : 1);
				const f = f0 * (1 + 0.003 * Math.sin(TAU * 4.2 * (i / sr)));
				ph += (TAU * f) / sr;
				x[o + i] += amp * env * (Math.sin(ph) + 0.03 * breath[o + i]);
			}
		};
		addWhistle(0.04, 0.56, m0, 0.85);
		addWhistle(0.68, 0.52, m1, 0.95);
		addWhistle(1.28, 0.2, m1, 0.72, true);
		addWhistle(1.56, 0.2, m1, 0.64, true);
		addWhistle(1.84, 0.24, m1, 0.52, true);
		biquad(x, 'lp', 3600, 0.55, sr);
		return mono(toPeak(smoothEdge(x, 0.02, 0.08), 0.9));
	};
	const sparrow = [
		makeSparrow(77, 84), // F5 -> C6 + delicate C6 triplet
		makeSparrow(72, 77), // C5 -> F5 + delicate F5 triplet
	];

	return { noise, board, wind, rustle, grass, breath, hiss, rainFar, rainNear, patter, flutter, roll, room, crickets, tinRoof, spinner, loonWail, loonTremolo, owlHoot, sparrow };
}

// ---------------------------------------------------------------------------------------------------------------
// The graph.

/** A bed's settings from where it leans, its level, its top and its send; fog lowers and darkens what is `depth` m off. */
const bedOf = (air: { fog: number }, toward: number, level: number, lp: number, send: number, depth: number): BedAt => {
	const far = clamp(depth / 12) * air.fog;
	return { toward, level: level * (1 - 0.45 * far), lp: lp * (1 - 0.6 * far), send };
};

/**
 * Events at a rate that changes every frame (per second, constant within one window `from..until`): each wait is an
 * exponential amount of "rate × time" (time rescaling), spent at whatever the rate is, so a process that starts at a
 * trickle speeds up the moment its rate does (drawing a wait in seconds at the first, tiny rate parked the next event
 * minutes ahead).
 */
class Poisson {
	private left: number;
	constructor(private readonly rand: Rand) {
		this.left = this.draw();
	}
	private draw() {
		return -Math.log(1 - this.rand());
	}
	run(rate: number, from: number, until: number, fire: (t: number) => void) {
		if (!(rate > 1e-4) || !(until > from)) return;
		let t = from;
		while (t + this.left / rate < until) {
			t += this.left / rate;
			fire(t);
			this.left = this.draw();
		}
		this.left -= rate * (until - t);
	}
}

const smoothTo = (p: AudioParam, v: number, t: number, tau: number) => p.setTargetAtTime(Number.isFinite(v) ? v : 0, t, tau);

/**
 * One soft noise one-shot: `dur` is the decay's time constant (seconds), `attack` the rise (at least 1 ms), `lp`/`hp`
 * gentle filters (Hz), `lpTo` a low-pass that closes toward this over the decay (a rush that darkens), `gain` the
 * level as if the band were full (the filters' loss is made up, so a low thud and a high tick at one gain sound alike
 * in loudness).
 */
type Hit = { dur: number; attack?: number; lp?: number; hp?: number; lpTo?: number; gain: number };

/** A place on the ground around the head's `ground` (the robot's): `u` across the frame (-1..1 its edges), `d` metres further along the view. */
function groundAt(h: Head, u: number, d: number): Spot {
	const fl = Math.hypot(h.fwd[0], h.fwd[2]) || 1;
	const w = u * h.reach;
	return spotOf(h, [h.ground[0] + h.right[0] * w + (h.fwd[0] / fl) * d, h.ground[1], h.ground[2] + h.right[2] * w + (h.fwd[2] / fl) * d]);
}

export function createHeroSound(o: SoundOpts = {}): HeroSound {
	const shared = o.shared ?? null;
	const own = !o.ctx && !shared;
	const isLive = own || Boolean(shared);
	const ctx: BaseAudioContext = o.ctx ?? shared?.ctx ?? new AudioContext({ latencyHint: 'interactive' });
	const rand = mulberry32(o.seed ?? 0x5eed);
	// The fox's own stream: its sounds are made when wanted, and the scene's stream stays as it would be without them.
	const foxRand = mulberry32(((o.seed ?? 0x5eed) ^ 0xf0c5) >>> 0);
	// The thunder's own stream: a stroke's roll, crack and echo are its own, so how loud a storm is does not move with
	// whatever else the scene's stream was asked for first.
	const thunderRand = mulberry32(((o.seed ?? 0x5eed) ^ 0x7d0e) >>> 0);
	// The splice's fizz its own too (sky.ts `Weather.fizz`).
	const fizzRand = mulberry32(((o.seed ?? 0x5eed) ^ 0xf122) >>> 0);
	// The igniter's own stream, likewise.
	const fireRand = mulberry32(((o.seed ?? 0x5eed) ^ 0x1917) >>> 0);
	// The thorn scene's own, likewise (the fox's stream, too, stays as it would be without the scene).
	const thornRand = mulberry32(((o.seed ?? 0x5eed) ^ 0x7402) >>> 0);
	/** The squirrel's own stream, likewise. */
	const squirrelRand = mulberry32(((o.seed ?? 0x5eed) ^ 0x5c1e) >>> 0);
	/** Boundary Waters / Northwoods wilderness stream (isolated so core & squirrel renders stay deterministic). */
	const northRand = mulberry32(((o.seed ?? 0x5eed) ^ 0x4b0d) >>> 0);
	/** The last lighting's catch on the audio clock: the `ignite` that follows it is its crackles alone. */
	let igniterCatch = -1e9;
	const on = (f: Family) => !o.only || o.only.includes(f);

	// The master: dry and wet through a floor, a gentle glue, a limiter, and the one level that fades.
	const dry = ctx.createGain();
	const wet = ctx.createConvolver();
	wet.normalize = false;
	const wetOut = ctx.createGain();
	wetOut.gain.value = 0.8;
	const glue = ctx.createDynamicsCompressor();
	glue.threshold.value = -20;
	glue.knee.value = 12;
	glue.ratio.value = 2;
	glue.attack.value = 0.03;
	glue.release.value = 0.5;
	const limit = ctx.createDynamicsCompressor();
	limit.threshold.value = -6;
	limit.knee.value = 0;
	limit.ratio.value = 20;
	limit.attack.value = 0.002;
	limit.release.value = 0.25;
	const level = ctx.createGain();
	level.gain.value = 0;
	// A high-pass under everything: no DC, no rumble under 20 Hz that a laptop cannot play anyway.
	const floor = ctx.createBiquadFilter();
	floor.type = 'highpass';
	floor.frequency.value = 22;
	floor.Q.value = 0.6;
	dry.connect(floor);
	wet.connect(wetOut).connect(floor);
	floor.connect(glue);
	// After the level, the reader's presence: a low-pass that closes as the place is left, the picture narrowing
	// (mid/side by a 2x2 matrix of gains), then its gain; then the button's and the hidden tab's gains.
	const presLp = ctx.createBiquadFilter();
	presLp.type = 'lowpass';
	presLp.frequency.value = 20000;
	presLp.Q.value = 0.5;
	const split = ctx.createChannelSplitter(2);
	const merge = ctx.createChannelMerger(2);
	const mx = [0, 1, 2, 3].map(() => ctx.createGain());
	// mx[0] L->L, mx[1] R->L, mx[2] L->R, mx[3] R->R.
	split.connect(mx[0], 0).connect(merge, 0, 0);
	split.connect(mx[1], 1).connect(merge, 0, 0);
	split.connect(mx[2], 0).connect(merge, 0, 1);
	split.connect(mx[3], 1).connect(merge, 0, 1);
	const presG = ctx.createGain();
	const muteG = ctx.createGain();
	const hideG = ctx.createGain();
	glue.connect(limit).connect(level).connect(presLp).connect(split);
	merge.connect(presG).connect(muteG).connect(hideG);
	if (shared) {
		// Unified acoustic world: hero SFX & ambience enter the same warm tape soft-clipper, limiter, and shared dark wooden hall as the ambient felt piano.
		hideG.connect(shared.dryBus);
		const hallBridge = ctx.createGain();
		hallBridge.gain.value = 0.22;
		hideG.connect(hallBridge).connect(shared.wetSend);
	} else {
		hideG.connect(ctx.destination);
	}
	// The page's menu (`ui`) joins at the limiter: past the glue, which a click would pump.
	const uiIn = ctx.createGain();
	uiIn.connect(limit);
	const sharedWet = shared?.wetSend ?? wet;
	// Gentle ~2.5 dB mix ducking for ambient beds (rain/wind/crickets) while the one-shot felt piano plays.
	const ambDuck = ctx.createGain();
	const pianoDuckTarget = (playing: boolean) => (playing ? 10 ** (-2.5 / 20) : 1);
	let unsubPiano: (() => void) | null = null;
	if (shared) {
		const world = getSharedAudioWorld();
		ambDuck.gain.value = pianoDuckTarget(world.pianoPlaying);
		unsubPiano = world.onPianoChange((playing) => {
			if (ctx.state === 'closed') return;
			const now = ctx.currentTime;
			ambDuck.gain.cancelScheduledValues(now);
			ambDuck.gain.setTargetAtTime(pianoDuckTarget(playing), now, playing ? 1.8 : 2.4);
		});
	} else {
		ambDuck.gain.value = 1;
	}
	// Far wilderness bus (loons, owls, dawn sparrow): quiet dry, deeply reverbed + gentle misty water echo,
	// routed upstream of level/presence/mute/hide so muting hero audio silences everything 100%.
	const farWild = ctx.createGain();
	const farWildDry = ctx.createGain();
	farWildDry.gain.value = 0.26;
	const farWildWet = ctx.createGain();
	farWildWet.gain.value = 1.05;
	const farEcho = ctx.createDelay(0.6);
	farEcho.delayTime.value = 0.34;
	const farEchoLp = ctx.createBiquadFilter();
	farEchoLp.type = 'lowpass';
	farEchoLp.frequency.value = 1500;
	const farEchoG = ctx.createGain();
	farEchoG.gain.value = 0.32;
	farWild.connect(farWildDry).connect(dry);
	farWild.connect(farWildWet).connect(wet);
	farWild.connect(farEcho).connect(farEchoLp).connect(farEchoG).connect(wet);
	/** The reader's presence: its target, the two smoothing stages (`p` is what is heard), and when it last moved. */
	const pres = { target: 1, mid: 1, p: 1, at: 0, near: true, zeroSince: Number.NaN };
	const presNow = () => {
		const t = performance.now() / 1000;
		const dt = Math.min(1, Math.max(0, t - pres.at));
		pres.at = t;
		const k = 1 - Math.exp(-dt / PRESENCE_TAU);
		// Both stages advanced from their values at the step's start (the exact update of two one-poles, near enough at 50 ms).
		const mid0 = pres.mid;
		pres.mid += (pres.target - pres.mid) * k;
		pres.p += ((mid0 + pres.mid) / 2 - pres.p) * k;
		return pres.p;
	};
	/** How much of the one-shots is heard: they go before the beds as the reader leaves, and come back last. */
	let eventsK = 1;
	const applyPresence = (p: number, tau: number) => {
		const t = ctx.currentTime;
		smoothTo(presG.gain, p < 5e-4 ? 0 : 10 ** ((-32 * (1 - p)) / 20) * Math.min(1, p * 12), t, tau);
		smoothTo(presLp.frequency, 400 * 50 ** (p ** 0.5), t, tau);
		const w = 0.25 + 0.75 * p;
		smoothTo(mx[0].gain, (1 + w) / 2, t, tau);
		smoothTo(mx[3].gain, (1 + w) / 2, t, tau);
		smoothTo(mx[1].gain, (1 - w) / 2, t, tau);
		smoothTo(mx[2].gain, (1 - w) / 2, t, tau);
		smoothTo(wetOut.gain, 0.8 * (1 + 1.5 * (1 - p)), t, tau);
		smoothTo(dry.gain, 1 - 0.35 * (1 - p), t, tau);
		eventsK = clamp((p - 0.3) / 0.5) ** 1.5;
	};
	applyPresence(1, 0.001);

	let muted = false;
	let hidden = false;
	let started = false;
	/** When the button's or the tab's fade-out ends (the clock may stop then). */
	let quietAt = Number.POSITIVE_INFINITY;
	let bufs: Bufs | null = null;
	const yieldNow = () => (isLive ? new Promise<void>((res) => setTimeout(res, 0)) : Promise.resolve());
	const nodes: AudioScheduledSourceNode[] = [];

	const air = { fog: 0 };
	const place = (wetK = 1, ceiling = 14000) => new Voice(ctx, dry, wet, air, wetK, ceiling, o.law);
	const bed = () => new Bed(ctx, dry, wet);
	const P = {
		windL: bed(),
		windC: bed(),
		windR: bed(),
		near: bed(),
		brush: place(0.3),
		tree: place(1),
		fire: place(1, 6000),
		// The igniter's spark at the burner: its snap is broadband up to 16 kHz (scripts/igniter-reference.json), so no
		// ceiling of its own under the ear's (the fire's 6 kHz would leave a dull knock).
		igniter: place(1),
		stove: place(0.8, 6000),
		tail: place(0.6, 6000),
		machine: place(1.2, 5000),
		screen: place(0.8, 7000),
		keyL: place(0.7, 9000),
		keyR: place(0.7, 9000),
		kettle: place(0.8, 6000),
		robot: place(0.8, 8000),
		fox: place(0.7, 8000),
		puddle: place(1, 6000),
		pond: place(1.3, 6000),
		roof: place(0.95, 3600),
		spinner: place(0.85, 3200),
		crickets: bed(),
		rainAir: bed(),
		// The crack's top as its old place gave it (thunder sets its own by distance).
		bolt: place(1.4, 5300),
		roll: bed(),
	};
	/** Places for one-shots that have none of their own, used in turn. */
	const pool = Array.from({ length: 10 }, () => place(1.1, 8000));
	const free = (t: number) => {
		let best = pool[0];
		for (const p of pool) if (p.lastUse < best.lastUse) best = p;
		best.lastUse = t;
		return best;
	};
	const placeAt = (s: Spot, t: number) => {
		const p = free(t);
		p.jump(s, t - 0.005);
		return p.input;
	};

	const hits: Record<string, number> = {};
	const count = (what: string) => {
		hits[what] = (hits[what] ?? 0) + 1;
	};
	/** A one-shot's start must be a time the context has (Web Audio throws on one before zero, and a render's frame step then never resumes). */
	const startable = (what: string, t: number) => {
		if (!(Number.isFinite(t) && t >= 0)) throw new Error(`hero sound: ${what} scheduled at ${t} s (before the context's zero, or not a number)`);
	};
	/** One soft organic noise one-shot at `t` into `to` (pre-baked pink noise, smooth non-clicking ramps, subtle ±3% filter jitter). */
	const hit = (to: AudioNode, t: number, h: Hit, r: Rand = rand) => {
		startable('a hit', t);
		if (!bufs || !(h.gain * eventsK > 1e-5)) return;
		const s = ctx.createBufferSource();
		s.buffer = bufs.noise;
		const attack = Math.max(0.002, h.attack ?? 0.0025);
		const lo = (h.hp ?? 20) * (0.96 + 0.08 * r());
		const hi = Math.min((h.lp ?? 4800) * (0.96 + 0.08 * r()), 5200);
		// Make up the band's loss softly so gains mean warm perceived loudness without sharp spikes.
		const g = ctx.createGain();
		const peak = h.gain * eventsK * Math.sqrt(5200 / Math.max(80, hi - lo));
		g.gain.setValueAtTime(0, t);
		g.gain.linearRampToValueAtTime(peak, t + attack);
		g.gain.setTargetAtTime(0, t + attack, h.dur);
		let head: AudioNode = s;
		if (h.hp) {
			const f = ctx.createBiquadFilter();
			f.type = 'highpass';
			f.frequency.value = h.hp;
			f.Q.value = 0.6;
			head = head.connect(f);
		}
		if (h.lp) {
			const f = ctx.createBiquadFilter();
			f.type = 'lowpass';
			f.frequency.value = h.lp;
			f.Q.value = 0.6;
			if (h.lpTo) f.frequency.setTargetAtTime(h.lpTo, t + attack, h.dur * 0.7);
			head = head.connect(f);
		}
		head.connect(g).connect(to);
		const end = t + attack + h.dur * 7 + 0.01;
		// Somewhere in the noise that has room for the whole hit (`dur` is its fall's time constant: it lasts seven of them).
		const room = bufs.noise.duration - (end - t) - 0.01;
		if (!(room >= 0)) throw new Error(`hero sound: a hit ${(end - t).toFixed(2)} s long, longer than the noise (${bufs.noise.duration} s)`);
		s.start(t, r() * room);
		s.stop(end);
		s.onended = () => g.disconnect();
	};
	/** Plays a buffer into a place at `t`, rising over a few milliseconds. */
	const play = (b: AudioBuffer, to: AudioNode, t: number, gain0: number, rate = 1, offset = 0) => {
		startable('a buffer', t);
		const gain = gain0 * eventsK;
		if (!(gain > 1e-5)) return;
		const s = ctx.createBufferSource();
		s.buffer = b;
		s.playbackRate.value = rate;
		const g = ctx.createGain();
		g.gain.setValueAtTime(0, t);
		g.gain.linearRampToValueAtTime(gain, t + 0.004);
		s.connect(g).connect(to);
		s.start(t, offset);
		s.onended = () => g.disconnect();
	};
	/** A looping source started now at a random point, with its own gain (silent until a frame sets it). */
	const loops: Record<string, GainNode> = {};
	const loop = (name: string, b: AudioBuffer, rate = 1, r: Rand = rand) => {
		const s = ctx.createBufferSource();
		s.buffer = b;
		s.loop = true;
		s.playbackRate.value = rate;
		const g = ctx.createGain();
		g.gain.value = 0;
		s.connect(g);
		s.start(ctx.currentTime, r() * b.duration);
		nodes.push(s);
		loops[name] = g;
		return { s, g };
	};
	const filter = (type: 'lowpass' | 'highpass', f: number) => {
		const b = ctx.createBiquadFilter();
		b.type = type;
		b.frequency.value = f;
		b.Q.value = 0.5;
		return b;
	};

	// ---- the one-shots, each a few soft noise hits ----
	/** A foot down: a soft low thud, on stone a little grit, in grass a crush of blades. */
	const footfall = (to: AudioNode, t: number, k: number, on: 'stone' | 'grass', wet: number) => {
		const v = 0.85 + rand() * 0.3;
		hit(to, t, { dur: 0.02, attack: 0.004, lp: on === 'stone' ? 260 : 200, gain: 0.12 * k * v });
		hit(to, t + 0.012 + rand() * 0.012, { dur: 0.014, attack: 0.003, lp: 300, gain: 0.06 * k * v });
		if (on === 'stone') hit(to, t + 0.002, { dur: 0.004, attack: 0.001, hp: 1500, lp: 5000, gain: 0.014 * k * v });
		else for (let i = 0; i < 6; i++) hit(to, t + rand() ** 1.5 * 0.1, { dur: 0.002 + rand() * 0.003, attack: 0.001, hp: 2000, lp: 7000, gain: 0.014 * k * rand() });
		// On wet ground, a small soft splash.
		if (wet > 0.2) hit(to, t + 0.004, { dur: 0.01, attack: 0.002, hp: 700, lp: 4000, gain: 0.012 * wet * k });
	};
	/**
	 * A fox's paw down: on a slab the pad's soft tap, now and then a claw's tick; in grass a brief swish of blades over
	 * a fainter pad; in a puddle a small splash and a few drops after. Wet ground adds its smack to the first two.
	 */
	const pawfall = (to: AudioNode, t: number, k: number, on: 'paw-stone' | 'paw-grass' | 'paw-splash', wet: number) => {
		const r = foxRand;
		const v = 0.8 + r() * 0.4;
		switch (on) {
			case 'paw-stone':
				hit(to, t, { dur: 0.006, attack: 0.002, lp: 420, gain: 0.02 * k * v }, r);
				for (let i = r() < 0.55 ? 1 + Math.floor(r() * 2) : 0; i > 0; i--) hit(to, t + 0.002 + r() * 0.01, { dur: 0.0005 + r() * 0.0006, attack: 0.001, hp: 2500, lp: 7000, gain: 0.006 * k * (0.5 + r()) }, r);
				break;
			case 'paw-grass':
				hit(to, t, { dur: 0.006, attack: 0.003, lp: 260, gain: 0.01 * k * v }, r);
				hit(to, t - 0.01, { dur: 0.012 + 0.01 * r(), attack: 0.008, hp: 1500, lp: 6000, gain: 0.008 * k * v }, r);
				break;
			case 'paw-splash':
				hit(to, t, { dur: 0.008 + r() * 0.006, attack: 0.002, hp: 150, lp: 900 + r() * 500, gain: 0.025 * k * v }, r);
				hit(to, t + 0.003, { dur: 0.012 + r() * 0.012, attack: 0.003, hp: 1800, lp: 6500, gain: 0.01 * k * v }, r);
				for (let i = 2 + Math.floor(r() * 3); i > 0; i--) hit(to, t + 0.03 + r() * 0.12, { dur: 0.0008 + r() * 0.0015, attack: 0.001, hp: 2500, lp: 8000, gain: 0.004 * k * (0.4 + r()) }, r);
				return;
		}
		if (wet > 0.2) hit(to, t + 0.003, { dur: 0.008, attack: 0.002, hp: 700, lp: 4000, gain: 0.008 * wet * k }, r);
	};
	/** A sound made for this moment, played into `to` on its act's clock from `t0` (what is already past skipped). */
	const actAt = (x: Float32Array, to: AudioNode, t0: number, gain: number) => {
		const b = ctx.createBuffer(1, x.length, ctx.sampleRate);
		b.getChannelData(0).set(x);
		const start = Math.max(t0, ctx.currentTime + LEAD);
		if (start - t0 < b.duration) play(b, to, start, gain, 1, start - t0);
	};
	/** A fox's sound, likewise, from the fox. */
	const foxAt = (x: Float32Array, t0: number, gain: number) => actAt(x, P.fox.input, t0, gain * (0.85 + 0.3 * foxRand()));
	/** Plays a strike's buffer as it is (it starts at zero: no ramp to blur its onset). */
	const sample = (b: AudioBuffer, to: AudioNode, t: number, gain0: number, rate: number) => {
		const gain = gain0 * eventsK;
		if (!(gain > 1e-5)) return;
		const s = ctx.createBufferSource();
		s.buffer = b;
		s.playbackRate.value = rate;
		const g = ctx.createGain();
		g.gain.value = gain;
		s.connect(g).connect(to);
		s.start(t);
		s.onended = () => g.disconnect();
	};
	const typist = new Typist(rand);
	/** The variant of each key's buffers played last (never twice in a row). */
	const lastOf = new Map<AudioBuffer[], number>();
	const anyBut = (bs: AudioBuffer[]) => {
		let i = Math.floor(rand() * bs.length);
		if (bs.length > 1 && i === lastOf.get(bs)) i = (i + 1 + Math.floor(rand() * (bs.length - 1))) % bs.length;
		lastOf.set(bs, i);
		return bs[i];
	};
	/** A bell-ish random spread, -1..1 (the sum of two uniforms). */
	const spread = () => rand() + rand() - 1;
	/**
	 * A key struck at `t` (its bottom-out) and let go after a hold, `v` how hard (0..1): the tactile bump before,
	 * the press, the release. Gains are the board's own balance times `KEYS_LEVEL`.
	 */
	const strike = (to: AudioNode, t: number, cap: Keycap, letter: number, v: number) => {
		if (!bufs) return;
		const B = bufs.board;
		const set = cap === 'alpha' ? B.letters[letter] : B[cap];
		// A heavier key is a little louder; a press varies by about 2 dB either way, and with how hard it is.
		const weight = cap === 'space' ? 1.25 : cap === 'enter' ? 1.2 : cap === 'back' ? 1.05 : 1;
		const g = KEYS_LEVEL * weight * (0.45 + 0.55 * v) * 10 ** ((1.8 * spread()) / 20);
		const rate = 1 + 0.012 * spread();
		const hard = rand() < 0.15 + 0.6 * v * v;
		sample(anyBut(hard ? set.hard : set.press), to, t, g, rate);
		// The bump: the faster the press, the shorter the travel's time after it.
		const lead = 0.009 + 0.012 * (1 - v) + 0.004 * rand();
		sample(anyBut(B.bumps), to, Math.max(ctx.currentTime, t - lead), g * (0.7 + 0.5 * rand()), 1 + 0.05 * spread());
		// How long it is held: a typist's letters about 95 ms (65..125: under the same hand's next landing, 137 ms on),
		// the thumb on the spacebar and the pinky on Enter a little longer.
		const hold = cap === 'alpha' ? 0.095 + 0.03 * spread() : cap === 'space' ? 0.11 + 0.03 * spread() : 0.13 + 0.04 * spread();
		sample(anyBut(set.release), to, t + hold, g * (0.8 + 0.4 * rand()), 1 + 0.015 * spread());
	};
	/** A key landing from the ear: which key the typist says it is, at its place, a few milliseconds of human spread. */
	const keyAt = (to: AudioNode, t: number, k: number, cue: KeyCue | undefined) => {
		const { cap, letter } = cue?.cap ? { cap: cue.cap, letter: Math.floor(rand() * LETTERS.length) } : typist.next(cue?.hand, t);
		count(`key-${cap}`);
		strike(to, Math.max(ctx.currentTime + 0.002, t + 0.004 * spread()), cap, letter, clamp(k * (0.75 + 0.25 * rand())));
	};
	/** A warm damped wooden/iron body knock: rounded transient, soft organic resonance. */
	const knock = (to: AudioNode, t: number, k: number, body = 520) => {
		const v = 0.94 + 0.12 * rand();
		hit(to, t, { dur: 0.005, attack: 0.002, hp: 280, lp: 1800, gain: 0.012 * k * v });
		hit(to, t + 0.0015, { dur: 0.016, attack: 0.003, lp: body * v, gain: 0.026 * k * v });
	};
	/** A cozy hearth crackle: soft warm wooden-ember snap, capped well below harsh hiss. */
	const crackle = (to: AudioNode, t: number, k: number) => {
		const lp = 1800 + rand() * 1900;
		hit(to, t, { dur: 0.0008 + rand() * 0.0014, attack: 0.0018, hp: 480, lp, gain: 0.015 * k });
		if (rand() < 0.28) for (let i = 1; i <= 1 + Math.floor(rand() * 2); i++) hit(to, t + i * (0.008 + rand() * 0.022), { dur: 0.0008, attack: 0.0018, hp: 620, lp, gain: 0.006 * k * rand() });
		if (rand() < 0.25) hit(to, t, { dur: 0.008, attack: 0.002, lp: 340, gain: 0.02 * k });
	};
	/** A serene organic water droplet: gentle F Major / Lydian bubble-bloom sine glide + whisper-soft surface tap. */
	const DROP_NOTES = [77, 79, 81, 84] as const; // F5, G5, A5, C6
	const plop = (to: AudioNode, t: number, k: number) => {
		const note = DROP_NOTES[Math.floor(rand() * DROP_NOTES.length)]!;
		const f0 = midiToFreq(note) * (0.98 + 0.04 * rand());
		const osc = ctx.createOscillator();
		osc.type = 'sine';
		osc.frequency.setValueAtTime(f0 * 0.78, t);
		osc.frequency.exponentialRampToValueAtTime(f0 * 1.12, t + 0.055);
		const g = ctx.createGain();
		const peak = 0.018 * k * eventsK * (0.85 + 0.3 * rand());
		if (peak > 1e-5) {
			g.gain.setValueAtTime(0.0001, t);
			g.gain.linearRampToValueAtTime(peak, t + 0.005);
			g.gain.exponentialRampToValueAtTime(0.0001, t + 0.09);
			osc.connect(g).connect(to);
			osc.start(t);
			osc.stop(t + 0.1);
			osc.onended = () => g.disconnect();
		}
		hit(to, t, { dur: 0.01 + rand() * 0.006, attack: 0.003, hp: 140, lp: 850 + rand() * 350, gain: 0.02 * k });
	};

	/** Plays a pre-baked far wilderness call (loon, owl, dawn sparrow) panned gently across the lake/pines. */
	const playFarCall = (b: AudioBuffer, t: number, gain0: number, pan: number, rate = 1) => {
		startable('far call', t);
		const gain = gain0 * eventsK;
		if (!(gain > 1e-5)) return;
		const s = ctx.createBufferSource();
		s.buffer = b;
		s.playbackRate.value = rate;
		const g = ctx.createGain();
		g.gain.setValueAtTime(0, t);
		g.gain.linearRampToValueAtTime(gain, t + 0.015);
		const p = typeof ctx.createStereoPanner === 'function' ? ctx.createStereoPanner() : null;
		if (p) {
			p.pan.value = clamp(pan, -0.75, 0.75);
			s.connect(g).connect(p).connect(farWild);
			s.onended = () => {
				g.disconnect();
				p.disconnect();
			};
		} else {
			s.connect(g).connect(farWild);
			s.onended = () => g.disconnect();
		}
		s.start(t);
	};
	/** Ultra-quiet brass pocket-watch / wind-up escapement ticks for the heirloom robot's rare thinking/winding moments. */
	const clockTicks = (to: AudioNode, t: number, n: number, k: number) => {
		for (let i = 0; i < n; i++) {
			const at = t + i * (0.13 + 0.025 * rand());
			const v = (0.75 + 0.25 * rand()) * (i === 0 ? 1 : 0.82);
			hit(to, at, { dur: 0.0018, attack: 0.0012, hp: 1800, lp: 4200, gain: 0.0075 * k * v });
			hit(to, at + 0.001, { dur: 0.005, attack: 0.0015, hp: 620, lp: 1900, gain: 0.0045 * k * v });
		}
	};
	/** Tiny, warm, worn 2-note brass music-box chest chime (F Major fifth/third), strictly for rare heartfelt moments. */
	const musicBoxChime = (to: AudioNode, t: number, k: number) => {
		const pairs: readonly [number, number][] = [
			[65, 72], // F4 -> C5
			[69, 72], // A4 -> C5
			[65, 69], // F4 -> A4
		];
		const [a, b] = pairs[Math.floor(rand() * pairs.length)]!;
		const note = (midi: number, at: number, amp: number) => {
			const gain = amp * k * eventsK;
			if (!(gain > 1e-5)) return;
			const freq = midiToFreq(midi) * (0.996 + 0.008 * rand());
			const dur = 0.65;
			const osc1 = ctx.createOscillator();
			osc1.type = 'sine';
			osc1.frequency.setValueAtTime(freq, at);
			const osc2 = ctx.createOscillator();
			osc2.type = 'sine';
			osc2.frequency.setValueAtTime(freq * 2.756, at); // gentle music-box tine overtone
			const g2 = ctx.createGain();
			g2.gain.setValueAtTime(0.14, at);
			g2.gain.exponentialRampToValueAtTime(0.0001, at + 0.11);
			const lp = ctx.createBiquadFilter();
			lp.type = 'lowpass';
			lp.frequency.value = 2400;
			lp.Q.value = 0.55;
			const env = ctx.createGain();
			env.gain.setValueAtTime(0.0001, at);
			env.gain.linearRampToValueAtTime(gain, at + 0.006);
			env.gain.exponentialRampToValueAtTime(0.0001, at + dur);
			osc1.connect(lp);
			osc2.connect(g2).connect(lp);
			lp.connect(env).connect(to);
			osc1.start(at);
			osc2.start(at);
			osc1.stop(at + dur + 0.03);
			osc2.stop(at + 0.14);
			osc1.onended = () => {
				env.disconnect();
				lp.disconnect();
				g2.disconnect();
			};
		};
		note(a, t, 0.022);
		note(b, t + 0.165, 0.018);
	};

	type Voices = ReturnType<typeof build>;
	let v: Voices | null = null;
	function build(B: Bufs) {
		wet.buffer = B.room;
		// Dedicated per-bed ducking taps driven by ambDuck (actually connect ambDuck via GainNode fan-out):
		// Instead of merging stereo into mono, route each ambient bed's gain through its own GainNode or use a shared
		// stereo-safe ducking bus? Each bed feeds P.*.input (stereo), so we simply scale the target gains by `ambScale`
		// or connect `g -> lp -> bed.input` and apply `pianoDuck` cleanly inside the 30 Hz param update!
		const windBands = [P.windL, P.windC, P.windR].map((p, i) => {
			const src = loop(`wind${i}`, B.wind, 0.92 + i * 0.05);
			const lp = filter('lowpass', 400);
			src.g.connect(lp).connect(p.input);
			return { ...src, lp };
		});
		const grass = loop('grass', B.grass);
		grass.g.connect(P.near.input);
		const brush = loop('brush', B.grass, 0.85);
		brush.g.connect(P.brush.wide);
		const canopy = loop('canopy', B.rustle);
		const canopyLp = filter('lowpass', 3000);
		canopy.g.connect(canopyLp).connect(P.tree.wide);

		const breath = loop('breath', B.breath);
		const breathLp = filter('lowpass', 300);
		breath.g.connect(breathLp).connect(P.fire.wide);
		const fireAir = loop('fireAir', B.hiss);
		fireAir.g.connect(P.fire.wide);
		const burner = loop('burner', B.hiss, 0.7);
		burner.g.connect(filter('lowpass', 1800)).connect(P.stove.wide);
		const tail = loop('tail', B.breath, 1.8);
		tail.g.connect(P.tail.wide);

		const thrum = loop('thrum', B.wind, 0.5);
		thrum.g.connect(filter('lowpass', 90)).connect(P.machine.wide);
		const simmer = loop('simmer', B.patter, 0.8);
		simmer.g.connect(filter('lowpass', 2500)).connect(P.kettle.wide);

		// The rain's three layers each pass a duck, which a near crack pulls down for a moment (the rain seems to hush).
		const duck = [ctx.createGain(), ctx.createGain(), ctx.createGain()];
		const rainFar = loop('rainFar', B.rainFar);
		const rainLp = filter('lowpass', 2000);
		rainFar.g.connect(duck[0]).connect(rainLp).connect(P.rainAir.input);
		const patter = loop('patter', B.patter);
		patter.g.connect(duck[1]).connect(P.tree.wide);
		const spatter = loop('spatter', B.rainNear);
		spatter.g.connect(duck[2]).connect(P.near.input);

		// Northwoods twilight crickets + world-reactive tin Nest Roof rain + Cup Spinner breeze whisper
		const crickets = loop('crickets', B.crickets, 1, northRand);
		crickets.g.connect(P.crickets.input);
		const tinRoof = loop('tinRoof', B.tinRoof, 1, northRand);
		tinRoof.g.connect(P.roof.wide);
		const spinner = loop('spinner', B.spinner, 1, northRand);
		spinner.g.connect(P.spinner.wide);

		return { windBands, grass, brush, canopy, canopyLp, breath, breathLp, fireAir, burner, tail, thrum, simmer, rainFar, rainLp, patter, spatter, duck, crickets, tinRoof, spinner };
	}

	/** The igniter's recorded snaps and catch (`SoundOpts.igniter`). */
	let igniterBank: IgniterBank | null = null;
	/** The thorn scene's recorded yelp and whimper (`SoundOpts.thorn`). */
	let thornBank: ThornBank | null = null;
	/** The squirrel's recorded calls and nut (`SoundOpts.squirrel`). */
	let squirrelBank: SquirrelBank | null = null;
	const ready = (async () => {
		const bank = o.igniter?.then((bytes) => bankOf(ctx, bytes));
		const thorn = o.thorn?.then((bytes) => thornBankOf(ctx, bytes));
		const squirrel = o.squirrel?.then((bytes) => squirrelBankOf(ctx, bytes));
		bufs = await makeBufs(ctx, rand, yieldNow);
		if (bank) igniterBank = await bank;
		if (thorn) thornBank = await thorn;
		if (squirrel) squirrelBank = await squirrel;
		v = build(bufs);
	})();

	// What the frames carry between them.
	const pois = {
		crackle: new Poisson(rand),
		embers: new Poisson(rand),
		tailCrackle: new Poisson(rand),
		leaves: new Poisson(rand),
		thermal: new Poisson(rand),
		drops: new Poisson(rand),
		drums: new Poisson(rand),
		plops: new Poisson(rand),
		after: new Poisson(rand),
		tinDrops: new Poisson(northRand),
		loon: new Poisson(northRand),
		owl: new Poisson(northRand),
		sparrow: new Poisson(northRand),
	};
	let horizon = 0;
	let lastParams = -1;
	let temp = 0;
	let lastFrameAt = -1;
	let canopy = 0;
	/** What the rain has left: 1 while it rains, then dying away over about a minute (the drips after). */
	let soak = 0;
	// Thunder: the stroke last heard (by its `at`), when on the audio clock, and the storm cell's gust (rises with
	// each stroke, falls over half a minute).
	let strikeAt = Number.NaN;
	let lastThunder = -1e9;
	let cell = 0;
	const last: { s: SoundFrame | null } = { s: null };

	// A page's clock asleep hears nothing (a render's context suspends itself each frame on purpose).
	const live = () => v && bufs && started && (!isLive || ctx.state === 'running');

	function frame(s: SoundFrame) {
		if (!live() || !v || !bufs) return;
		const now = ctx.currentTime;
		const dt = lastFrameAt < 0 ? 0 : clamp(now - lastFrameAt, 0, 0.1);
		lastFrameAt = now;
		last.s = s;
		const from = Math.max(horizon, now + LEAD);
		const until = now + LEAD + Math.max(dt, 0.02) * 1.5;
		horizon = until;
		const W = s.weather;
		const rain = clamp(W.rain);
		// The sky opening after a near crack (Weather.pour): the rain's beds swell for a few seconds.
		const pour = clamp(W.pour);
		const cloud = clamp(W.cloud);
		const fog = clamp(W.fog);
		air.fog = fog;
		soak = Math.max(rain, soak * Math.exp(-dt / 25));
		const clearing = clamp(Math.max(clamp(soak * 2), W.mist, W.kind === 'clearing' ? 1 : 0)) * (1 - clamp(rain * 6)) * (1 - cloud);
		const storm = clamp(W.wind - 1, 0, 2);
		// A dark storm (the world's gloom while it rains): the rain denser (more drops stand out) and brighter, the wind
		// gustier. The rain's beds stay at the level the rain rate sets (dark adds none), so a storm's beds sit a fixed
		// margin over a shower's whatever the seed; scripts/hero-sound-render.ts checks it, with thunder's on top.
		const dark = clamp(W.gloom) * clamp(rain * 1.5);
		cell *= Math.exp(-dt / 30);
		// The night is stiller; fog stiller still; and while it rains the rain covers what the wind would say.
		const calm = (1 - 0.45 * s.night * (1 - s.dawn)) * (1 - 0.35 * fog) * (1 - 0.35 * rain);
		/** The events thin out under rain: one drop among thousands is not heard. */
		const sparse = 1 - 0.6 * rain;
		canopy += (s.canopy - canopy) * (1 - Math.exp(-dt / 0.7));

		// ---- the voices that run all the time, eased toward this frame's numbers (about 30 times a second) ----
		if (now - lastParams >= 0.03) {
			lastParams = now;
			const t = now;
			const ambK = ambDuck.gain.value;
			if (on('wind')) {
				const w = clamp(s.wind * W.wind, 0, 3) * calm * (1 + 0.3 * cell) * ambK;
				v.windBands.forEach((b, i) => {
					const g = 0.15 + 0.85 * s.gusts[i];
					// 0.13 (was 0.34, about 8 dB down): the air sat over the steps, the fire and the machine.
					smoothTo(b.g.gain, 0.13 * w * g ** (1.3 + 0.8 * dark), t, 0.5);
					smoothTo(b.lp.frequency, (220 + 1100 * g ** 1.5) * (1 + 0.2 * storm + 0.25 * clearing), t, 0.6);
				});
				[P.windL, P.windC, P.windR].forEach((b, i) => b.at(bedOf(air, lateral(s.winds[i]), i === 1 ? 0.75 : 0.71, i === 1 ? 10400 : 8900, i === 1 ? 0.114 : 0.129, i === 1 ? 2 : 3), t));
				smoothTo(v.grass.g.gain, 0.055 * w * (0.08 + 0.92 * s.near) ** 1.5, t, 0.3);
				// At the listener's feet, leaning toward the gust front (screen x to a lateral sine: the frame's edge is 45 degrees off).
				P.near.at(bedOf(air, 0.7 * clamp(s.gustX, -0.6, 0.6), 0.93, 14000, 0.031, -1.5), t, 0.4);
				smoothTo(v.brush.g.gain, 0.22 * s.brush, t, 0.06);
				P.brush.at(s.brushAt, t, 0.03);
				smoothTo(v.canopy.g.gain, 0.12 * w * (0.08 + 0.92 * canopy) ** 1.5 * (1 + 0.4 * storm), t, 0.4);
				smoothTo(v.canopyLp.frequency, 1500 + 3500 * canopy, t, 0.4);
				P.tree.at(s.canopyAt, t);
				// Cup Spinner breeze whisper when built & turning in the wind
				const spin = s.works?.spinner ?? 0;
				smoothTo(v.spinner.g.gain, spin > 0.04 ? 0.0085 * spin * ambK : 0, t, 0.45);
				if (spin > 0.04 && s.works) {
					v.spinner.s.playbackRate.setTargetAtTime(0.72 + 0.55 * spin, t, 0.45);
					P.spinner.at(s.works.spinnerAt, t);
				}
			}
			if (on('fire')) {
				const [box, stove, fox] = s.fires;
				const L = clamp(box.level, 0, 1.5);
				smoothTo(v.breath.g.gain, 0.16 * L ** 1.3, t, 0.3);
				smoothTo(v.breathLp.frequency, 150 + 350 * L, t, 0.3);
				smoothTo(v.fireAir.g.gain, 0.008 * L + 0.002 * s.embers, t, 0.3);
				P.fire.at(box, t);
				smoothTo(v.burner.g.gain, 0.02 * clamp(stove.level), t, 0.2);
				P.stove.at(stove, t);
				smoothTo(v.tail.g.gain, 0.03 * clamp(fox.level, 0, 2), t, 0.1);
				P.tail.at(fox, t, 0.03);
			}
			if (on('machine')) {
				smoothTo(v.thrum.g.gain, 0.08 * clamp(s.power, 0, 1.3), t, 0.6);
				P.machine.at(s.at.machine, t);
				P.screen.at(s.at.screen, t);
				smoothTo(v.simmer.g.gain, 0.02 * clamp(s.fires[1].level), t, 0.6);
				P.kettle.at(s.at.kettle, t);
			}
			if (on('life')) {
				P.robot.at(s.robot, t, 0.03);
				P.fox.at(s.fox, t, 0.03);
			}
			if (on('wild') || on('weather')) {
				P.puddle.at(s.at.puddle, t);
				P.pond.at(s.at.pond, t);
			}
			if (on('wild')) {
				// Soft velvety Northwoods twilight/night crickets (hushed at dawn or during rain)
				const cricketAmt = clamp(s.night + 0.45 * s.dusk) * (1 - clamp(s.dawn * 2.2)) * (1 - clamp(rain * 3.5)) * (1 - 0.55 * fog);
				smoothTo(v.crickets.g.gain, 0.013 * cricketAmt * ambK, t, 1.4);
				P.crickets.at(bedOf(air, 0, 0.62, 5200, 0.18, 5), t);
			}
			if (on('weather')) {
				// Rain: an even bed. Light rain is soft and dark; harder rain brighter and fuller, never sharp.
				smoothTo(v.rainFar.g.gain, 0.1 * rain ** 0.5 * (1 + 0.7 * pour) * ambK, t, 0.8);
				smoothTo(v.rainLp.frequency, 1100 + 3000 * rain ** 0.8 + 800 * dark + 700 * pour, t, 0.8);
				P.rainAir.at(bedOf(air, 0, 0.67, 7650, 0.12, 4), t);
				smoothTo(v.patter.g.gain, 0.06 * rain ** 1.2 * (1 + 1.0 * pour) * ambK, t, 0.8);
				P.tree.at(s.canopyAt, t);
				smoothTo(v.spatter.g.gain, 0.026 * rain ** 1.5 * (1 + 1.0 * pour) * ambK, t, 0.8);
				P.near.at(bedOf(air, 0.7 * clamp(s.gustX, -0.6, 0.6), 0.93, 14000, 0.031, -1.5), t, 0.4);
				P.machine.at(s.at.machine, t);
				// Cozy warm rain on the corrugated-tin Nest Roof once the robot has built it
				const roofRain = s.works?.roof && rain > 0.04 ? 0.022 * rain ** 1.1 * (1 + 0.6 * pour) * ambK : 0;
				smoothTo(v.tinRoof.g.gain, roofRain, t, 0.6);
				if (s.works?.roof) P.roof.at(s.works.roofAt, t);
			}
		}

		// ---- random processes, at the rates this frame sets ----
		if (on('fire')) {
			const L = clamp(s.fires[0].level, 0, 1.5);
			pois.crackle.run(L > 0.02 ? (1.5 + 8 * L) * sparse : 0, from, until, (t) => {
				count('crackle');
				crackle(P.fire.input, t, size(rand, 0.6, 4) * (0.4 + 0.6 * L));
			});
			pois.embers.run(L < 0.05 ? 0.4 * s.embers : 0, from, until, (t) => {
				count('ember');
				crackle(P.fire.input, t, 0.4 * size(rand, 0.6, 2));
			});
			pois.tailCrackle.run(0.4 * clamp(s.fires[2].level, 0, 2), from, until, (t) => {
				count('crackle');
				crackle(P.tail.input, t, 0.35 * size(rand, 0.6, 2));
			});
		}
		if (on('wind')) {
			const w = clamp(s.wind * W.wind, 0, 3) * calm;
			// Now and then a leaf touches a leaf in a gust: a soft, unpitched flick.
			pois.leaves.run(w * (1.6 * canopy ** 2 + 1.2 * s.gust ** 2) * sparse, from, until, (t) => {
				count('leaf');
				const inTree = rand() < canopy / (canopy + s.gust + 1e-3);
				const p = inTree ? P.tree.input : [P.windL, P.windC, P.windR][Math.min(2, Math.floor(rand() * 3))].mono;
				hit(p, t, { dur: 0.002 + rand() * 0.004, attack: 0.0015, hp: 1200, lp: 5000, gain: 0.008 * size(rand, 0.6, 3) });
			});
		}
		if (on('machine')) {
			// The iron ticks as it warms and as it cools: the rate follows how far it is from the fire's heat.
			temp += (clamp(s.power) - temp) * (1 - Math.exp(-dt / 7));
			pois.thermal.run((0.01 + 2.5 * Math.abs(clamp(s.power) - temp)) * sparse, from, until, (t) => {
				count('thermal');
				hit(P.machine.input, t, { dur: 0.0008, attack: 0.001, hp: 700, lp: 3000, gain: 0.01 * size(rand, 0.5, 2) });
			});
		}
		if (on('wild')) {
			// Northern Minnesota / Boundary Waters 24-hour wilderness calls (sparse, deeply reverbed, hushed in rain)
			const dryAir = 1 - clamp(rain * 3);
			const calmNight = clamp(s.night + 0.35 * s.dusk) * (1 - clamp(s.dawn * 2.2)) * dryAir;
			const calmDawn = clamp(s.dawn) * dryAir;
			pois.loon.run(calmNight > 0.35 ? 0.022 * calmNight : 0, from, until, (t) => {
				count('loon');
				const pan = (northRand() < 0.5 ? -1 : 1) * (0.28 + 0.34 * northRand());
				const rate = 0.985 + 0.03 * northRand();
				if (northRand() < 0.22) {
					playFarCall(bufs!.loonTremolo, t, 0.014 * (0.85 + 0.3 * northRand()), pan, rate);
				} else {
					const buf = bufs!.loonWail[northRand() < 0.5 ? 0 : 1]!;
					playFarCall(buf, t, 0.017 * (0.85 + 0.3 * northRand()), pan, rate);
				}
			});
			pois.owl.run(calmNight > 0.45 ? 0.015 * calmNight : 0, from, until, (t) => {
				count('owl');
				const pan = (northRand() < 0.5 ? -1 : 1) * (0.22 + 0.3 * northRand());
				const buf = bufs!.owlHoot[northRand() < 0.55 ? 0 : 1]!;
				playFarCall(buf, t, 0.013 * (0.85 + 0.3 * northRand()), pan, 0.97 + 0.06 * northRand());
			});
			pois.sparrow.run(calmDawn > 0.35 ? 0.042 * calmDawn : 0, from, until, (t) => {
				count('sparrow');
				const pan = (northRand() < 0.5 ? -1 : 1) * (0.2 + 0.32 * northRand());
				const buf = bufs!.sparrow[northRand() < 0.55 ? 0 : 1]!;
				playFarCall(buf, t, 0.011 * (0.85 + 0.3 * northRand()), pan, 0.99 + 0.02 * northRand());
			});
		}
		if (on('weather')) weather(s, from, until, rain, dark);
	}

	/** The rain's one-shots: drops on stone and metal, plops in the puddles, the drips after, a far rumble. */
	function weather(s: SoundFrame, from: number, until: number, rain: number, dark: number) {
		const pool = clamp(s.weather.pool);
		const wetG = clamp(s.weather.wet);
		// First separate drops, then a few more: soft unpitched ticks on the slabs near the front. In a shower the bed
		// carries the rain and only now and then one stands out.
		pois.drops.run(rain > 0.001 ? (1 + 5 * rain) * (1 + dark) : 0, from, until, (t) => {
			count('drop');
			hit(placeAt(groundAt(s.head, rand() * 2.2 - 1.1, -1.5 + rand() * 5), t), t, { dur: 0.0015 + rand() * 0.002, attack: 0.001, hp: 900, lp: 4500, gain: 0.012 * (0.5 + rand()) });
		});
		// On the cabinets and the catwalk: dull, low, short.
		pois.drums.run(3 * rain, from, until, (t) => {
			count('drum');
			hit(P.machine.input, t, { dur: 0.01 + rand() * 0.01, attack: 0.002, hp: 120, lp: 450, gain: 0.03 * (0.5 + rand()) });
		});
		// Cozy hollow raindrop patters on the corrugated-tin Nest Roof when built
		pois.tinDrops.run(s.works?.roof && rain > 0.05 ? 4.2 * rain : 0, from, until, (t) => {
			count('tin-drop');
			hit(P.roof.input, t, { dur: 0.009 + northRand() * 0.008, attack: 0.002, hp: 280, lp: 1550, gain: 0.016 * (0.55 + 0.7 * northRand()) }, northRand);
		});
		// Soft plops in the puddles as they fill.
		pois.plops.run(2.5 * rain * pool, from, until, (t) => {
			count('plop');
			plop(rand() < 0.7 ? P.puddle.input : P.pond.input, t, 0.6 + 0.6 * rand());
		});
		// After it eases: drips off the leaves and the machine's edges, rare and slowing as it dries.
		const after = Math.max(0.6 * wetG, soak) * (1 - clamp(rain * 4));
		pois.after.run(1.2 * after, from, until, (t) => {
			count('drip');
			const u = rand();
			if (u < 0.5) plop(P.puddle.input, t, 0.5 + 0.5 * rand());
			else hit(rand() < 0.5 ? P.tree.input : P.machine.input, t, { dur: 0.003, attack: 0.0015, hp: 600, lp: 3000, gain: 0.01 * (0.5 + rand()) });
		});
		// Thunder, from the world's stroke: a new `at` is a new stroke.
		const st = s.strike;
		if (st && st.at !== strikeAt) {
			strikeAt = st.at;
			// The first stroke of a cell (none for 90 s) is heard as a far one, whatever the world says: nobody is startled.
			const first = ctx.currentTime - lastThunder > 90;
			lastThunder = ctx.currentTime;
			const distance = first ? Math.max(st.distance, 3000) : st.distance;
			// Sound takes distance / 343 s from the flash; the flash was `time - at` ago (at most a frame or two).
			const late = clamp(s.time - st.at, 0, 1);
			thunder(s, strikeDir(st.bearing, distance), distance, clamp(st.strength, 0.2, 1), Math.max(from, ctx.currentTime + LEAD + clamp(distance, 300, 6000) / 343 - late));
		}
	}

	/**
	 * A stroke's thunder, all from filtered noise, shaped by its distance: near, a short tearing crack (a few close
	 * bursts as the channel's segments arrive, softened onsets) running into a roll; at mid distance a dull thump and
	 * the roll; far, only a long, soft, low roll (the air has taken the highs). The roll lasts 6 to 12 s, swells
	 * irregularly (echoes off the channel's parts and the hills) and sinks lower as it fades. The crack comes from the
	 * stroke's bearing, the roll spreads wide; a faint echo of the crack comes back off the machine and the trees.
	 */
	function thunder(s: SoundFrame, dir: V3, distance: number, k: number, t0: number) {
		if (!bufs || !v) return;
		// The crack from the stroke's bearing and height, at its old level (thunder's own law sets how loud it is).
		const crackAt = dirSpot(s.head, dir, 11.3);
		count('thunder');
		const d = clamp(distance, 300, 6000);
		// 1 at 300 m, 0 at 6 km, by the logarithm of the distance.
		const n = clamp(1 - Math.log(d / 300) / Math.log(20));
		const crack = clamp((1600 - d) / 1200);
		const thump = clamp((3500 - d) / 2000) * (1 - 0.6 * crack);
		cell = Math.min(1, cell + 0.3 + 0.4 * n);

		// The roll.
		const dur = (6 + 6 * (1 - n)) * (0.85 + 0.3 * thunderRand());
		const rise = crack > 0 ? 0.08 + 0.1 * thunderRand() : 0.5 + 2.2 * (1 - n) * (0.6 + 0.4 * thunderRand());
		const swells = Array.from({ length: 4 + Math.floor(thunderRand() * 4) }, (_, j) => ({
			at: rise + thunderRand() ** 1.4 * dur * 0.7,
			a: (0.5 + 0.5 * thunderRand()) * 0.85 ** j,
			w: 0.35 + thunderRand() * 1.1,
		}));
		const N = 512;
		const curve = new Float32Array(N);
		let peak = 0;
		for (let i = 0; i < N; i++) {
			const t = (i / (N - 1)) * dur;
			let e = 0.45 * Math.exp(-t / (dur * 0.3));
			for (const sw of swells) e += sw.a * Math.exp(-(((t - sw.at) / sw.w) ** 2));
			e *= Math.min(1, t / rise) ** 1.5 * Math.min(1, (dur - t) / 2.5);
			curve[i] = e;
			peak = Math.max(peak, e);
		}
		const level = k * (0.086 + 0.39 * n ** 1.3);
		for (let i = 0; i < N; i++) curve[i] = (curve[i] / (peak || 1)) * level;
		curve[0] = 0;
		curve[N - 1] = 0;
		const src = ctx.createBufferSource();
		src.buffer = bufs.roll;
		src.playbackRate.value = 0.9 + 0.2 * thunderRand();
		const lp1 = filter('lowpass', 1000);
		const lp2 = filter('lowpass', 1000);
		// The highs go first; far thunder never had them.
		const f0 = 160 + 1300 * n ** 1.5;
		const f1 = 65 + 45 * n;
		for (const f of [lp1, lp2]) {
			f.frequency.setValueAtTime(f0, t0);
			f.frequency.exponentialRampToValueAtTime(f1, t0 + dur);
		}
		const g = ctx.createGain();
		g.gain.value = 0;
		g.gain.setValueCurveAtTime(curve, t0, dur);
		P.roll.at(bedOf(air, 0.3 * lateral(crackAt), 0.84, 14000, 0.098, 0), t0 - 0.01, 0.004);
		src.connect(lp1).connect(lp2).connect(g).connect(P.roll.input);
		// Warm distant rolling thunder across the lake: echo softly into farWild for deep resonant depth on live playback.
		if (shared && d >= 1800) {
			const lakeSend = ctx.createGain();
			lakeSend.gain.value = 0.09;
			g.connect(lakeSend).connect(farWild);
			src.onended = () => {
				g.disconnect();
				lakeSend.disconnect();
			};
		} else {
			src.onended = () => g.disconnect();
		}
		src.start(t0, thunderRand() * (bufs.roll.duration - dur / src.playbackRate.value - 0.1));
		src.stop(t0 + dur + 0.05);

		// The thump at mid distance: a dull low push before the roll.
		if (thump > 0.02) hit(P.roll.mono, t0, { dur: 0.12, attack: 0.025, lp: 160, gain: 0.2 * thump * k }, thunderRand);

		// The crack: a few close bursts, broadband, each with a few milliseconds of rise, then a tear that darkens.
		if (crack > 0.02) {
			count('crack');
			P.bolt.jump(crackAt, t0 - 0.01);
			const lp = 1800 + 6000 * crack;
			const bursts = 3 + Math.floor(thunderRand() * 4);
			const echo = free(t0);
			// Off the machine's iron, which faces the head (nothing between).
			echo.jump({ ...s.at.machine, occ: 0 }, t0 - 0.01);
			for (let j = 0; j < bursts; j++) {
				const t = t0 + (j === 0 ? 0 : thunderRand() ** 0.8 * 0.22);
				const a = (j === 0 ? 1 : 0.4 + 0.5 * thunderRand()) * crack * k;
				hit(P.bolt.input, t, { dur: 0.008 + thunderRand() * 0.025, attack: 0.004, hp: 120, lp, gain: 0.7 * a }, thunderRand);
				// Back off the machine and the trees, later, darker, fainter.
				hit(echo.input, t + 0.07 + thunderRand() * 0.05, { dur: 0.02, attack: 0.006, hp: 120, lp: lp * 0.4, gain: 0.1 * a }, thunderRand);
			}
			hit(P.bolt.input, t0 + 0.01, { dur: 0.14, attack: 0.006, hp: 90, lp, lpTo: 350, gain: 0.3 * crack * k }, thunderRand);

			// The world answers: the rain seems to hush for a second, and the furnace's iron ticks faintly.
			const down = 10 ** (-(2 + crack) / 20);
			for (const dk of v.duck) {
				dk.gain.setTargetAtTime(down, t0, 0.06);
				dk.gain.setTargetAtTime(1, t0 + 0.9, 0.45);
			}
			if (crack > 0.3 && on('machine')) {
				for (const dt of [0.15 + 0.1 * thunderRand(), 0.45 + 0.3 * thunderRand()]) {
					count('thermal');
					hit(P.machine.input, t0 + dt, { dur: 0.0008, attack: 0.001, hp: 700, lp: 3000, gain: 0.006 * crack }, thunderRand);
				}
			}
		}
	}

	function event(kind: SoundKind, here: Spot, strength: number, to?: Spot, key?: KeyCue, act?: ActCue) {
		if (!live() || !bufs || !on(FAMILY_OF[kind])) return;
		const B = bufs;
		const t = ctx.currentTime + LEAD + clamp(key?.delay ?? act?.delay ?? 0, 0, 0.6);
		// The fox's act's clock zero (it may have begun a moment ago), and its length.
		const t0 = ctx.currentTime + LEAD + clamp(act?.delay ?? 0, -0.6, 0.6);
		const dur = act?.dur ?? 0;
		const sr = ctx.sampleRate;
		const fr = foxRand;
		const voice = (x: Float32Array, level: number, at = t0) => foxAt(toPeak(x, level), at, Math.min(1, k));
		const k = clamp(strength, 0, 1.5);
		const wetNow = clamp(last.s?.weather.wet ?? 0);
		count(kind);
		switch (kind) {
			case 'step-stone':
				footfall(P.robot.input, t, k, 'stone', wetNow);
				break;
			case 'step-grass':
				footfall(P.robot.input, t, k, 'grass', wetNow);
				break;
			case 'paw-stone':
			case 'paw-grass':
			case 'paw-splash':
				pawfall(P.fox.input, t, k, kind, wetNow);
				break;
			case 'yawn':
				voice(yawnOf(sr, fr), FOX_LEVEL.yawn);
				break;
			case 'sniff':
				voice(sniffOf(sr, fr, dur), FOX_LEVEL.sniff);
				break;
			case 'breath': {
				const sigh = fr() < 0.15;
				const whimpers = fr() < 0.07 ? 1 + Math.floor(fr() * 2) : 0;
				voice(breathOf(sr, fr, dur, sigh, whimpers), FOX_LEVEL.breath * (sigh ? 1.4 : 1));
				break;
			}
			case 'shake':
				voice(shakeOf(sr, fr, dur, wetNow), FOX_LEVEL.shake);
				break;
			case 'shiver':
				voice(shiverOf(sr, fr, dur), FOX_LEVEL.shiver);
				break;
			case 'flinch':
				// Awake, a start: a huff, now and then a yip. Asleep (weaker), now and then a tiny whimper.
				if (strength >= 0.7) {
					if (fr() < 0.15) voice(yipOf(sr, fr, true), FOX_LEVEL.yip);
					else if (fr() < 0.8) voice(huffOf(sr, fr, true), FOX_LEVEL.huff);
				} else if (fr() < 0.3) voice(whineOf(sr, fr, 'whimper'), FOX_LEVEL.whimper, t0 + 0.1);
				break;
			case 'alert':
				// Ears up: a huff; rarely, the single soft bark.
				if (fr() < 0.12) voice(yipOf(sr, fr, false), FOX_LEVEL.yip);
				else voice(huffOf(sr, fr, false), FOX_LEVEL.huff);
				break;
			case 'chirp':
				voice(whineOf(sr, fr, 'chirp'), FOX_LEVEL.chirp, t0 + 0.03 * fr());
				break;
			case 'growl':
				// At a night visitor (behave.ts `Fox.visitorPart`), on the pose's clock.
				voice(growlOf(sr, fr), FOX_LEVEL.growl);
				break;
			case 'bark':
				// The one alarm bark, as the jaw drops (`BARK.at`).
				voice(barkOf(sr, fr), FOX_LEVEL.bark, t0 + BARK.at - 0.015);
				break;
			case 'sneeze':
				// (A stand-in until it has its own: a sharp huff as the head snaps down.)
				voice(huffOf(sr, fr, true), FOX_LEVEL.huff, t0 + SNEEZE.at);
				break;
			case 'jump':
				// Up or down the machine: the claws' scuff as the hind legs push off; `dur` on, the four paws down on the
				// metal in a soft thump (the fore and then the hind), a claw's tick after.
				hit(P.fox.input, t0, { dur: 0.014, attack: 0.004, hp: 1400, lp: 5500, gain: 0.007 * k }, fr);
				hit(P.fox.input, t0 + dur, { dur: 0.018, attack: 0.003, lp: 360, gain: 0.03 * k }, fr);
				hit(P.fox.input, t0 + dur + JUMP.tuck, { dur: 0.014, attack: 0.003, lp: 320, gain: 0.02 * k }, fr);
				hit(P.fox.input, t0 + dur + 0.006, { dur: 0.0007, attack: 0.001, hp: 2600, lp: 7500, gain: 0.007 * k }, fr);
				break;
			case 'happy':
				// Little whines on some of the bounces.
				for (let m = 1; ; m++) {
					const at = (Math.PI / 2 + Math.PI * m) / HAPPY.bounce;
					if (at > dur - HAPPY.ease) break;
					if (fr() < 0.45) voice(whineOf(sr, fr, 'happy'), FOX_LEVEL.happy * (0.7 + 0.3 * fr()), t0 + at - 0.04);
				}
				break;
			case 'sleepyLook':
				voice(whineOf(sr, fr, fr() < 0.7 ? 'sleepy' : 'whimper'), FOX_LEVEL.sleepy, t0 + 0.2 + 0.3 * fr());
				break;
			case 'key': {
				// Each hand its own place (the strike rings on while the next one lands); Enter is the right hand's.
				const p = key?.hand === 0 ? P.keyL : P.keyR;
				p.jump(here, t - 0.004);
				keyAt(p.input, t, k, key);
				break;
			}
			case 'press': {
				// The visitor's press on terminal or firebox: warm felt keycap + gentle Fmaj9 wooden confirmation tone.
				const dst = placeAt(here, t);
				keyAt(dst, t, 0.8 * k, { cap: 'enter' });
				const note = [65, 69, 72][Math.floor(rand() * 3)]!; // F4, A4, C5
				playHarmonicTone(ctx, dst, sharedWet, { at: t + 0.004, midi: note, gain: 0.055 * k * eventsK, dur: 0.55, attack: 0.01, warmth: 0.78, wetSend: 0.38, rand });
				break;
			}
			case 'spark': {
				// Warm gentle ember crackles where the tail touches the terminal.
				const p = placeAt(here, t);
				for (let i = 0; i < 4; i++) crackle(p, t + rand() * 0.32, 0.45 * size(rand, 0.6, 1.8));
				break;
			}
			case 'fizz': {
				// The wet splice sizzling softly: warm filtered steam hiss + a few soft rounded sparks (never harsh static).
				const now = ctx.currentTime + LEAD;
				const p = placeAt(here, Math.max(t0, now));
				(act?.ticks ?? [0]).forEach((pop, j) => {
					const fell = t0 + pop;
					if (!o.untrimmed && now - fell > 0.1) return;
					const s0 = o.untrimmed ? fell : Math.max(fell, now);
					const kk = k * (j ? 0.55 : 0.85);
					hit(p, s0, { dur: 0.003, attack: 0.002, hp: 600, lp: 3200, gain: 0.022 * kk }, fizzRand);
					const n = Math.round(4 + 6 * kk * fizzRand());
					let c = s0 + 0.01;
					for (let i = 0; i < n; i++) {
						hit(p, c, { dur: 0.002 + 0.002 * fizzRand(), attack: 0.002, hp: 650, lp: 2400 + 1000 * fizzRand(), gain: 0.011 * kk * (1 - i / n) ** 0.7 * (0.5 + 0.5 * fizzRand()) }, fizzRand);
						c += 0.018 * (0.75 + 0.5 * fizzRand());
					}
					hit(p, s0 + 0.03, { dur: 0.16 + 0.1 * kk, attack: 0.04, hp: 1100, lp: 3400, lpTo: 1600, gain: 0.005 * kk }, fizzRand);
				});
				break;
			}
			case 'igniter':
				// The burner lit: the gas, the igniter's ticks and the catch, each on the lighting's own clock.
				if (!igniterBank) throw new Error('sound.ts: an igniter cue, but no igniter bank (SoundOpts.igniter: the bytes of static/sound/igniter.wav)');
				P.igniter.jump(here, t0 - 0.005);
				actAt(toPeak(igniterOf(sr, fireRand, igniterBank, act?.ticks ?? [], dur), IGNITER_LEVEL), P.igniter.input, t0, Math.min(1, k));
				igniterCatch = t0 + dur;
				break;
			case 'ignite': {
				// The firebox takes: a soft rush of air that darkens (unless the burner's catch was just that), and the
				// first crackles.
				if (Math.abs(t - igniterCatch) > 1.5) hit(P.fire.input, t, { dur: 0.5, attack: 0.08, hp: 80, lp: 1600, lpTo: 300, gain: 0.05 * k });
				for (let i = 0; i < 10; i++) crackle(P.fire.input, t + 0.1 + rand() ** 1.5 * 1.8, size(rand, 0.6, 3));
				break;
			}
			case 'puff':
				hit(placeAt(here, t), t, { dur: 0.18, attack: 0.04, hp: 100, lp: 900, lpTo: 300, gain: 0.03 * k });
				break;
			case 'gauge':
				hit(placeAt(here, t), t, { dur: 0.001, attack: 0.001, hp: 800, lp: 3000, gain: 0.006 * k });
				break;
			case 'tap': {
				const dst = placeAt(here, t);
				knock(dst, t, k, 900);
				clockTicks(dst, t + 0.05, 2, 0.65 * k);
				break;
			}
			case 'lamp':
				knock(placeAt(here, t), t, 0.8 * k, 450);
				break;
			case 'lid': {
				const p = P.kettle.input;
				// It rattles often while the kettle simmers: kept small and dull, a second touch only now and then.
				knock(p, t, 0.25 * k * (0.6 + 0.4 * rand()), 500);
				if (rand() < 0.35) knock(p, t + 0.03 + rand() * 0.02, 0.12 * k, 500);
				break;
			}
			case 'takeoff': {
				const p = free(t);
				p.jump(here, t - 0.005);
				p.sweep(here, to ?? here, t, 1.2);
				play(B.flutter, p.input, t, 0.05 * k, 0.95 + rand() * 0.1);
				break;
			}
			case 'land': {
				const p = free(t);
				p.jump(to ?? here, t - 0.005);
				p.sweep(to ?? here, here, t, 0.8);
				play(B.flutter, p.input, t, 0.03 * k, 1.05, 0.5);
				break;
			}
			case 'drip':
				plop(placeAt(here, t), t, k);
				break;
			case 'thorn-yelp':
			case 'thorn-whimper': {
				// The fox hurt: its recorded yelp as the thorn goes in, its whimper as it holds the paw out (softer the
				// second time, by `strength`), from the fox, on the beat's clock.
				if (!thornBank) throw new Error(`sound.ts: a ${kind} cue, but no thorn bank (SoundOpts.thorn: the bytes of static/sound/thorn.wav)`);
				const yelp = kind === 'thorn-yelp';
				const x = yelp ? thornBank.yelp : thornBank.whimper;
				actAt(toPeak(x, yelp ? THORN_LEVEL.yelp : THORN_LEVEL.whimper), P.fox.input, t0, Math.min(1, k) * (0.9 + 0.2 * thornRand()));
				break;
			}
			case 'lick': {
				// A few soft wet laps of the tongue, one every quarter second or so over the beat (two at least).
				const n = Math.max(2, Math.round(dur / 0.27));
				for (let i = 0; i < n; i++) {
					const at = t0 + (i + 0.3 * thornRand()) * Math.max(0.2, dur / n);
					if (at > t - 0.02) hit(P.fox.input, Math.max(at, t), { dur: 0.02, attack: 0.006, hp: 1300, lp: 4500, lpTo: 2500, gain: THORN_LEVEL.lick * k * (0.6 + 0.4 * thornRand()) }, thornRand);
				}
				break;
			}
			case 'thorn-tink':
				// The thorn flicked away lands where it falls.
				actAt(toPeak(tinkOf(sr, thornRand), THORN_LEVEL.tink), placeAt(here, t), t, Math.min(1, k));
				break;
			case 'bandage-wrap': {
				// The cloth wound round the paw: a soft rustle at each turn, the last drawn snug.
				const turns = Math.max(2, Math.round(dur / 0.45));
				const p = placeAt(here, t);
				for (let i = 0; i < turns; i++) {
					const at = t0 + ((i + 0.2 * thornRand()) * dur) / turns;
					const last = i === turns - 1;
					if (at > t - 0.02) hit(p, Math.max(at, t), { dur: last ? 0.06 : 0.12, attack: last ? 0.01 : 0.05, hp: 1500, lp: 5000, gain: THORN_LEVEL.wrap * k * (last ? 1.2 : 0.7 + 0.3 * thornRand()) }, thornRand);
				}
				break;
			}
			case 'sq-chatter':
			case 'sq-scold':
			case 'sq-crack': {
				// The squirrel, from where it is: a few chucks; a burst of its rattle (a piece of the recorded one, from
				// anywhere in it, as long as the burst); the nut cracked and crunched.
				if (!squirrelBank) throw new Error(`sound.ts: a ${kind} cue, but no squirrel bank (SoundOpts.squirrel: the bytes of static/sound/squirrel.wav)`);
				const g = Math.min(1, k) * (0.85 + 0.3 * squirrelRand());
				const to = placeAt(here, t);
				if (kind === 'sq-scold') {
					const len = Math.max(0.12, dur);
					const x = pieceOf(squirrelBank.scold, sr, squirrelRand() * (SQUIRREL_BANK.scold.len - len), len, 0.02);
					actAt(toPeak(x, SQUIRREL_LEVEL.scold), to, t0, g);
				} else if (kind === 'sq-chatter') actAt(toPeak(squirrelBank.chatter, SQUIRREL_LEVEL.chatter), to, t0, g);
				else actAt(toPeak(squirrelBank.crack, SQUIRREL_LEVEL.crack), to, t0, g);
				break;
			}
			case 'sq-baffle': {
				// Dull hollow metal pan knock + brief filtered-noise claw scrapes as the squirrel slips off the dome.
				const to = placeAt(here, t);
				knock(to, t0, Math.min(1, k) * 0.9, 680);
				for (let i = 0; i < 3; i++) {
					const at = t0 + 0.06 + i * 0.1;
					hit(to, at, { dur: 0.05, attack: 0.008, hp: 1600, lp: 4200, lpTo: 2400, gain: 0.014 * Math.min(1, k) * (0.85 - 0.15 * i) }, squirrelRand);
				}
				break;
			}
			case 'bandage-pull':
				// The fox tugs the bandage off with its teeth: a short cloth tug, then the slip of it coming free.
				hit(P.fox.input, t, { dur: 0.04, attack: 0.008, hp: 900, lp: 4000, gain: THORN_LEVEL.pull * k }, thornRand);
				hit(P.fox.input, t + 0.08 + 0.04 * thornRand(), { dur: 0.1, attack: 0.03, hp: 1800, lp: 5500, gain: 0.5 * THORN_LEVEL.pull * k }, thornRand);
				break;
			case 'poke-fox': {
				// Affectionate gentle F Major / Lydian felt-marimba two-note interval when the visitor pets/clicks the fox.
				const pairs: readonly [number, number][] = [
					[69, 72], // A4 -> C5
					[67, 69], // G4 -> A4
					[65, 69], // F4 -> A4
				];
				const [a, b] = pairs[Math.floor(fr() * pairs.length)]!;
				playHarmonicTone(ctx, P.fox.input, sharedWet, { at: t, midi: a, gain: 0.062 * k * eventsK, dur: 0.5, attack: 0.01, warmth: 0.76, wetSend: 0.42, rand: fr });
				playHarmonicTone(ctx, P.fox.input, sharedWet, { at: t + 0.095, midi: b, gain: 0.052 * k * eventsK, dur: 0.65, attack: 0.012, warmth: 0.8, wetSend: 0.48, rand: fr });
				break;
			}
			case 'poke-robot': {
				// Heirloom analog caretaker (~95% mute): 2 quiet brass pocket-watch ticks + tiny worn 2-note brass music-box chest chime.
				const dst = P.robot.input;
				clockTicks(dst, t, 2, 0.85 * k);
				musicBoxChime(dst, t + 0.24, 0.9 * k);
				break;
			}
			case 'robot-chime': {
				// Rare heartfelt moment (comforting the fox or finishing a build): whisper-soft brass ticks + tiny worn music-box fifth.
				const dst = P.robot.input;
				clockTicks(dst, t, 2, 0.65 * k);
				musicBoxChime(dst, t + 0.22, 0.72 * k);
				break;
			}
			case 'relay':
				break;
		}
	}

	// The page's menu: its own random stream (the scene's stays as it would be without it) and four variants of each
	// sound, made the first time one is wanted.
	const uiRand = mulberry32(((o.seed ?? 0x5eed) ^ 0x7e1a) >>> 0);
	const uiSpread = () => uiRand() + uiRand() - 1;
	let uiSet: Record<UiKind, AudioBuffer[]> | null = null;
	const uiLast: Record<UiKind, number> = { select: -1, tick: -1 };
	const uiBuffer = (kind: UiKind) => {
		uiSet ??= {
			select: [0, 1, 2, 3].map(() => monoBuffer(relayOf(ctx.sampleRate, uiRand, 'select'))),
			tick: [0, 1, 2, 3].map(() => monoBuffer(relayOf(ctx.sampleRate, uiRand, 'tick'))),
		};
		const set = uiSet[kind];
		let i = Math.floor(uiRand() * set.length);
		if (i === uiLast[kind]) i = (i + 1 + Math.floor(uiRand() * (set.length - 1))) % set.length;
		uiLast[kind] = i;
		return set[i];
	};
	const monoBuffer = (x: Float32Array<ArrayBuffer>) => {
		const b = ctx.createBuffer(1, x.length, ctx.sampleRate);
		b.copyToChannel(x, 0);
		return b;
	};
	/** The air the page moves through on a glide: noise, darkening, up in 90 ms and gone by the landing. */
	const glideAir = (t: number, glide: number) => {
		if (!bufs) return;
		const dur = glide + 0.1;
		const s = ctx.createBufferSource();
		s.buffer = bufs.noise;
		const hp = ctx.createBiquadFilter();
		hp.type = 'highpass';
		hp.frequency.value = 160;
		hp.Q.value = 0.6;
		const lp = ctx.createBiquadFilter();
		lp.type = 'lowpass';
		lp.Q.value = 0.55;
		lp.frequency.setValueAtTime(1400, t);
		lp.frequency.exponentialRampToValueAtTime(340, t + glide);
		const g = ctx.createGain();
		const rise = 0.09;
		const peak = UI_AIR * (0.85 + 0.3 * uiRand());
		const curve = new Float32Array(64);
		for (let i = 0; i < curve.length; i++) {
			const u = (i / (curve.length - 1)) * dur;
			curve[i] = peak * (u < rise ? Math.sin((Math.PI / 2) * (u / rise)) ** 2 : (1 - (u - rise) / (dur - rise)) ** 2);
		}
		g.gain.value = 0;
		g.gain.setValueCurveAtTime(curve, t, dur);
		s.connect(hp).connect(lp).connect(g).connect(uiIn);
		s.start(t, uiRand() * (bufs.noise.duration - dur - 0.1));
		s.stop(t + dur + 0.02);
		s.onended = () => g.disconnect();
	};
	function ui(kind: UiKind, glide = 0) {
		if (!live()) return;
		const t = ctx.currentTime + 0.005;
		const s = ctx.createBufferSource();
		s.buffer = uiBuffer(kind);
		s.playbackRate.value = 1 + 0.025 * uiSpread();
		const g = ctx.createGain();
		g.gain.value = (kind === 'select' ? UI_SELECT : UI_TICK) * (0.85 + 0.3 * uiRand());
		const pan = ctx.createStereoPanner();
		pan.pan.value = 0.12 * uiSpread();
		s.connect(g).connect(pan).connect(uiIn);
		s.start(t);
		s.onended = () => pan.disconnect();
		count(`ui-${kind}`);
		if (kind === 'select' && glide > 0) glideAir(t, glide);
	}

	const fade = (g: GainNode, to: number, seconds: number) => {
		const t = ctx.currentTime;
		g.gain.cancelScheduledValues(t);
		g.gain.setValueAtTime(g.gain.value, t);
		g.gain.setTargetAtTime(to, t, seconds / 3);
	};
	/** The clock runs only while something could be heard: wakes it, or stops it once every fade has ended. */
	const asleep = () => ctx.state !== 'running';
	let waking = false;
	const govern = () => {
		if (!(ctx instanceof AudioContext) || !started || ctx.state === 'closed') return;
		const wall = performance.now() / 1000;
		const p = presNow();
		applyPresence(p, 0.05);
		if (p < 5e-4) {
			if (Number.isNaN(pres.zeroSince)) pres.zeroSince = wall;
		} else pres.zeroSince = Number.NaN;
		// When running on the shared audio world, never suspend the shared AudioContext (the ambient piano uses it);
		// muteG / hideG / presG handle smooth silent fading for the scene independently.
		if (!own) return;
		const want = !muted && !hidden && (pres.target > 0 || pres.near || p >= 5e-4);
		if (want && asleep() && !waking) {
			waking = true;
			void ctx.resume().then(() => {
				waking = false;
				// Nothing queued from before: the frames and the random processes start from now.
				horizon = ctx.currentTime;
				lastFrameAt = -1;
			});
		} else if (!want && !asleep()) {
			const presenceGone = !Number.isNaN(pres.zeroSince) && wall - pres.zeroSince > ASLEEP_AFTER;
			if (wall > quietAt || presenceGone) void ctx.suspend();
		}
	};
	const governor = own || shared ? setInterval(govern, 50) : undefined;

	return {
		ctx,
		ready,
		async start() {
			if (ctx instanceof AudioContext && ctx.state !== 'running') await ctx.resume();
			await ready;
			horizon = ctx.currentTime;
			lastFrameAt = -1;
			if (!started) fade(level, MASTER, START_IN);
			started = true;
		},
		presence(p: number, near: boolean) {
			const target = clamp(p);
			if (isLive) presNow();
			pres.target = target;
			pres.near = near || target > 0;
			if (!isLive) {
				pres.mid = pres.p = target;
				applyPresence(target, 0.001);
			}
			govern();
		},
		setMuted(b: boolean) {
			if (b === muted) return;
			muted = b;
			fade(muteG, b ? 0 : 1, b ? MUTE_OUT : MUTE_IN);
			quietAt = b ? performance.now() / 1000 + MUTE_OUT + 0.1 : Number.POSITIVE_INFINITY;
			govern();
		},
		setHidden(b: boolean) {
			if (b === hidden) return;
			hidden = b;
			fade(hideG, b ? 0 : 1, b ? HIDE_OUT : HIDE_IN);
			quietAt = b ? performance.now() / 1000 + HIDE_OUT + 0.1 : muted ? quietAt : Number.POSITIVE_INFINITY;
			govern();
		},
		get awake() {
			return started && !asleep() && !waking;
		},
		frame,
		event,
		ui,
		debug() {
			const now: Record<string, number> = {};
			for (const [name, g] of Object.entries(loops)) now[name] = +g.gain.value.toFixed(4);
			return { loops: now, hits: { ...hits }, weather: last.s?.weather ?? null, presence: +pres.p.toFixed(3), state: ctx.state };
		},
		close() {
			started = false;
			unsubPiano?.();
			unsubPiano = null;
			if (governor) clearInterval(governor);
			for (const n of nodes) {
				try {
					n.stop();
				} catch {
					// already stopped
				}
			}
			if (own && ctx instanceof AudioContext) void ctx.close();
		},
	};
}

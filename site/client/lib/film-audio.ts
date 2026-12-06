/**
 * The film's sound: an epic desert score in the modern blockbuster idiom (vast, slow, inevitable), the sound of each
 * chapter's place, the scenes' effects and the sound of the camera, all made in the browser with the Web Audio API.
 * The page's CSP lets no file in from outside, so every sound is an oscillator, a buffer of noise through filters, or
 * a 9.5 s hall convolved from a generated impulse.
 *
 * The sound world: drones you feel (30 to 60 Hz, two saws a third of a hertz apart so they beat slowly, a sine under
 * them); low synth brass driven into tanh that blooms over seconds; a lone wordless female voice (formant synthesis, a
 * vibrato that grows in, portamento, grace notes from a half step above, Phrygian and Hijaz colour); a low bowed voice;
 * a worn music box; a throat drone, a choir and at the end a chant; a duduk-like reed; bowed metal; taikos and frame
 * drums with space between the hits; hand drums and a shaker in sixteenths; gong swells; reversed cymbals into each
 * landing; a Shepard rise in each flight; a heartbeat; and the BOOM (a low brass cluster, a sub drop, a taiko, a gong
 * and a pressure wave), each bigger than the last. An organ appears only hidden in the final chord.
 *
 * The story (content/film.flecs) is two lights, and the score has two themes that need each other. The ELDER's
 * (whoever showed you how): low, slow, steady, D, B, G, then A held open, on a bowed voice; alone it never comes home.
 * The SPARK's (you): A, F#, a hop back to A, then E, high, quick and a little clumsy, on a music box or the lone voice;
 * alone it never reaches D. Played together they are in counterpoint; only the end lands both on D. The cursor's tick,
 * the same click every time, opens the film and closes it, and the spark's note A5 is the first note and the last.
 * - dawn: black, the tick, and the elder's theme already there, very quiet; scenes type `hello, world` ('key'); the
 *   spark's note at 6 s; on "Someone showed you how." both themes together for the first time; joy by 9 s;
 * - fork: the elder's theme slows and stays behind, its last note hanging far away; the spark's goes on alone and
 *   turns minor (Hijaz); a heartbeat begins;
 * - storm: the lowest music, the spark's theme breaking up, the heartbeat racing; at 6.4 s the lantern goes out, true
 *   silence but the hall's tail; at 7.2 s the elder's theme alone from far away, the place now heard through a dome;
 *   on "It was you." the spark's answers, stronger than ever, and the harmony turns major;
 * - comet: "So we built blaze.": the first BOOM, fast drums, the spark's theme at full flight;
 * - spire: grandeur, a bigger BOOM, the elder's theme in the bass under the grown motif; a last thunderclap at 6.3 s
 *   breaks harmlessly on the music;
 * - peaks: wonder at night, the ostinato in canon; each device that wakes ('ignite') adds a voice;
 * - descent: home, the reunion: both themes together, warm and simple, the hush;
 * - end: the tick and the keys again, a new spark; the roles swap: the spark's theme low and steady in the elder's
 *   voice, a higher, clumsier variant above; the pull-back (B flat, C) and, on "Go make the next one.", D at last with
 *   the sub below, the voice above and the biggest BOOM; then everything falls away to the spark's note and the tick.
 *
 * Each chapter's music starts as the camera lands, then rests: the last chord holds with the ostinato and an echo of
 * its themes every few bars. Under it each place has a bed, crossfaded through each flight. Scene cues play through a
 * 24-voice pool that steals the quietest; a cue with a world position plays through an HRTF panner, the listener
 * follows the camera (`camera`), and its speed drives a wind and a rumble.
 *
 * client/lib/film-player.ts creates the score on the press that opens the film and calls it; scenes call `cue`.
 * `bun scripts/film-audio-render.ts` renders the whole film offline and prints its form and levels per chapter.
 */
import type { Vec3 } from './film-gpu';
import type { Cue } from './film-scenes';

export type Score = {
	readonly muted: boolean;
	/** Fade in (1.5 s) and start the clock; the music begins at the first `chapter`. */
	start(): void;
	/** Move to chapter `index` of `count`: after a `flight`, the change lands with the camera. */
	chapter(index: number, count: number): void;
	/** The camera starts its flight to the next chapter, landing in `seconds`. Call before `chapter`. */
	flight(seconds?: number): void;
	/** The chapter has played its captions and rests until the reader moves on. */
	settle(): void;
	/** A scene's sound; `at` is a world position (the player adds the chapter's origin). */
	cue(name: Cue, strength?: number, at?: Vec3): void;
	/** The camera this frame: the listener follows it and its speed drives the wind. */
	camera(eye: Vec3, at: Vec3, dt: number): void;
	setMuted(muted: boolean): void;
	/** Fade out (0.4 s), then close the audio context. */
	close(): void;
};

/** A note the score played, for checking the form of an offline render. */
export type Played = { t: number; part: string; inst: Inst | 'ostinato'; m: number };

/** A score with its scheduler run by hand, for an OfflineAudioContext render (no timers, no page listeners). */
export type ManualScore = Score & {
	pump(): void;
	readonly played: Played[];
	/** The glue compressor's and the limiter's gain reduction now, in dB (0 or negative). */
	reduction(): { glue: number; limit: number };
};

const BPM = 72;
const BEAT = 60 / BPM;
const STEP = BEAT / 4;
const BAR = 4 * BEAT;
const AHEAD = 0.3;
const FLIGHT = 1.25;
const VOICES = 24;
const KEY = 'bz.film.mute';
/** Level into the master chain, before the glue compressor and the limiter. */
const PRE = 0.62;
/** The levels of the BOOMs' and drums' bus and the scenes' sounds' bus. */
const HITS = 0.6;
const SFX = 0.8;
/** The spark's note: A5, the first note of the film and the last. */
const SPARK = 81;

type Inst = 'spark' | 'voice' | 'box' | 'elder' | 'far' | 'reed' | 'brass' | 'choir' | 'throat' | 'metal' | 'tick';
/** A note: beat from the landing, MIDI note, length in beats, instrument, velocity 0..1. */
type N = [beat: number, m: number, len: number, inst: Inst, vel: number];
/** A chord held for `beats` (0: until the chapter ends); `bass` 0 is none; `attack` in seconds; `level` scales its
 *  forces; `warm` leaves out the brass, the throat singers and the metal. */
type Chord = { beats: number; bass: number; notes: number[]; attack?: number; level?: number; warm?: boolean };
type Region = 'dawn' | 'fork' | 'canyon' | 'alpine' | 'ocean' | 'aurora' | 'valley' | 'space';
type Ostinato = {
	/** First beat, and the beat it stops (none: plays on). */
	from: number;
	until?: number;
	/** 0 quarters; 1 eighths; 2 with an octave above; 3 with a shaker in sixteenths; 4 sixteenths and hand drums. */
	dens: 0 | 1 | 2 | 3 | 4;
	/** The lowest note of the window the cell picks its four notes from. */
	base: number;
	vel: number;
	/** Explicit notes in place of the chord's. */
	cell?: number[];
	/** A second voice an octave up, three eighths behind. */
	canon?: boolean;
	voice: 'pulse' | 'hum' | 'box';
};
/** A drum pattern over 32 sixteenths: T taiko, t soft taiko, F frame drum, f soft frame drum, d hand drum, . rest;
 *  it plays from beat `from` to beat `until`. */
type Drums = { pat: string; level: number; from?: number; until?: number };
type Part = {
	id: string;
	chords: Chord[];
	notes: N[];
	/** A resting echo, every `every` bars once the statement is over (0: none). */
	echo: N[];
	every: number;
	/** Levels of the chord's forces: the low drone, the low brass, the throat singers, the choir, the high strings,
	 *  bowed metal, and the organ (hidden in the end's chord only). */
	drone: number;
	brass: number;
	throat: number;
	choir: number;
	strings: number;
	metal: number;
	organ: number;
	/** The choir's chant on the accents (the end, from its landing on D). */
	chant: number;
	ost: Ostinato | null;
	/** A heartbeat from `from` to `until` seconds after the landing (negative: in the flight), its rate moving from
	 *  `bpm[0]` to `bpm[1]` over that span (over 6 s when it has no end); `sigh` adds a held breath every two bars. */
	heart?: { from: number; until: number; bpm: [number, number] };
	sigh?: boolean;
	drums: Drums | null;
	/** The music bus in dB for this chapter. */
	db: number;
	/** The landing, `boomAt` seconds after the camera lands: a BOOM of this size (0: none), a taiko, a gong, and a
	 *  reversed swell and cymbal into it. */
	braam: number;
	boom: number;
	gong: number;
	riser: number;
	boomAt?: number;
	/** A BOOM on the chapter's first lightning (the storm). */
	strike?: number;
	/** The lantern goes out: true silence from `dark[0]` to `dark[1]` seconds (only the hall's tail rings on), then the
	 *  place is heard as if through a dome (low-passed) for the rest of the chapter. */
	dark?: [number, number];
	/** A last thunderclap, `clap` seconds in, that breaks harmlessly on the music (the spire). */
	clap?: number;
	/** The end: the beat it lands on D with the biggest BOOM, and the beat where all but the spark's note cuts out. */
	finale?: { land: number; cut: number };
	region: Region;
};

/** Beats in `s` seconds, for notes placed on a caption. */
const sec = (s: number) => s / BEAT;

/**
 * The two themes. The elder's: low, slow and steady, D, B, G, then A held open (I, vi, IV, V), a bowed voice; alone it
 * never comes home. The spark's: high, quick and a little clumsy, A, F#, a hop back to A, then E (5, 3, 5, 2), a music
 * box or the lone voice; alone it never reaches D. Together they are in counterpoint, the long notes under the quick
 * ones; only the end's landing on D completes both.
 */
const ELDER: [beat: number, m: number, len: number][] = [[0, 50, 3], [3, 47, 1], [4, 43, 2], [6, 45, 4]];
const SPARKS: [beat: number, m: number, len: number][] = [[0, 81, 0.5], [0.5, 78, 0.5], [1, 81, 0.3], [1.3, 76, 1.2]];
/** The elder's theme from `at`, in `inst`, `scale` times slower, `shift` semitones up. */
const elder = (at: number, inst: Inst, vel: number, scale = 1, shift = 0): N[] => ELDER.map(([b, m, l]) => [at + b * scale, m + shift, l * scale, inst, vel]);
/** The spark's theme from `at`, in `inst`, `scale` times slower, `shift` semitones up, its last note `last` beats. */
const spark = (at: number, inst: Inst, vel: number, scale = 1, shift = 0, last = 1.2): N[] =>
	SPARKS.map(([b, m, l], i) => [at + b * scale, m + shift, i === 3 ? last : l * scale, inst, vel]);

/** The harmony before the first chapter: D major, the film's home. */
const D_MAJOR: Chord = { beats: 0, bass: 38, notes: [62, 66, 69] };

const PARTS: Part[] = [
	{
		// Wonder. Black: the cursor's tick, and the elder's theme already there, very low and quiet. The spark's note at
		// 6 s; "Someone showed you how." (6.4 s): the spark's theme on a music box over the elder's A, both themes
		// together for the first time; joy by 9 s (D, the box's arpeggio, frame drums).
		id: 'dawn',
		chords: [
			{ beats: sec(6), bass: 0, notes: [] },
			{ beats: sec(9) - sec(6), bass: 33, notes: [45, 52, 57, 61, 64], attack: 2.5, level: 0.7 },
			{ beats: 0, bass: 26, notes: [50, 57, 59, 62, 64, 66, 69], attack: 1 },
		],
		notes: [
			[0, 0, 0.1, 'tick', 1], [sec(3), 0, 0.1, 'tick', 1], [sec(4), 0, 0.1, 'tick', 1], [sec(5), 0, 0.1, 'tick', 1],
			[0, 50, sec(3.3), 'elder', 0.3], [sec(3.3), 47, sec(1.6), 'elder', 0.3], [sec(4.9), 43, sec(1.5), 'elder', 0.33],
			[sec(6.4), 45, sec(2.6), 'elder', 0.42], [sec(9), 50, 4, 'elder', 0.5],
			[sec(6), SPARK, 3, 'spark', 1],
			...spark(sec(6.4), 'box', 0.6),
			...spark(sec(9), 'box', 0.7, 1, 0, 0.6), [sec(9) + 1.9, 78, 2, 'box', 0.6],
		],
		echo: [...spark(0, 'box', 0.4), ...elder(0, 'elder', 0.3)],
		every: 4,
		drone: 0.5, brass: 0, throat: 0, choir: 0.35, strings: 0.6, metal: 0, organ: 0, chant: 0,
		ost: { from: sec(9), dens: 1, base: 0, vel: 0.3, voice: 'box', cell: [74, 81, 78, 81, 76, 81] },
		drums: { pat: 'F...............f...............', level: 0.5, from: sec(9) },
		db: -4.5, braam: 0, boom: 0, gong: 0, riser: 0, region: 'dawn',
	},
	{
		// Leaving. The elder's theme slows and stays behind, its last note (G, under D minor) left hanging and far; the
		// spark's theme goes on alone, thinner (the box), then the lone voice pulls it into minor (F, then E flat over
		// D Hijaz). The heartbeat begins at 3 s, 62 creeping to 68.
		id: 'fork',
		chords: [
			{ beats: 3, bass: 26, notes: [50, 57, 62, 64, 66] },
			{ beats: 2.5, bass: 31, notes: [43, 50, 55, 59, 62] },
			{ beats: 2.9, bass: 26, notes: [38, 45, 50, 53, 57] },
			{ beats: 0, bass: 26, notes: [38, 45, 51, 54, 57] },
		],
		notes: [
			[0, 50, 3, 'elder', 0.5], [3, 47, 2.5, 'elder', 0.4], [5.5, 43, 5, 'far', 0.5],
			...spark(1, 'box', 0.45),
			[6, 69, 0.5, 'voice', 0.5], [6.5, 77, 0.6, 'voice', 0.5], [7.1, 69, 0.3, 'voice', 0.45], [7.4, 76, 1, 'voice', 0.5], [8.4, 75, 2, 'voice', 0.45],
		],
		echo: [[0, 69, 0.5, 'voice', 0.35], [0.5, 77, 0.6, 'voice', 0.35], [1.1, 69, 0.3, 'voice', 0.3], [1.4, 76, 1.5, 'voice', 0.35]],
		every: 4,
		drone: 0.7, brass: 0.2, throat: 0.3, choir: 0, strings: 0.3, metal: 0.3, organ: 0, chant: 0,
		ost: { from: 6, dens: 1, base: 50, vel: 0.35, voice: 'pulse' },
		heart: { from: 3, until: Infinity, bpm: [62, 68] }, sigh: true,
		drums: { pat: 'F.......................f.......', level: 0.5, from: 4 },
		db: 0, braam: 0, boom: 0.2, gong: 0.4, riser: 0.3, region: 'fork',
	},
	{
		// The dark night: the lowest music, D minor with a flat ninth over D1, then C minor lower still; taikos; the
		// spark's theme breaking up (A, F, then shorter and quieter, then gone); the heartbeat racing 68 to 104. At
		// 6.4 s the lantern goes out: true silence. At 7.2 s, far away and alone, the elder's theme: the lighthouse.
		// On "It was you." (10.5 s) the spark's theme answers in the voice and the box, the strongest yet, over D major.
		id: 'storm',
		chords: [
			{ beats: 4, bass: 26, notes: [38, 45, 50, 51, 53] },
			{ beats: sec(6.4) - 4, bass: 24, notes: [36, 43, 48, 51, 55] },
			{ beats: sec(10.5) - sec(6.4), bass: 0, notes: [] },
			{ beats: 0, bass: 26, notes: [50, 57, 62, 66, 69, 74], attack: 0.4, level: 0.8, warm: true },
		],
		notes: [
			[1, 69, 0.5, 'voice', 0.5], [1.5, 77, 0.4, 'voice', 0.45], [2.4, 57, 0.5, 'reed', 0.55], [2.9, 65, 1, 'reed', 0.5],
			[3.4, 69, 0.4, 'voice', 0.4], [3.8, 77, 0.25, 'voice', 0.3], [5.6, 69, 0.3, 'voice', 0.25], [sec(5.5), 78, 0.3, 'box', 0.15],
			[sec(7.2), 50, sec(2.4), 'far', 0.75], [sec(9.6), 47, sec(0.9), 'far', 0.7],
			[sec(10.5), 50, 5, 'elder', 0.7],
			...spark(sec(10.5), 'voice', 0.85, 1.2, 0, 2.5), ...spark(sec(10.5), 'box', 0.7, 1.2, 0, 2),
			[sec(10.5), 69, 4, 'choir', 0.55],
		],
		echo: [...elder(0, 'elder', 0.4), ...spark(1, 'box', 0.4)],
		every: 4,
		drone: 1, brass: 0.9, throat: 0.8, choir: 0.3, strings: 0.3, metal: 0.8, organ: 0, chant: 0,
		ost: { from: 0, until: sec(6.4), dens: 3, base: 50, vel: 0.7, voice: 'pulse' },
		heart: { from: -1.25, until: 6.4, bpm: [68, 104] },
		drums: { pat: 'T.....F.T.....F.T...F.F.T.F.F.F.', level: 1, until: sec(6.4) },
		db: 0, braam: 0, boom: 0.5, gong: 0, riser: 0.6, strike: 0.4, dark: [6.4, 7.2], region: 'ocean',
	},
	{
		// Release. "So we built blaze." (0.4 s): out of the flight's rise, the BOOM and the fast drums; the spark's theme
		// at full flight in the voice, the box and the brass, over G and then A held open.
		id: 'comet',
		chords: [
			{ beats: sec(0.4), bass: 0, notes: [] },
			{ beats: 4, bass: 31, notes: [43, 50, 55, 59, 62, 66] },
			{ beats: 2, bass: 33, notes: [45, 52, 57, 62, 64] },
			{ beats: 0, bass: 33, notes: [45, 52, 57, 61, 64] },
		],
		notes: [
			...spark(1, 'voice', 0.8, 0.8, 0, 1), ...spark(1, 'box', 0.6, 0.8, 0, 1), ...spark(1, 'brass', 0.7, 0.8, -24, 1),
			...spark(3.5, 'voice', 0.8, 0.8, 0, 1.5), ...spark(3.5, 'choir', 0.7, 0.8, 0, 1.5),
			[6, 57, 1, 'brass', 0.7], [7, 66, 1.5, 'brass', 0.75], [8.5, 64, 2, 'brass', 0.7], [6, 50, 5, 'elder', 0.6],
		],
		echo: [...spark(0, 'voice', 0.45, 0.8, 0, 1.5), ...spark(2, 'box', 0.4, 0.8)],
		every: 4,
		drone: 0.8, brass: 0.7, throat: 0.5, choir: 0.5, strings: 0.5, metal: 0, organ: 0, chant: 0,
		ost: { from: sec(0.4), dens: 4, base: 50, vel: 0.7, voice: 'pulse' },
		drums: { pat: 'T.......d.d.....F.......d.d.d...', level: 0.8, from: sec(0.4) },
		db: -2.5, braam: 0.6, boom: 0.6, gong: 0, riser: 0.8, boomAt: 0.4, region: 'canyon',
	},
	{
		// Power: the elder's theme in the bass under the spark's grown motif (A, up a sixth to F#, E) in voice, choir
		// and brass, the biggest sustained brass yet; at 6.3 s a last thunderclap breaks harmlessly on the music.
		id: 'spire',
		chords: [
			{ beats: 8, bass: 31, notes: [43, 50, 55, 59, 62, 66, 69] },
			{ beats: 0, bass: 30, notes: [42, 50, 57, 62, 64, 69] },
		],
		notes: [
			[0, 69, 2, 'voice', 0.6], [2, 78, 3, 'voice', 0.65], [5, 76, 6, 'voice', 0.6],
			[0, 69, 2, 'choir', 0.65], [2, 78, 3, 'choir', 0.75], [5, 76, 7, 'choir', 0.7],
			[0, 57, 2, 'brass', 0.7], [2, 66, 3, 'brass', 0.75], [5, 64, 7, 'brass', 0.7],
			...elder(0, 'elder', 0.6, 1.2, -12),
		],
		echo: [[0, 69, 2, 'choir', 0.4], [2, 78, 3, 'choir', 0.45], [5, 76, 4, 'choir', 0.4]],
		every: 4,
		drone: 0.9, brass: 1, throat: 0.6, choir: 0.6, strings: 0.6, metal: 0.2, organ: 0, chant: 0,
		ost: { from: 0, dens: 2, base: 55, vel: 0.7, voice: 'pulse' },
		drums: { pat: 'T...............F.......f.f.....', level: 0.8 },
		db: -3.5, braam: 0.75, boom: 0.7, gong: 0, riser: 0.8, clap: 6.3, region: 'alpine',
	},
	{
		// Wonder at night: the ostinato in canon; each device that wakes adds a voice (five, one per word).
		id: 'peaks',
		chords: [
			{ beats: 4, bass: 28, notes: [40, 47, 55, 59, 62, 66, 71] },
			{ beats: 4, bass: 35, notes: [47, 55, 59, 62, 66, 71] },
			{ beats: 4, bass: 28, notes: [40, 47, 55, 59, 62, 66, 71] },
			{ beats: 0, bass: 33, notes: [45, 52, 55, 57, 62, 64, 69, 74] },
		],
		notes: [
			...spark(0, 'box', 0.5),
			[8, 69, 1, 'voice', 0.7], [9, 78, 1.5, 'voice', 0.75], [10.5, 76, 2, 'voice', 0.7],
			[8, 69, 1, 'choir', 0.7], [9, 78, 1.5, 'choir', 0.75], [10.5, 76, 2, 'choir', 0.7],
			[9, 57, 1, 'brass', 0.6], [10, 66, 1.5, 'brass', 0.65], [11.5, 64, 2, 'brass', 0.6],
		],
		echo: [...spark(0, 'box', 0.4), [1, 57, 1, 'choir', 0.35], [2, 66, 1.5, 'choir', 0.35], [3.5, 64, 2, 'choir', 0.35]],
		every: 4,
		drone: 0.9, brass: 0.8, throat: 0.6, choir: 0.7, strings: 0.8, metal: 0.2, organ: 0, chant: 0,
		ost: { from: 0, dens: 3, base: 62, vel: 0.75, voice: 'pulse', canon: true },
		drums: { pat: 'T.......F.......T.......F.F.F.F.', level: 0.9 },
		db: -1, braam: 0, boom: 0.6, gong: 0.6, riser: 0.8, region: 'aurora',
	},
	{
		// Home, the reunion: both themes together again, simply, the elder's under the spark's (box, then the voice an
		// octave below it), D, B minor, G, A, D; the spark's last E leans over the D chord, still not home. The hush.
		id: 'descent',
		chords: [
			{ beats: 3, bass: 26, notes: [50, 57, 62, 66] },
			{ beats: 1, bass: 35, notes: [47, 54, 59, 62] },
			{ beats: 2, bass: 31, notes: [43, 50, 55, 59] },
			{ beats: 2, bass: 33, notes: [45, 52, 57, 61] },
			{ beats: 0, bass: 26, notes: [50, 57, 62, 66, 69] },
		],
		notes: [
			...elder(0, 'elder', 0.5), [8, 50, 4, 'elder', 0.5],
			...spark(0.5, 'box', 0.45),
			...spark(4, 'box', 0.45, 1, 0, 2.5), ...spark(4, 'voice', 0.4, 1, -12, 2.5),
			[8, 78, 1, 'box', 0.45], [9, 76, 2.4, 'box', 0.45], [8, 66, 1, 'voice', 0.4], [9, 64, 2.4, 'voice', 0.4],
		],
		echo: [...spark(0, 'box', 0.35), ...elder(0, 'elder', 0.35)],
		every: 4,
		drone: 0.3, brass: 0, throat: 0, choir: 0.25, strings: 0.5, metal: 0, organ: 0, chant: 0,
		ost: { from: 0.5, dens: 1, base: 0, vel: 0.3, voice: 'hum', cell: [69, 78, 76, 71, 76, 78] },
		drums: null,
		db: 0, braam: 0, boom: 0, gong: 0, riser: 0, region: 'valley',
	},
	{
		// Full circle. The tick; the keys (scenes, 0.3 to 1.5 s); a new spark: the spark's theme is now LOW and steady
		// in the elder's bowed voice, and a higher, clumsier variant dances above on the box. The pull-back (4.5 s):
		// B flat, C, the spark's theme in voice, choir and brass bent to F; on "Go make the next one." (5.0 s) it lands
		// on D at last, sub below and the voice soaring to D6 above, the biggest BOOM; then the elder's theme, the
		// spark's again, and D with the spark's A5 carried by everything. All cuts out but that note; then the cursor's
		// tick, and one last tick alone in silence.
		id: 'end',
		chords: [
			{ beats: 1.8, bass: 0, notes: [] },
			{ beats: 2.4, bass: 26, notes: [50, 57, 62, 64, 66], attack: 1.5, level: 0.3, warm: true },
			{ beats: 1.2, bass: 34, notes: [46, 53, 58, 62, 65], attack: 0.8, level: 0.6 },
			{ beats: 0.6, bass: 36, notes: [48, 55, 60, 64, 67], attack: 0.3, level: 0.85 },
			{ beats: 2, bass: 26, notes: [38, 45, 50, 54, 57, 62, 66, 69, 74] },
			{ beats: 1, bass: 35, notes: [47, 54, 59, 62, 66, 71] },
			{ beats: 1, bass: 31, notes: [43, 50, 55, 59, 62, 67] },
			{ beats: 1, bass: 33, notes: [45, 52, 57, 61, 64, 69] },
			{ beats: 0, bass: 26, notes: [38, 45, 50, 54, 57, 62, 66, 69, 74, 78, 81] },
		],
		notes: [
			[0, 0, 0.1, 'tick', 1],
			// The new spark, high and clumsy; under it the spark's theme, low and steady, in the elder's voice.
			[1.8, 93, 0.4, 'box', 0.5], [2.2, 90, 0.3, 'box', 0.45], [2.5, 93, 0.2, 'box', 0.4], [2.7, 88, 0.7, 'box', 0.5],
			[3.5, 90, 0.3, 'box', 0.45], [3.8, 93, 0.25, 'box', 0.4], [4.05, 88, 0.6, 'box', 0.45],
			[sec(1.6), 57, 1, 'elder', 0.6], [2.9, 54, 0.7, 'elder', 0.6], [3.6, 52, 0.6, 'elder', 0.6],
			// The pull-back: the spark's theme bent to F over B flat, E over C, and D at last.
			...[69, 57, 45].flatMap((o, i): N[] => [[4.2, o + 12, 0.4, i ? 'brass' : 'voice', 0.8], [4.6, o + 8, 0.4, i ? 'brass' : 'voice', 0.8], [5, o + 12, 0.4, i ? 'brass' : 'voice', 0.8], [5.4, o + 7, 0.6, i ? 'brass' : 'voice', 0.8]]),
			[4.2, 81, 0.4, 'choir', 0.8], [4.6, 77, 0.4, 'choir', 0.8], [5, 81, 0.4, 'choir', 0.8], [5.4, 76, 0.6, 'choir', 0.8],
			[6, 86, 4.5, 'voice', 1], [6, 74, 2, 'choir', 1], [6, 62, 2, 'brass', 0.95], [6, 50, 2, 'brass', 0.85],
			// The elder's theme under the spark's, both whole, into the last D.
			[6, 50, 2, 'elder', 0.85], [8, 47, 1, 'elder', 0.8], [9, 43, 1, 'elder', 0.8], [10, 45, 1, 'elder', 0.85], [11, 50, 3, 'elder', 0.9],
			[8, 59, 1, 'brass', 0.8], [9, 55, 1, 'brass', 0.8], [10, 57, 1, 'brass', 0.85], [11, 62, 3, 'brass', 0.95],
			...spark(8, 'choir', 0.9, 1, 0, 1.7), [11, 74, 3, 'choir', 1], ...spark(8, 'box', 0.7, 1, 0, 1.7), [11, 74, 3, 'box', 0.7],
			[11, SPARK, 3, 'spark', 1],
			// The cursor again, and one last tick alone.
			[sec(12.5), 0, 0.1, 'tick', 1], [sec(13.5), 0, 0.1, 'tick', 1], [sec(14.5), 0, 0.1, 'tick', 1], [sec(17), 0, 0.1, 'tick', 1],
		],
		echo: [],
		every: 0,
		drone: 1, brass: 1, throat: 0.6, choir: 1, strings: 1, metal: 0.2, organ: 0.5, chant: 1,
		ost: { from: 6, dens: 4, base: 62, vel: 0.85, voice: 'pulse', canon: true },
		drums: { pat: 'T.T.F.d.T.F.d.d.T.T.F.d.T.F.F.F.', level: 1, from: 6 },
		db: -2.5, braam: 0, boom: 0, gong: 0, riser: 0, finale: { land: 6, cut: 12.6 }, region: 'space',
	},
];

/** Peaks' five devices waking (server, desktop, GPU, firmware, neural chip): note, beats, voice, velocity. */
const WAKE: [number, number, Inst, number][] = [
	[50, 8, 'elder', 0.7],
	[57, 8, 'throat', 0.8],
	[66, 7, 'brass', 0.7],
	[74, 6, 'choir', 0.7],
	[81, 6, 'voice', 0.75],
];

/** Vowel formants (Hz) the choir moves through, one per bar. */
const VOWELS: [number, number, number][] = [[800, 1150, 2900], [450, 800, 2830], [800, 1150, 2900], [325, 700, 2530], [530, 1840, 2480]];
/** The ostinato's six-note cell, an index into four notes: against an eight-note bar it shifts by two each bar. */
const CELL = [0, 3, 2, 3, 1, 3];
/** Accents of the eighths in a bar, 3-3-2. */
const ACCENT = [1, 0, 0, 1, 0, 0, 1, 0];

/** The shortest gap between two of one cue, so a scene calling every frame stays musical. */
const GAP: Partial<Record<Cue, number>> = { tick: 0.045, clack: 0.03, spark: 0.06, servo: 0.12, swish: 0.07, chime: 0.09, pulse: 0.14, thud: 0.08, lightning: 0.4, thunder: 1.2, launch: 0.6, arrive: 0.6, ignite: 0.8 };

const clamp = (x: number, a = 0, b = 1) => (x < a ? a : x > b ? b : x);
const mtof = (m: number) => 440 * 2 ** ((m - 69) / 12);

function mulberry32(seed: number): () => number {
	let a = seed | 0;
	return () => {
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

/** A note's sub octave in 27..54 Hz. */
function subOf(m: number): number {
	let s = m;
	while (mtof(s) > 54) s -= 12;
	while (mtof(s) < 27) s += 12;
	return s;
}

function noiseBuffer(ctx: BaseAudioContext, seconds: number, rand: () => number): AudioBuffer {
	const n = Math.floor(ctx.sampleRate * seconds);
	const buf = ctx.createBuffer(2, n, ctx.sampleRate);
	for (let c = 0; c < 2; c++) {
		const d = buf.getChannelData(c);
		for (let i = 0; i < n; i++) d[i] = rand() * 2 - 1;
	}
	return buf;
}

/** A dark hall: 35 ms predelay, early reflections off near walls, a 120 ms bloom, a decay to -60 dB at 90% of
 *  `seconds` that darkens as it goes, decorrelated channels for width, and unit energy per channel. */
function hall(ctx: BaseAudioContext, seconds: number, rand: () => number): AudioBuffer {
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
function softClip(): Float32Array<ArrayBuffer> {
	const n = 4096;
	const c = new Float32Array(n);
	for (let i = 0; i < n; i++) {
		const x = (i / (n - 1)) * 2 - 1;
		const a = Math.abs(x);
		c[i] = Math.sign(x) * (a < 0.8 ? a : 0.8 + 0.15 * Math.tanh((a - 0.8) / 0.15));
	}
	return c;
}

/** tanh with `drive`, for the BRAAAM's brass. */
function saturate(drive: number): Float32Array<ArrayBuffer> {
	const n = 2048;
	const c = new Float32Array(n);
	for (let i = 0; i < n; i++) c[i] = Math.tanh((((i / (n - 1)) * 2 - 1) * drive)) / Math.tanh(drive);
	return c;
}

/** An organ stop as one waveform on the 16' pitch (half the note's frequency): [harmonic, amplitude] pairs. 8' is
 *  harmonic 2, 4' is 4, 2 2/3' is 6, 2' is 8, the mixtures 12, 16 and 24. */
function stop(ctx: BaseAudioContext, ranks: [number, number][]): PeriodicWave {
	const n = Math.max(...ranks.map((r) => r[0])) + 1;
	const real = new Float32Array(n);
	const imag = new Float32Array(n);
	for (const [h, a] of ranks) imag[h] = (imag[h] ?? 0) + a;
	return ctx.createPeriodicWave(real, imag);
}

/** The organ hidden in the end's chord: a principal chorus (16', 8', 4', 2') as one waveform on the 16' pitch. */
function principal(ctx: BaseAudioContext): PeriodicWave {
	return stop(ctx, [[1, 0.42], [3, 0.06], [2, 1], [4, 0.3], [6, 0.12], [4, 0.5], [8, 0.14], [8, 0.26], [16, 0.06]]);
}

type Layer = { gains: GainNode[]; srcs: AudioScheduledSourceNode[]; chord: Chord; sub: GainNode };
type Bed = { out: GainNode; srcs: AudioScheduledSourceNode[] };
type Voice = { out: GainNode; level: number; t0: number; end: number; srcs: AudioScheduledSourceNode[]; nodes: AudioNode[] };
type Srcs = AudioScheduledSourceNode[];

class Engine implements ManualScore {
	muted: boolean;
	readonly played: Played[] = [];
	private readonly ctx: BaseAudioContext;
	private readonly live: AudioContext | null;
	private readonly rand: () => number;
	private readonly noise: AudioBuffer;
	private readonly organWave: PeriodicWave;
	private readonly drive: Float32Array<ArrayBuffer>;
	private readonly pre: GainNode;
	private readonly fade: GainNode;
	private readonly mute: GainNode;
	private readonly glue: DynamicsCompressorNode;
	private readonly limit: DynamicsCompressorNode;
	private readonly music: GainNode;
	private readonly hits: GainNode;
	/** The spark's note: straight to the master, so the end's cut leaves it alone. */
	private readonly lone: GainNode;
	private readonly sfx: GainNode;
	private readonly amb: GainNode;
	private readonly dome: BiquadFilterNode;
	private readonly wet: GainNode;
	private readonly ret: GainNode;
	/** The chord's drone-free forces (brass, throat singers, metal, organ), widened into the music and the hall. */
	private readonly chordBus: GainNode;
	private readonly padIn: BiquadFilterNode;
	private readonly padLevel: GainNode;
	private readonly choirIn: GainNode;
	private readonly choirLevel: GainNode;
	private readonly formants: BiquadFilterNode[] = [];
	private readonly bassBus: GainNode;
	private readonly wind: GainNode;
	private readonly windFilter: BiquadFilterNode;
	private readonly rumble: GainNode;
	private readonly beds: AudioScheduledSourceNode[] = [];
	private queue: { t: number; run: (t: number) => void }[] = [];
	private layer: Layer | null = null;
	private bed: Bed | null = null;
	private bedRegion: Region | null = null;
	private part: Part | null = null;
	private index = 0;
	private t0 = 0;
	private nextEcho = Infinity;
	private echoes = 0;
	private nextT = 0;
	private flightAt = -1;
	private landAt = -1;
	private rise: GainNode | null = null;
	private settledAt: number | null = null;
	private nextThunder = 0;
	private nextBird = 0;
	private started = false;
	private closed = false;
	private paused = false;
	private timer: ReturnType<typeof setInterval> | 0 = 0;
	private voices: Voice[] = [];
	private readonly lastCue = new Map<string, number>();
	/** The last note of each melodic line, for portamento into the next. */
	private readonly lastLine = new Map<string, { m: number; end: number }>();
	private lastEye: Vec3 | null = null;
	private speed = 0;
	private chimeAt = 0;
	/** How many of peaks' five devices have woken. */
	private woken = 0;
	/** The storm's lightning has brought its BOOM. */
	private struck = false;
	/** The next heartbeat (Infinity: none). */
	private nextHeart = Infinity;
	private readonly undo: (() => void)[] = [];

	constructor(ctx: BaseAudioContext, o: { live: AudioContext | null; muted: boolean; seed: number }) {
		this.ctx = ctx;
		this.live = o.live;
		this.muted = o.muted;
		this.rand = mulberry32(o.seed);
		this.noise = noiseBuffer(ctx, 4, this.rand);
		this.organWave = principal(ctx);
		this.drive = saturate(2.5);

		// Master: pre -> fade -> mute -> glue -> limiter -> trim -> soft clip -> out. The glue barely acts (a high
		// threshold and a low ratio, since Chrome adds makeup gain); the limiter catches the hits with a slow release.
		this.pre = this.gain(PRE);
		this.fade = this.gain(0);
		this.mute = this.gain(o.muted ? 0 : 1);
		this.glue = this.comp(-14, 10, 1.6, 0.05, 0.6);
		this.limit = this.comp(-4, 0, 20, 0.003, 0.35);
		const trim = this.gain(0.86);
		const clip = ctx.createWaveShaper();
		clip.curve = softClip();
		clip.oversample = '2x';
		this.pre.connect(this.fade).connect(this.mute).connect(this.glue).connect(this.limit).connect(trim).connect(clip).connect(ctx.destination);

		this.music = this.gain(1);
		this.music.connect(this.pre);
		this.hits = this.gain(HITS);
		this.hits.connect(this.pre);
		this.lone = this.gain(1);
		this.lone.connect(this.pre);
		// The place and the scenes' sounds pass through the dome: a low-pass, open (20 kHz) until the storm's turn.
		this.dome = this.filter('lowpass', 20000, 0.5);
		this.dome.connect(this.pre);
		this.sfx = this.gain(SFX);
		this.sfx.connect(this.dome);
		this.amb = this.gain(1);
		this.amb.connect(this.dome);
		// The hall, fed above 120 Hz so the drones and the subs stay dry and tight.
		this.wet = this.gain(1);
		const hp = this.filter('highpass', 120, 0.6);
		const verb = ctx.createConvolver();
		verb.normalize = false;
		verb.buffer = hall(ctx, 9.5, this.rand);
		this.ret = this.gain(1);
		this.wet.connect(hp).connect(verb).connect(this.ret).connect(this.pre);

		this.chordBus = this.gain(1);
		this.widen(this.chordBus, this.music, 0.9);
		// Strings: the chord's saws through a low-pass two slow LFOs keep breathing.
		this.padIn = this.filter('lowpass', 1400, 0.7);
		this.padLevel = this.gain(0);
		this.padIn.connect(this.padLevel);
		this.lfo(1 / 23, 300, this.padIn.frequency);
		this.lfo(1 / 37, 200, this.padIn.frequency);
		this.widen(this.padLevel, this.music, 0.8);
		// Choir: the same saws through three vowel formants that move bar by bar.
		this.choirIn = this.gain(1);
		this.choirLevel = this.gain(0);
		const [v0] = VOWELS;
		[1, 0.6, 0.28].forEach((g, i) => {
			const f = this.filter('bandpass', v0?.[i] ?? 800, [7, 9, 12][i] ?? 8);
			const fg = this.gain(g * 4.5);
			this.choirIn.connect(f).connect(fg).connect(this.choirLevel);
			this.formants.push(f);
		});
		this.widen(this.choirLevel, this.music, 1.1);
		this.bassBus = this.gain(1);
		this.bassBus.connect(this.music);

		// The camera: wind and a low rumble that follow its speed.
		const wn = this.noiseSrc();
		this.windFilter = this.filter('bandpass', 400, 0.6);
		this.wind = this.gain(0);
		wn.connect(this.windFilter).connect(this.wind).connect(this.sfx);
		this.send(this.wind, 0.3);
		const rn = this.noiseSrc();
		const rf = this.filter('lowpass', 90, 0.9);
		this.rumble = this.gain(0);
		rn.connect(rf).connect(this.rumble).connect(this.sfx);
		this.beds.push(wn, rn);
	}

	reduction(): { glue: number; limit: number } {
		return { glue: this.glue.reduction, limit: this.limit.reduction };
	}

	// Node helpers.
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
	/** One organ pipe: the principal's waveform on the 16' pitch of MIDI note `m`. */
	private pipe(m: number, cents: number): OscillatorNode {
		const o = this.ctx.createOscillator();
		o.setPeriodicWave(this.organWave);
		o.frequency.value = mtof(m) / 2;
		o.detune.value = cents;
		return o;
	}
	private pan(v: number): StereoPannerNode {
		const p = this.ctx.createStereoPanner();
		p.pan.value = clamp(v, -1, 1);
		return p;
	}
	private comp(threshold: number, knee: number, ratio: number, attack: number, release: number): DynamicsCompressorNode {
		const c = this.ctx.createDynamicsCompressor();
		c.threshold.value = threshold;
		c.knee.value = knee;
		c.ratio.value = ratio;
		c.attack.value = attack;
		c.release.value = release;
		return c;
	}
	/** A sine LFO into `p`, kept with `into`'s sources (the film's beds by default). */
	private lfo(hz: number, depth: number, p: AudioParam, into: AudioScheduledSourceNode[] = this.beds): OscillatorNode {
		const o = this.osc('sine', hz);
		const g = this.gain(depth);
		o.connect(g).connect(p);
		into.push(o);
		return o;
	}
	/** A slow random walk into `p`: the noise buffer read at `hz` samples a second, linearly interpolated. */
	private drift(hz: number, depth: number, p: AudioParam, into: AudioScheduledSourceNode[]): void {
		const s = this.ctx.createBufferSource();
		s.buffer = this.noise;
		s.loop = true;
		s.playbackRate.value = hz / this.ctx.sampleRate;
		const g = this.gain(depth);
		s.connect(g).connect(p);
		into.push(s);
	}
	private send(from: AudioNode, amt: number): void {
		const g = this.gain(amt);
		from.connect(g).connect(this.wet);
	}
	/** Into `to` with the right side 13 ms late, and into the cathedral. */
	private widen(from: AudioNode, to: AudioNode, wet: number): void {
		const split = this.ctx.createChannelSplitter(2);
		const merge = this.ctx.createChannelMerger(2);
		const haas = this.ctx.createDelay(0.05);
		haas.delayTime.value = 0.013;
		from.connect(split);
		split.connect(merge, 0, 0);
		split.connect(haas, 1).connect(merge, 0, 1);
		merge.connect(to);
		this.send(merge, wet);
	}
	private noiseSrc(): AudioBufferSourceNode {
		const s = this.ctx.createBufferSource();
		s.buffer = this.noise;
		s.loop = true;
		return s;
	}
	private begin(s: AudioScheduledSourceNode, t: number): void {
		if (s instanceof AudioBufferSourceNode) s.start(t, this.rand() * 3);
		else s.start(t);
	}
	/** Start sources at `t`, stop them at `end`, and disconnect `nodes` once they have ended. */
	private run(srcs: AudioScheduledSourceNode[], nodes: AudioNode[], t: number, end: number): void {
		for (const s of srcs) {
			this.begin(s, t);
			s.stop(end);
		}
		const first = srcs[0];
		if (first) first.onended = () => {
			for (const n of [...srcs, ...nodes]) n.disconnect();
		};
	}
	/** 0, up to `peak` in `attack`, then towards 0 with time constant `tau`. */
	private env(g: GainNode, t: number, peak: number, attack: number, tau: number): GainNode {
		g.gain.setValueAtTime(0, t);
		g.gain.linearRampToValueAtTime(peak, t + attack);
		g.gain.setTargetAtTime(0, t + attack, tau);
		return g;
	}
	private at(t: number, run: (t: number) => void): void {
		this.queue.push({ t, run });
	}
	/** Hold a param where it is now, then move it towards `v` from `t`. */
	private glide(p: AudioParam, v: number, t: number, tau: number): void {
		const now = this.ctx.currentTime;
		p.cancelScheduledValues(now);
		p.setValueAtTime(p.value, now);
		p.setTargetAtTime(v, Math.max(now, t), tau);
	}

	start(): void {
		if (this.started || this.closed) return;
		this.started = true;
		const now = this.ctx.currentTime;
		this.fade.gain.setValueAtTime(0, now);
		this.fade.gain.linearRampToValueAtTime(1, now + 1.5);
		for (const s of this.beds) this.begin(s, now);
		const live = this.live;
		if (!live) return;
		if (this.muted) void live.suspend();
		else void live.resume();
		this.timer = setInterval(() => this.pump(), 40);
		// A context made without the reader's press (the `#watch` link) starts suspended: wake it on the first press.
		const wake = () => {
			if (!this.muted && !this.paused && !this.closed && live.state === 'suspended') void live.resume();
		};
		const onVis = () => {
			this.paused = document.hidden;
			if (this.paused) void live.suspend();
			else wake();
		};
		document.addEventListener('pointerdown', wake, true);
		document.addEventListener('keydown', wake, true);
		document.addEventListener('visibilitychange', onVis);
		this.undo.push(() => {
			document.removeEventListener('pointerdown', wake, true);
			document.removeEventListener('keydown', wake, true);
			document.removeEventListener('visibilitychange', onVis);
		});
	}

	pump(): void {
		if (this.closed || !this.part) return;
		const now = this.ctx.currentTime;
		const horizon = now + AHEAD;
		if (this.queue.length) {
			const due = this.queue.filter((e) => e.t < horizon).sort((a, b) => a.t - b.t);
			this.queue = this.queue.filter((e) => e.t >= horizon);
			for (const e of due) e.run(Math.max(e.t, now + 0.005));
		}
		this.beat(now, horizon);
		if (this.nextT < now) this.nextT = this.t0 + Math.ceil((now - this.t0) / STEP) * STEP;
		while (this.nextT < horizon) {
			this.step(Math.round((this.nextT - this.t0) / STEP), this.nextT);
			this.nextT += STEP;
		}
	}

	/** The heartbeats due before `horizon`: its rate creeps from `bpm[0]` to `bpm[1]` across the part's span. */
	private beat(now: number, horizon: number): void {
		const h = this.part?.heart;
		if (!h) return;
		const a = this.t0 + h.from;
		const b = this.t0 + h.until;
		if (this.nextHeart === Infinity) this.nextHeart = Math.max(now + 0.02, a);
		while (this.nextHeart < horizon) {
			const t = this.nextHeart;
			if (t >= b) {
				this.nextHeart = b + 1e9;
				return;
			}
			const x = clamp((t - a) / (Number.isFinite(h.until) ? h.until - h.from : 6));
			const bpm = h.bpm[0] + (h.bpm[1] - h.bpm[0]) * x;
			this.heart(t, 1 + x);
			this.nextHeart = t + 60 / bpm;
		}
	}

	/** 1 while a chapter plays; once it rests, slowly down to 0.45 over minutes. */
	private restAt(t: number): number {
		return this.settledAt === null ? 1 : Math.max(0.45, 0.85 - Math.max(0, t - this.settledAt) / 400);
	}

	/** One sixteenth: the heartbeat, the drums, the chant, the ostinato, the choir's vowel, the resting echoes and the
	 *  place's events. */
	private step(k: number, t: number): void {
		const p = this.part;
		if (!p) return;
		const s = ((k % 16) + 16) % 16;
		if (p.sigh && p.heart && t >= this.t0 + p.heart.from && ((k % 32) + 32) % 32 === 0) {
			this.breathe(t, true);
			this.breathe(t + 1.5, false);
		}
		if (k < 0) return;
		if (s === 0) {
			const v = VOWELS[(k / 16) % VOWELS.length] ?? [800, 1150, 2900];
			this.formants.forEach((f, i) => f.frequency.setTargetAtTime(v[i] ?? 800, t, 0.9));
		}
		const flying = t >= this.flightAt && t < this.landAt - 0.02;
		if (flying) return;
		const beat = k / 4;
		if (p.finale && beat >= p.finale.cut) return;
		const rest = this.restAt(t);
		const d = p.drums;
		if (d && beat >= (d.from ?? 0) - 1e-6 && beat < (d.until ?? Infinity)) {
			const n = d.pat.length;
			this.drum(d.pat[k % n] ?? '.', t, d.level * rest);
		}
		if (p.chant > 0 && beat >= (p.finale?.land ?? 0) && k % 2 === 0 && ACCENT[(k / 2) % 8] === 1) this.chant(t, p.chant * rest);
		const o = p.ost;
		if (o && beat >= o.from - 1e-6 && beat < (o.until ?? Infinity)) this.ostinato(o, k, t, rest);
		if (t >= this.nextEcho && s === 0) {
			// Echoes thin out: after a minute of rest, one in two is skipped.
			const skip = this.settledAt !== null && t - this.settledAt > 60 && this.echoes % 2 === 1;
			if (!skip) for (const n of p.echo) this.at(t + n[0] * BEAT, (tt) => this.note(tt, n[1], n[2], n[3], n[4] * (0.7 + 0.3 * rest)));
			this.echoes++;
			this.nextEcho = t + p.every * BAR;
		}
		if (p.region === 'ocean' && t >= this.nextThunder) {
			this.thunder(t, 0.25 + this.rand() * 0.35, false, this.amb, this.rand() * 1.6 - 0.8);
			this.nextThunder = t + 6 + this.rand() * 9;
		}
		if (p.region === 'valley' && t >= this.nextBird) {
			this.bird(t);
			this.nextBird = t + 1.5 + this.rand() * 4;
		}
	}

	/** The four notes the ostinato's cell picks from: the chord's tones in an octave and a half above `base`. */
	private ostNotes(o: Ostinato): number[] {
		const c = this.layer?.chord;
		if (!c) return [];
		const pcs = new Set([...c.notes, ...(c.bass ? [c.bass] : [])].map((m) => m % 12));
		const all: number[] = [];
		for (let m = o.base; m < o.base + 17; m++) if (pcs.has(m % 12)) all.push(m);
		if (all.length <= 4) return all;
		const n = all.length;
		return [all[0], all[Math.floor(n / 3)], all[Math.floor((2 * n) / 3)], all[n - 1]].filter((m): m is number => m !== undefined);
	}

	private ostinato(o: Ostinato, k: number, t: number, rest: number): void {
		const sixteenth = k % 2 === 1;
		const e = Math.floor(k / 2);
		const accent = !sixteenth && ACCENT[e % 8] === 1;
		if (o.dens >= 3) this.shake(t, accent || k % 4 === 0, o.vel * rest, this.music);
		if (o.dens >= 4 && accent) this.handDrum(t, e % 8 === 0, 0.5 * o.vel * rest, this.music);
		if (sixteenth && o.dens < 4) return;
		if (o.dens === 0 && k % 4 !== 0) return;
		const vel = o.vel * rest * (accent ? 1 : 0.68) * (sixteenth ? 0.5 : 1);
		const pick = (i: number): number | undefined => {
			if (o.cell) return o.cell[((i % o.cell.length) + o.cell.length) % o.cell.length];
			const ns = this.ostNotes(o);
			return ns[(CELL[((i % CELL.length) + CELL.length) % CELL.length] ?? 0) % Math.max(1, ns.length)];
		};
		const m = pick(e);
		if (m === undefined) return;
		if (sixteenth) {
			this.pulseNote(t, m + 12, vel, 0.4);
			return;
		}
		this.played.push({ t, part: this.part?.id ?? '', inst: 'ostinato', m });
		if (o.voice === 'hum') this.hum(t, m, STEP * 2.6, vel);
		else if (o.voice === 'box') this.box(t, m, STEP * 2, vel);
		else this.pulseNote(t, m, vel, e % 2 ? 0.3 : -0.3);
		if (o.dens >= 2) this.pulseNote(t, m + 12, 0.4 * vel, e % 2 ? -0.5 : 0.5);
		if (o.canon) {
			const c = pick(e - 3);
			if (c !== undefined) this.pulseNote(t, c + 12, 0.55 * vel, e % 2 ? -0.7 : 0.7);
		}
	}

	// Instruments.
	private note(t: number, m: number, len: number, inst: Inst, vel: number): void {
		this.played.push({ t, part: this.part?.id ?? '', inst, m });
		const d = len * BEAT;
		if (inst === 'tick') this.tick(t, vel);
		else if (inst === 'spark') this.sing(t, m, d, vel, true);
		else if (inst === 'voice') this.sing(t, m, d, vel, false);
		else if (inst === 'box') this.box(t, m, d, vel);
		else if (inst === 'elder' || inst === 'far') this.elder(t, m, d, vel, inst === 'far');
		else if (inst === 'reed') this.reed(t, m, d, vel);
		else if (inst === 'brass') this.brass(t, m, d, vel);
		else if (inst === 'choir') this.choirLine(t, m, d, vel);
		else if (inst === 'throat') this.throatNote(t, m, d, vel);
		else this.metalNote(t, m, d, vel);
	}

	/** The previous note of `line` if this one follows it closely: the pitch slides from there. */
	private follow(line: string, t: number, m: number, d: number): number | null {
		const prev = this.lastLine.get(line);
		this.lastLine.set(line, { m, end: t + d });
		return prev && t >= prev.end - 0.3 && t - prev.end < 0.2 && prev.m !== m ? prev.m : null;
	}

	/** A note's pitch path: a slide from the last note, or a grace note a half step above on a long note (the Hijaz
	 *  and Phrygian colour), or, for the spark, a breath under the pitch rising into it. */
	private path(fr: AudioParam, t: number, m: number, from: number | null, grace: boolean, spark: boolean): void {
		const f = mtof(m);
		if (from !== null) {
			fr.setValueAtTime(mtof(from), t);
			fr.exponentialRampToValueAtTime(f, t + 0.1);
		} else if (grace) {
			fr.setValueAtTime(mtof(m + 1), t);
			fr.setValueAtTime(mtof(m + 1), t + 0.08);
			fr.exponentialRampToValueAtTime(f, t + 0.15);
		} else if (spark) {
			fr.setValueAtTime(f * 0.992, t);
			fr.setTargetAtTime(f, t, 0.25);
		} else fr.setValueAtTime(f, t);
	}

	/** The lone female voice, wordless: a saw through an open "ah" and a sine for the body, a breath, a vibrato that
	 *  grows in, portamento and grace notes. The spark is the same voice, purer, slower and alone on its own bus. */
	private sing(t: number, m: number, d: number, vel: number, spark: boolean): void {
		const f = mtof(m);
		const from = spark ? null : this.follow('voice', t, m, d);
		const grace = !spark && from === null && d >= 1.4 * BEAT;
		const saw = this.osc('sawtooth', f);
		const sine = this.osc('sine', f);
		for (const o of [saw, sine]) this.path(o.frequency, t, m, from, grace, spark);
		const vib = this.osc('sine', spark ? 4.8 : 5.4);
		const vd = this.gain(0);
		const v0 = t + (spark ? 0.9 : 0.35);
		vd.gain.setValueAtTime(0, t);
		vd.gain.setValueAtTime(0, v0);
		vd.gain.linearRampToValueAtTime(spark ? 16 : 28, v0 + (spark ? 1.4 : 0.8));
		vib.connect(vd);
		vd.connect(saw.detune);
		vd.connect(sine.detune);
		const voc = this.gain(1);
		const sg = this.gain(spark ? 0.18 : 1);
		saw.connect(sg);
		const nodes: AudioNode[] = [vd, voc, sg];
		for (const [ff, q, g] of [[850, 9, 1], [1250, 11, 0.45], [2850, 14, 0.3], [3500, 16, 0.15]] as const) {
			const bp = this.filter('bandpass', ff, q);
			const bg = this.gain(g * 5);
			sg.connect(bp).connect(bg).connect(voc);
			nodes.push(bp, bg);
		}
		const body = this.gain(spark ? 1 : f > 600 ? 0.6 : 0.3);
		sine.connect(body).connect(voc);
		const n = this.noiseSrc();
		const nb = this.filter('bandpass', 2600, 0.8);
		const ng = this.gain(0);
		ng.gain.setValueAtTime(0, t);
		ng.gain.linearRampToValueAtTime(spark ? 0.03 : 0.05, t + 0.06);
		ng.gain.setTargetAtTime(spark ? 0.008 : 0.012, t + 0.1, 0.3);
		n.connect(nb).connect(ng).connect(voc);
		const out = this.gain(0);
		const peak = (spark ? 0.011 : 0.03) * vel;
		const att = spark ? 0.7 : from !== null ? 0.05 : 0.12;
		const hold = t + Math.max(att, d);
		out.gain.setValueAtTime(0, t);
		out.gain.linearRampToValueAtTime(peak, t + att);
		out.gain.setValueAtTime(peak, hold);
		out.gain.setTargetAtTime(0, hold, spark ? 1.6 : 0.3);
		voc.connect(out);
		const p = this.pan(spark ? 0 : 0.1);
		const w = this.gain(spark ? 2 : 1.3);
		out.connect(p).connect(spark ? this.lone : this.music);
		p.connect(w).connect(this.wet);
		this.run([saw, sine, vib, n], [...nodes, body, nb, ng, out, p, w], t, hold + (spark ? 12 : 3));
	}

	/** The cursor's tick: a soft click, dry but for a breath of hall, exactly the same every time (no randomness), so
	 *  the last tick of the film is the first. On the spark's bus, so the end's cut leaves it. */
	private tick(t: number, vel: number): void {
		const n = this.ctx.createBufferSource();
		n.buffer = this.noise;
		const bp = this.filter('bandpass', 2600, 1.2);
		const ng = this.env(this.gain(0), t, 0.16 * vel, 0.0008, 0.004);
		const o = this.osc('sine', 1250);
		const og = this.env(this.gain(0), t, 0.035 * vel, 0.001, 0.012);
		const out = this.gain(1);
		const w = this.gain(0.25);
		n.connect(bp).connect(ng).connect(out);
		o.connect(og).connect(out);
		out.connect(this.lone);
		out.connect(w).connect(this.wet);
		n.start(t, 0.5);
		n.stop(t + 0.15);
		o.start(t);
		o.stop(t + 0.15);
		n.onended = () => {
			for (const x of [n, o, bp, ng, og, out, w]) x.disconnect();
		};
	}

	/** A key of a real keyboard, close and dry: the click down, the thock of the keycap and the click back up, each a
	 *  little different, as real typing is. */
	private key(t: number, s: number): void {
		const r = this.rand;
		const v = this.voice(0.15 * s, 0.3, undefined, 0);
		const n = this.noiseSrc();
		const down = this.filter('bandpass', 2800 + r() * 1800, 2);
		const dg = this.env(this.gain(0), t, (0.1 + 0.05 * r()) * s, 0.0005, 0.004);
		const f = 190 + r() * 70;
		const o = this.osc('sine', f);
		o.frequency.setValueAtTime(f, t);
		o.frequency.exponentialRampToValueAtTime(f * 0.7, t + 0.03);
		const og = this.env(this.gain(0), t, (0.06 + 0.03 * r()) * s, 0.001, 0.018);
		const up = this.filter('bandpass', 4200 + r() * 1500, 2.5);
		const tu = t + 0.07 + r() * 0.04;
		const ug = this.env(this.gain(0), tu, (0.03 + 0.02 * r()) * s, 0.0005, 0.003);
		const p = this.pan((r() - 0.5) * 0.3);
		n.connect(down).connect(dg).connect(p);
		n.connect(up).connect(ug).connect(p);
		o.connect(og).connect(p);
		p.connect(v.out);
		this.track(v, [n, o], [down, dg, og, up, ug, p], t, t + 0.25);
	}

	/** A music box, a little worn: a tine's partials (1, 2, 5.4, 8.9), each dying faster than the one below, twice,
	 *  7 cents apart, with a slow wow: the colour of a memory. */
	private box(t: number, m: number, d: number, vel: number): void {
		const f = mtof(m);
		const out = this.gain(0);
		const peak = 0.045 * vel;
		out.gain.setValueAtTime(0, t);
		out.gain.linearRampToValueAtTime(peak, t + 0.003);
		out.gain.setTargetAtTime(0, t + 0.003, Math.min(1.4, 0.35 + d * 0.6));
		const srcs: AudioScheduledSourceNode[] = [];
		const nodes: AudioNode[] = [out];
		const wow = this.osc('sine', 0.55);
		const wd = this.gain(5);
		wow.connect(wd);
		srcs.push(wow);
		nodes.push(wd);
		for (const c of [-3.5, 3.5])
			[[1, 1, 3], [2, 0.18, 0.5], [5.4, 0.06, 0.12], [8.9, 0.03, 0.05]].forEach(([r = 1, a = 1, tau = 1]) => {
				const o = this.osc('sine', f * r);
				o.detune.value = c;
				wd.connect(o.detune);
				const g = this.env(this.gain(0), t, a * 0.5, 0.002, tau);
				o.connect(g).connect(out);
				srcs.push(o);
				nodes.push(g);
			});
		const p = this.pan(clamp((m - 81) / 18, -0.6, 0.6));
		const w = this.gain(0.9);
		out.connect(p).connect(this.music);
		p.connect(w).connect(this.wet);
		nodes.push(p, w);
		this.run(srcs, nodes, t, t + 5);
	}

	/** The elder: a low bowed voice, three saws a few cents apart through a warm low-pass and an "oo" body, a sine an
	 *  octave below, a slow bow and a vibrato that grows in. `far`: across the water, mostly hall, dull and wide. */
	private elder(t: number, m: number, d: number, vel: number, far: boolean): void {
		const f = mtof(m);
		const sum = this.gain(0.33);
		const srcs: AudioScheduledSourceNode[] = [];
		for (const c of [-6, 0, 6]) {
			const o = this.osc('sawtooth', f);
			o.detune.value = c;
			o.connect(sum);
			srcs.push(o);
		}
		const vib = this.osc('sine', 4.4);
		const vd = this.gain(0);
		vd.gain.setValueAtTime(0, t + 0.6);
		vd.gain.linearRampToValueAtTime(7, t + 1.6);
		vib.connect(vd);
		for (const o of srcs) if (o instanceof OscillatorNode) vd.connect(o.detune);
		srcs.push(vib);
		const att = far ? 1.6 : 0.7;
		const lp = this.filter('lowpass', 350, 0.7);
		lp.frequency.setValueAtTime(350, t);
		lp.frequency.linearRampToValueAtTime(far ? 520 : 650 + 500 * vel, t + att);
		const body = this.filter('peaking', 300, 1.2);
		body.gain.value = 4;
		const sub = this.osc('sine', f / 2);
		const sg = this.gain(0.35);
		sub.connect(sg);
		srcs.push(sub);
		const out = this.gain(0);
		const peak = 0.05 * vel;
		const hold = t + Math.max(att, d);
		out.gain.setValueAtTime(0, t);
		out.gain.linearRampToValueAtTime(peak, t + att);
		out.gain.setValueAtTime(peak, hold);
		out.gain.setTargetAtTime(0, hold, far ? 1.2 : 0.7);
		sum.connect(lp).connect(body).connect(out);
		sg.connect(out);
		const dry = this.gain(far ? 0.12 : 1);
		const w = this.gain(far ? 3.2 : 1.1);
		this.widen(out, dry, 0);
		dry.connect(this.music);
		out.connect(w).connect(this.wet);
		this.run(srcs, [vd, sum, lp, body, sg, out, dry, w], t, hold + 8);
	}

	/** A duduk-like reed: a saw and a square driven into tanh, through resonant formants, with a scoop into each note,
	 *  a breath and a slow vibrato. */
	private reed(t: number, m: number, d: number, vel: number): void {
		const f = mtof(m);
		const from = this.follow('reed', t, m, d);
		const grace = from === null && d >= 1.4 * BEAT;
		const o = this.osc('sawtooth', f);
		const o2 = this.osc('square', f);
		for (const x of [o, o2]) {
			if (from === null && !grace) {
				x.frequency.setValueAtTime(f * 0.977, t);
				x.frequency.setTargetAtTime(f, t, 0.05);
			} else this.path(x.frequency, t, m, from, grace, false);
		}
		const vib = this.osc('sine', 5.2);
		const vd = this.gain(0);
		vd.gain.setValueAtTime(0, t + 0.3);
		vd.gain.linearRampToValueAtTime(14, t + 1);
		vib.connect(vd);
		vd.connect(o.detune);
		vd.connect(o2.detune);
		const mix = this.gain(0.6);
		const sq = this.gain(0.4);
		o.connect(mix);
		o2.connect(sq).connect(mix);
		const sh = this.ctx.createWaveShaper();
		sh.curve = this.drive;
		const lp = this.filter('lowpass', 2600, 0.7);
		mix.connect(sh).connect(lp);
		const voc = this.gain(1);
		const nodes: AudioNode[] = [vd, mix, sq, sh, lp, voc];
		for (const [ff, q, g] of [[650, 4, 1], [1500, 5, 0.6], [2800, 6, 0.25]] as const) {
			const bp = this.filter('bandpass', ff, q);
			const bg = this.gain(g * 3);
			lp.connect(bp).connect(bg).connect(voc);
			nodes.push(bp, bg);
		}
		const dry = this.gain(0.15);
		lp.connect(dry).connect(voc);
		const n = this.noiseSrc();
		const nb = this.filter('bandpass', 1800, 1);
		const ng = this.gain(0.03);
		n.connect(nb).connect(ng).connect(voc);
		const out = this.gain(0);
		const peak = 0.032 * vel;
		const att = from !== null ? 0.04 : 0.1;
		const hold = t + Math.max(att, d);
		out.gain.setValueAtTime(0, t);
		out.gain.linearRampToValueAtTime(peak, t + att);
		out.gain.setValueAtTime(peak, hold);
		out.gain.setTargetAtTime(0, hold, 0.25);
		voc.connect(out);
		const p = this.pan(-0.2);
		const w = this.gain(1.1);
		out.connect(p).connect(this.music);
		p.connect(w).connect(this.wet);
		this.run([o, o2, vib, n], [...nodes, dry, nb, ng, out, p, w], t, hold + 2);
	}

	/** Low synth brass: three detuned saws driven into tanh, a low-pass that blooms open and a brass formant. */
	private brass(t: number, m: number, d: number, vel: number): void {
		const f = mtof(m);
		const sum = this.gain(0.5);
		const srcs: OscillatorNode[] = [];
		for (const c of [-9, 0, 9]) {
			const o = this.osc('sawtooth', f);
			o.detune.value = c;
			o.connect(sum);
			srcs.push(o);
		}
		const sh = this.ctx.createWaveShaper();
		sh.curve = this.drive;
		const lp = this.filter('lowpass', 200, 1.1);
		const open = 400 + 1600 * vel;
		lp.frequency.setValueAtTime(200, t);
		lp.frequency.setTargetAtTime(open, t, 0.25);
		lp.frequency.setTargetAtTime(220, t + d, 0.3);
		const form = this.filter('peaking', 550, 2);
		form.gain.value = 5;
		const a = this.gain(0);
		const peak = 0.05 * vel;
		a.gain.setValueAtTime(0, t);
		a.gain.linearRampToValueAtTime(peak, t + 0.35);
		a.gain.setTargetAtTime(peak * 0.8, t + 0.4, 0.6);
		a.gain.setTargetAtTime(0, t + d, 0.5);
		const p = this.pan((this.rand() - 0.5) * 0.5);
		const w = this.gain(0.8);
		sum.connect(sh).connect(lp).connect(form).connect(a).connect(p).connect(this.music);
		p.connect(w).connect(this.wet);
		this.run(srcs, [sum, sh, lp, form, a, p, w], t, t + d + 3);
	}

	/** A choir section on one line: two saws with vibrato through an "ah", swelling in and out. */
	private choirLine(t: number, m: number, d: number, vel: number): void {
		const f = mtof(m);
		const sum = this.gain(1);
		const srcs: AudioScheduledSourceNode[] = [];
		const nodes: AudioNode[] = [sum];
		for (const c of [-9, 8]) {
			const o = this.osc('sawtooth', f);
			o.detune.value = c;
			o.connect(sum);
			srcs.push(o);
			this.lfo(4.6 + this.rand() * 0.8, 9, o.detune, srcs);
		}
		const out = this.gain(0);
		const peak = 0.04 * vel;
		out.gain.setValueAtTime(0, t);
		out.gain.linearRampToValueAtTime(peak, t + 0.35);
		out.gain.setTargetAtTime(0, t + d, 0.5);
		([[800, 7, 1], [1150, 9, 0.6], [2900, 12, 0.3]] as const).forEach(([ff, q, g]) => {
			const bp = this.filter('bandpass', ff, q);
			const bg = this.gain(g * 4.5);
			sum.connect(bp).connect(bg).connect(out);
			nodes.push(bp, bg);
		});
		this.widen(out, this.music, 1);
		nodes.push(out);
		this.run(srcs, nodes, t, t + d + 3);
	}

	/** A low male voice on `f`: two saws through an "oo" and a narrow band that wanders over the 6th to the 12th
	 *  harmonics, the overtone a throat singer sings. Returns its output. */
	private throatVoice(f: number, srcs: Srcs, nodes: AudioNode[]): GainNode {
		const sum = this.gain(0.5);
		for (const c of [-7, 7]) {
			const o = this.osc('sawtooth', f);
			o.detune.value = c;
			o.connect(sum);
			srcs.push(o);
		}
		const out = this.gain(1);
		for (const [ff, q, g] of [[320, 6, 1], [750, 8, 0.45], [2400, 10, 0.12]] as const) {
			const bp = this.filter('bandpass', ff, q);
			const bg = this.gain(g * 4);
			sum.connect(bp).connect(bg).connect(out);
			nodes.push(bp, bg);
		}
		const ov = this.filter('bandpass', f * 9, 30);
		this.drift(0.2, f * 3, ov.frequency, srcs);
		const og = this.gain(5);
		sum.connect(ov).connect(og).connect(out);
		nodes.push(sum, ov, og, out);
		return out;
	}

	private throatNote(t: number, m: number, d: number, vel: number): void {
		const srcs: Srcs = [];
		const nodes: AudioNode[] = [];
		const v = this.throatVoice(mtof(m), srcs, nodes);
		const a = this.gain(0);
		const peak = 0.06 * vel;
		a.gain.setValueAtTime(0, t);
		a.gain.linearRampToValueAtTime(peak, t + 0.5);
		a.gain.setValueAtTime(peak, t + Math.max(0.5, d));
		a.gain.setTargetAtTime(0, t + Math.max(0.5, d), 0.6);
		v.connect(a);
		this.widen(a, this.music, 0.8);
		this.run(srcs, [...nodes, a], t, t + d + 5);
	}

	/** Bowed metal on `f`: inharmonic partials whose levels wander like a bow's pressure, and a resonance of noise. */
	private metalVoice(f: number, srcs: Srcs, nodes: AudioNode[]): GainNode {
		const out = this.gain(1);
		[1, 2.32, 4.25, 6.63].forEach((r, i) => {
			const o = this.osc('sine', f * r);
			const g = this.gain(0.5 / (i + 1));
			this.drift(0.5 + i * 0.17, 0.45 / (i + 1), g.gain, srcs);
			const p = this.pan(i % 2 ? 0.5 : -0.5);
			o.connect(g).connect(p).connect(out);
			srcs.push(o);
			nodes.push(g, p);
		});
		const n = this.noiseSrc();
		const bp = this.filter('bandpass', f * 2.32, 50);
		const ng = this.gain(3);
		this.drift(0.3, 2.5, ng.gain, srcs);
		n.connect(bp).connect(ng).connect(out);
		srcs.push(n);
		nodes.push(bp, ng, out);
		return out;
	}

	private metalNote(t: number, m: number, d: number, vel: number): void {
		const srcs: Srcs = [];
		const nodes: AudioNode[] = [];
		const v = this.metalVoice(mtof(m), srcs, nodes);
		const a = this.gain(0);
		const peak = 0.03 * vel;
		a.gain.setValueAtTime(0, t);
		a.gain.linearRampToValueAtTime(peak, t + 0.8);
		a.gain.setValueAtTime(peak, t + Math.max(0.8, d));
		a.gain.setTargetAtTime(0, t + Math.max(0.8, d), 0.8);
		v.connect(a);
		this.widen(a, this.music, 1.2);
		this.run(srcs, [...nodes, a], t, t + d + 6);
	}

	/** The ostinato's pulse: two saws through a resonant low-pass that snaps shut, staccato. */
	private pulseNote(t: number, m: number, vel: number, pan: number): void {
		const f = mtof(m);
		const srcs: OscillatorNode[] = [];
		const lp = this.filter('lowpass', 300, 5);
		lp.frequency.setValueAtTime(300 + 2200 * vel, t);
		lp.frequency.setTargetAtTime(180, t, 0.06);
		for (const c of [-7, 7]) {
			const o = this.osc('sawtooth', f);
			o.detune.value = c;
			o.connect(lp);
			srcs.push(o);
		}
		const a = this.env(this.gain(0), t, 0.06 * vel, 0.005, 0.11);
		const p = this.pan(pan);
		const w = this.gain(0.35);
		lp.connect(a).connect(p).connect(this.music);
		p.connect(w).connect(this.wet);
		this.run(srcs, [lp, a, p, w], t, t + 0.9);
	}

	/** A warm hum: a triangle with a soft octave through a closed "mm". */
	private hum(t: number, m: number, d: number, vel: number): void {
		const f = mtof(m);
		const o = this.osc('triangle', f);
		const o2 = this.osc('sine', f * 2);
		const g2 = this.gain(0.12);
		const lp = this.filter('lowpass', 900, 0.7);
		const nasal = this.filter('peaking', 300, 3);
		nasal.gain.value = 6;
		o.connect(lp);
		o2.connect(g2).connect(lp);
		const a = this.gain(0);
		const peak = 0.02 * vel;
		a.gain.setValueAtTime(0, t);
		a.gain.linearRampToValueAtTime(peak, t + 0.1);
		a.gain.setValueAtTime(peak, t + d);
		a.gain.setTargetAtTime(0, t + d, 0.4);
		const p = this.pan((this.rand() - 0.5) * 0.6);
		const w = this.gain(1.3);
		lp.connect(nasal).connect(a).connect(p).connect(this.music);
		p.connect(w).connect(this.wet);
		this.run([o, o2], [g2, lp, nasal, a, p, w], t, t + d + 3);
	}

	/** The choir's chant: a short "ha" on the chord's middle notes, with the breath of the h. */
	private chant(t: number, level: number): void {
		const notes = (this.layer?.chord.notes ?? []).filter((m) => m >= 50 && m <= 69).slice(-4);
		if (!notes.length) return;
		const sum = this.gain(1 / Math.sqrt(notes.length * 2));
		const srcs: AudioScheduledSourceNode[] = [];
		for (const m of notes)
			for (const c of [-8, 8]) {
				const o = this.osc('sawtooth', mtof(m));
				o.detune.value = c + (this.rand() - 0.5) * 6;
				o.connect(sum);
				srcs.push(o);
			}
		const out = this.gain(0);
		const nodes: AudioNode[] = [sum, out];
		for (const [ff, q, g] of [[800, 7, 1], [1150, 9, 0.6], [2900, 12, 0.3]] as const) {
			const bp = this.filter('bandpass', ff, q);
			const bg = this.gain(g * 4.5);
			sum.connect(bp).connect(bg).connect(out);
			nodes.push(bp, bg);
		}
		const n = this.noiseSrc();
		const hp = this.filter('highpass', 1500, 0.7);
		const hg = this.env(this.gain(0), t, 0.4, 0.004, 0.02);
		n.connect(hp).connect(hg).connect(out);
		srcs.push(n);
		nodes.push(hp, hg);
		const peak = 0.05 * level;
		out.gain.setValueAtTime(0, t);
		out.gain.linearRampToValueAtTime(peak, t + 0.02);
		out.gain.setTargetAtTime(0, t + 0.05, 0.14);
		this.widen(out, this.music, 1);
		this.run(srcs, nodes, t, t + 1.2);
	}

	/** A heartbeat: lub and dub, low and close. */
	private heart(t: number, level: number): void {
		const l = 0.15 * level;
		for (const [dt, a, f] of [[0, 1, 58], [0.17, 0.65, 50]] as const) {
			const ti = t + dt;
			const o = this.osc('sine', f);
			o.frequency.setValueAtTime(f, ti);
			o.frequency.exponentialRampToValueAtTime(f * 0.7, ti + 0.12);
			const g = this.env(this.gain(0), ti, l * a, 0.008, 0.07);
			const n = this.noiseSrc();
			const lp = this.filter('lowpass', 180, 0.7);
			const ng = this.env(this.gain(0), ti, l * a * 0.4, 0.003, 0.03);
			o.connect(g).connect(this.music);
			n.connect(lp).connect(ng).connect(this.music);
			this.run([o, n], [g, lp, ng], ti, ti + 0.6);
		}
	}

	/** A held breath: in, rising; out, falling. */
	private breathe(t: number, inhale: boolean): void {
		const d = inhale ? 1.1 : 1.4;
		const n = this.noiseSrc();
		const bp = this.filter('bandpass', inhale ? 600 : 1400, 1.2);
		bp.frequency.setValueAtTime(inhale ? 600 : 1400, t);
		bp.frequency.exponentialRampToValueAtTime(inhale ? 1600 : 450, t + d);
		const g = this.gain(0);
		g.gain.setValueAtTime(0, t);
		g.gain.linearRampToValueAtTime(0.045, t + d * 0.6);
		g.gain.linearRampToValueAtTime(0, t + d);
		const p = this.pan(inhale ? -0.15 : 0.15);
		const w = this.gain(0.4);
		n.connect(bp).connect(g).connect(p).connect(this.music);
		p.connect(w).connect(this.wet);
		this.run([n], [bp, g, p, w], t, t + d + 0.1);
	}

	private drum(c: string, t: number, level: number): void {
		if (c === 'T') this.taiko(t, 0.33 * level, this.music, (this.rand() - 0.5) * 0.5);
		else if (c === 't') this.taiko(t, 0.18 * level, this.music, (this.rand() - 0.5) * 0.8);
		else if (c === 'F') this.frame(t, 0.5 * level, (this.rand() - 0.5) * 1.6);
		else if (c === 'f') this.frame(t, 0.25 * level, (this.rand() - 0.5) * 1.6);
		else if (c === 'd') this.handDrum(t, true, 0.6 * level, this.music);
	}

	/** A taiko: a sine falling from 140 to 42 Hz, a skin transient and a low thud of noise, into the hall. */
	private taiko(t: number, size: number, out: AudioNode, pan: number): void {
		const p = this.pan(pan);
		p.connect(out);
		this.thump(t, 0.9 * size, 0.45, p, 140, 42);
		const n = this.noiseSrc();
		const bp = this.filter('bandpass', 1100, 1.2);
		const a = this.env(this.gain(0), t, 0.2 * size, 0.002, 0.018);
		const lp = this.filter('lowpass', 180, 0.7);
		const b = this.env(this.gain(0), t, 0.6 * size, 0.006, 0.12);
		n.connect(bp).connect(a).connect(p);
		n.connect(lp).connect(b).connect(p);
		const w = this.gain(1.1);
		p.connect(w).connect(this.wet);
		this.run([n], [bp, a, lp, b, p, w], t, t + 3.3);
	}

	/** A frame drum: a low skin that falls in pitch, its body, and a slap at the rim, wide and far back in the hall. */
	private frame(t: number, level: number, pan: number): void {
		const f = 92 * (0.95 + this.rand() * 0.1);
		const o = this.osc('sine', f);
		o.frequency.setValueAtTime(f, t);
		o.frequency.exponentialRampToValueAtTime(f * 0.68, t + 0.25);
		const a = this.env(this.gain(0), t, 0.5 * level, 0.003, 0.3);
		const n = this.noiseSrc();
		const lb = this.filter('bandpass', 260, 0.9);
		const lg = this.env(this.gain(0), t, 0.35 * level, 0.002, 0.06);
		const hb = this.filter('bandpass', 2300, 1.5);
		const hg = this.env(this.gain(0), t, 0.1 * level, 0.001, 0.012);
		const p = this.pan(pan);
		const w = this.gain(1.2);
		o.connect(a).connect(p);
		n.connect(lb).connect(lg).connect(p);
		n.connect(hb).connect(hg).connect(p);
		p.connect(this.music);
		p.connect(w).connect(this.wet);
		this.run([o, n], [a, lb, lg, hb, hg, p, w], t, t + 2.2);
	}

	/** A hand drum: the deep doum (`low`) or the bright tek. */
	private handDrum(t: number, low: boolean, level: number, out: AudioNode): void {
		const f = low ? 110 : 190;
		const o = this.osc('sine', f);
		o.frequency.setValueAtTime(f, t);
		o.frequency.exponentialRampToValueAtTime(f * 0.75, t + 0.08);
		const a = this.env(this.gain(0), t, (low ? 0.3 : 0.12) * level, 0.002, low ? 0.09 : 0.04);
		const n = this.noiseSrc();
		const bp = this.filter('bandpass', 1800, 2);
		const ng = this.env(this.gain(0), t, (low ? 0.1 : 0.2) * level, 0.001, 0.015);
		const p = this.pan(low ? -0.35 : 0.35);
		const w = this.gain(0.5);
		o.connect(a).connect(p);
		n.connect(bp).connect(ng).connect(p);
		p.connect(out);
		p.connect(w).connect(this.wet);
		this.run([o, n], [a, bp, ng, p, w], t, t + 0.8);
	}

	/** A shaker, wide: the accents on one side, the rest on the other. */
	private shake(t: number, accent: boolean, level: number, out: AudioNode): void {
		const n = this.noiseSrc();
		const bp = this.filter('bandpass', 7000, 1.5);
		const g = this.env(this.gain(0), t, (accent ? 0.05 : 0.028) * level, 0.004, 0.025);
		const p = this.pan(accent ? 0.55 : -0.55);
		n.connect(bp).connect(g).connect(p).connect(out);
		this.run([n], [bp, g, p], t, t + 0.2);
	}

	/** A tam-tam: noise through eight narrow inharmonic bands and a low hum, struck or (`swell`) bowed up over 2.4 s. */
	private gong(t: number, size: number, swell: boolean): void {
		const n = this.noiseSrc();
		const out = this.gain(0);
		const nodes: AudioNode[] = [out];
		[1, 1.41, 1.87, 2.53, 3.14, 4.02, 5.33, 6.9].forEach((r, i) => {
			const bp = this.filter('bandpass', 88 * r * (0.99 + this.rand() * 0.02), 40);
			const g = this.gain(9 / Math.sqrt(i + 1));
			n.connect(bp).connect(g).connect(out);
			nodes.push(bp, g);
		});
		const o = this.osc('sine', 61);
		const og = this.gain(0.25);
		o.connect(og).connect(out);
		nodes.push(og);
		const peak = 0.22 * size;
		out.gain.setValueAtTime(0, t);
		if (swell) {
			out.gain.linearRampToValueAtTime(peak, t + 2.4);
			out.gain.setTargetAtTime(0, t + 2.4, 2.2);
		} else {
			out.gain.linearRampToValueAtTime(peak, t + 0.015);
			out.gain.setTargetAtTime(peak * 0.5, t + 0.02, 0.3);
			out.gain.setTargetAtTime(0, t + 0.6, 2.8);
		}
		this.widen(out, this.hits, 1.4);
		this.run([n, o], nodes, t, t + 14);
	}

	/** A pitched-down sine thump. */
	private thump(t: number, level: number, decay: number, out: AudioNode, f1 = 95, f2 = 38): void {
		const o = this.osc('sine', f1);
		o.frequency.setValueAtTime(f1, t);
		o.frequency.exponentialRampToValueAtTime(f2, t + 0.16);
		const a = this.env(this.gain(0), t, level, 0.004, decay);
		o.connect(a).connect(out);
		this.run([o], [a], t, t + decay * 7);
	}

	/** A sub drop: a sine sweeping 60 to 25 Hz with a noise transient. */
	private subDrop(t: number, size: number): void {
		const o = this.osc('sine', 60);
		o.frequency.setValueAtTime(60, t);
		o.frequency.exponentialRampToValueAtTime(25, t + 1.8);
		const a = this.gain(0);
		a.gain.setValueAtTime(0, t);
		a.gain.linearRampToValueAtTime(0.3 * size, t + 0.02);
		a.gain.setTargetAtTime(0, t + 0.3, 0.9);
		o.connect(a).connect(this.hits);
		const n = this.noiseSrc();
		const lp = this.filter('lowpass', 400, 0.7);
		const ng = this.env(this.gain(0), t, 0.35 * size, 0.002, 0.05);
		const w = this.gain(0.8);
		n.connect(lp).connect(ng).connect(this.hits);
		ng.connect(w).connect(this.wet);
		this.run([o, n], [a, lp, ng, w], t, t + 5);
	}

	/** A BRAAAM: a low brass cluster (root, fifth, octave, and the ninth and tenth as it grows), each four detuned saws,
	 *  driven into tanh, through a low-pass and a brass formant, a 0.3 s attack and a long decay into the cathedral,
	 *  with the sub octave under it. */
	private braam(t: number, size: number, root: number): void {
		const steps = [0, 7, 12, ...(size >= 0.7 ? [14] : []), ...(size >= 0.85 ? [16, 19] : [])];
		const sum = this.gain(1.6 / Math.sqrt(steps.length * 4));
		const srcs: AudioScheduledSourceNode[] = [];
		const nodes: AudioNode[] = [sum];
		steps.forEach((s, i) => {
			for (const c of [-17, -6, 5, 16]) {
				const o = this.osc('sawtooth', mtof(root + s));
				o.detune.value = c + (this.rand() - 0.5) * 6;
				const p = this.pan(((i % 2 ? 1 : -1) * c) / 22);
				o.connect(p).connect(sum);
				srcs.push(o);
				nodes.push(p);
			}
		});
		const sh = this.ctx.createWaveShaper();
		sh.curve = this.drive;
		const lp = this.filter('lowpass', 120, 1.4);
		lp.frequency.setValueAtTime(120, t);
		lp.frequency.exponentialRampToValueAtTime(500 + 1600 * size, t + 0.35);
		lp.frequency.setTargetAtTime(220, t + 0.6, 1.4);
		const form = this.filter('peaking', 620, 2.5);
		form.gain.value = 7;
		const a = this.gain(0);
		const peak = 0.2 + 0.14 * size;
		a.gain.setValueAtTime(0, t);
		a.gain.linearRampToValueAtTime(peak, t + 0.3);
		a.gain.setTargetAtTime(peak * 0.6, t + 0.35, 0.5);
		a.gain.setTargetAtTime(0, t + 1.2, 1 + 1.2 * size);
		sum.connect(sh).connect(lp).connect(form).connect(a).connect(this.hits);
		const w = this.gain(1);
		a.connect(w).connect(this.wet);
		const sub = this.osc('sine', mtof(subOf(root)));
		const sg = this.gain(0);
		sg.gain.setValueAtTime(0, t);
		sg.gain.linearRampToValueAtTime(0.4 * size, t + 0.25);
		sg.gain.setTargetAtTime(0, t + 1, 1.2 + size);
		sub.connect(sg).connect(this.hits);
		srcs.push(sub);
		nodes.push(sh, lp, form, a, w, sg);
		this.run(srcs, nodes, t, t + 12);
	}

	/** The pressure wave of a BOOM: a bloom of low air that opens and falls back, long into the hall. */
	private pressure(t: number, size: number): void {
		const n = this.noiseSrc();
		const lp = this.filter('lowpass', 60, 0.7);
		lp.frequency.setValueAtTime(60, t);
		lp.frequency.exponentialRampToValueAtTime(700 + 600 * size, t + 0.06);
		lp.frequency.setTargetAtTime(90, t + 0.08, 0.5);
		const g = this.gain(0);
		g.gain.setValueAtTime(0, t);
		g.gain.linearRampToValueAtTime(0.7 * size, t + 0.04);
		g.gain.setTargetAtTime(0, t + 0.1, 0.9);
		const w = this.gain(1.2);
		n.connect(lp).connect(g).connect(this.hits);
		g.connect(w).connect(this.wet);
		this.run([n], [lp, g, w], t, t + 6);
	}

	/** The BOOM: a low brass cluster on `root`, a sub drop, a taiko, a struck gong and the pressure wave. */
	private bigBoom(t: number, size: number, root: number): void {
		this.braam(t, size, root);
		this.subDrop(t, size);
		this.taiko(t, size, this.hits, 0);
		this.pressure(t, size);
		this.gong(t, 0.6 * size, false);
	}

	/** A reversed swell into a landing: the landing's chord and a breath of noise rising out of nothing, opening, and
	 *  cut dead at `land`, like a reverb played backwards. */
	private swellInto(land: number, d: number, size: number, chord: Chord): void {
		const t = land - d;
		const lp = this.filter('lowpass', 300, 0.8);
		lp.frequency.setValueAtTime(300, t);
		lp.frequency.exponentialRampToValueAtTime(5000, land - 0.01);
		const a = this.gain(0);
		a.gain.setValueAtTime(0.0001, t);
		a.gain.exponentialRampToValueAtTime(0.09 * size, land - 0.02);
		a.gain.linearRampToValueAtTime(0, land);
		const srcs: AudioScheduledSourceNode[] = [];
		const nodes: AudioNode[] = [lp, a];
		const notes = [...chord.notes.slice(-4), ...chord.notes.slice(-2).map((m) => m + 12)];
		const k = 1 / Math.sqrt(notes.length * 2);
		notes.forEach((m, i) => {
			for (const c of [-12, 12]) {
				const o = this.osc('sawtooth', mtof(m));
				o.detune.value = c;
				const g = this.gain(k);
				const p = this.pan((i % 2 ? 0.7 : -0.7) * (c > 0 ? 1 : -1));
				o.connect(g).connect(p).connect(lp);
				srcs.push(o);
				nodes.push(g, p);
			}
		});
		const n = this.noiseSrc();
		const ng = this.gain(0.5);
		n.connect(ng).connect(lp);
		srcs.push(n);
		nodes.push(ng);
		lp.connect(a).connect(this.hits);
		this.run(srcs, nodes, t, land + 0.05);
	}

	/** A reversed cymbal into a landing: bright noise rising out of nothing and cut dead at `land`. */
	private cymbalInto(land: number, d: number, size: number): void {
		const t = land - d;
		const n = this.noiseSrc();
		const hp = this.filter('highpass', 2500, 0.7);
		const pk = this.filter('peaking', 8000, 1);
		pk.gain.value = 6;
		const g = this.gain(0);
		g.gain.setValueAtTime(0.0001, t);
		g.gain.exponentialRampToValueAtTime(0.12 * size, land - 0.015);
		g.gain.linearRampToValueAtTime(0, land);
		n.connect(hp).connect(pk).connect(g).connect(this.hits);
		this.run([n], [hp, pk, g], t, land + 0.05);
	}

	/** A Shepard rise through the flight: seven octaves of sines each climbing `octaves` while a bell over the whole
	 *  range fades them in and out, so the pitch seems to rise without end. */
	private shepard(t: number, d: number, octaves: number, level: number, into: AudioNode): GainNode {
		const out = this.gain(0);
		out.gain.setValueAtTime(0, t);
		out.gain.linearRampToValueAtTime(level, t + d * 0.7);
		out.gain.linearRampToValueAtTime(0, t + d);
		out.connect(into);
		const N = 96;
		const srcs: OscillatorNode[] = [];
		const nodes: AudioNode[] = [out];
		for (let k = 0; k < 7; k++) {
			const fc = new Float32Array(N);
			const gc = new Float32Array(N);
			for (let i = 0; i < N; i++) {
				// Accelerating: the position moves as the square of time.
				const x = i / (N - 1);
				const pos = (k + octaves * (0.35 * x + 0.65 * x * x)) % 7;
				fc[i] = 40 * 2 ** pos;
				gc[i] = Math.sin((Math.PI * pos) / 7) ** 2 * 0.25;
			}
			const o = this.osc('sine', fc[0] ?? 40);
			const g = this.gain(0);
			o.frequency.setValueCurveAtTime(fc, t, d);
			g.gain.setValueCurveAtTime(gc, t, d);
			const p = this.pan(k % 2 ? 0.4 : -0.4);
			o.connect(g).connect(p).connect(out);
			srcs.push(o);
			nodes.push(g, p);
		}
		this.run(srcs, nodes, t, t + d + 0.05);
		return out;
	}

	/** The chord the scenes' sounds are pitched against: the one sounding; in a silent chord (the black before the
	 *  first note, the storm's dark, the breath before a BOOM), the chapter's first chord with notes, the harmony about
	 *  to arrive; before the first chapter, D major. Its notes are never empty. */
	private harmony(): Chord {
		const now = this.layer?.chord;
		if (now?.notes.length) return now;
		const next = this.part?.chords.find((c) => c.notes.length);
		return next ?? D_MAJOR;
	}

	/** A cloud of chord tones high up, slow in and slow out, mostly reverb. */
	private shimmer(t: number, s: number, at: Vec3 | undefined): void {
		const c = this.harmony().notes;
		const notes = [...c.slice(-4).map((m) => m + 24), (c[0] ?? 62) + 36];
		const v = this.voice(0.02 * s, 3.5, at, 1.2);
		const srcs: OscillatorNode[] = [];
		const nodes: AudioNode[] = [];
		notes.forEach((m, i) => {
			const o = this.osc('sine', mtof(m));
			o.detune.value = (this.rand() - 0.5) * 8;
			const g = this.gain(0);
			const t0 = t + i * 0.07;
			g.gain.setValueAtTime(0, t0);
			g.gain.linearRampToValueAtTime(0.02 * s, t0 + 0.35);
			g.gain.setTargetAtTime(0, t0 + 0.6, 0.7);
			o.connect(g).connect(v.out);
			srcs.push(o);
			nodes.push(g);
		});
		this.track(v, srcs, nodes, t, t + 4);
	}

	/** An FM bell (ratio 3.5). */
	private bell(t: number, m: number, level: number, out: AudioNode, wet: number): void {
		const f = mtof(m);
		const car = this.osc('sine', f);
		const mod = this.osc('sine', f * 3.5);
		const mg = this.gain(0);
		mg.gain.setValueAtTime(f * 2.2, t);
		mg.gain.exponentialRampToValueAtTime(f * 0.05, t + 1.5);
		mod.connect(mg).connect(car.frequency);
		const g = this.env(this.gain(0), t, level, 0.003, 0.8);
		const p = this.pan((this.rand() - 0.5) * 1.2);
		const w = this.gain(wet);
		car.connect(g).connect(p).connect(out);
		p.connect(w).connect(this.wet);
		this.run([car, mod], [mg, g, p, w], t, t + 4);
	}

	/** Thunder: low noise rolling in three to five swells, with a sub under it; `near` is brighter and closer. */
	private thunder(t: number, s: number, near: boolean, out: AudioNode, pan: number): void {
		const n = this.noiseSrc();
		const lp = this.filter('lowpass', near ? 900 : 240, 0.8);
		lp.frequency.setValueAtTime(near ? 1400 : 300, t);
		lp.frequency.setTargetAtTime(near ? 300 : 140, t + 0.3, 1.2);
		const g = this.gain(0);
		g.gain.setValueAtTime(0, t);
		let tt = t;
		const rolls = 3 + Math.floor(this.rand() * 3);
		for (let i = 0; i < rolls; i++) {
			tt += 0.15 + this.rand() * 0.6;
			const l = (near ? 0.5 : 0.35) * s * (1 - i / (rolls + 1)) * (0.6 + this.rand() * 0.4);
			g.gain.linearRampToValueAtTime(l, tt);
			g.gain.linearRampToValueAtTime(l * 0.45, tt + 0.25 + this.rand() * 0.3);
		}
		g.gain.setTargetAtTime(0, tt + 0.3, 0.9);
		const sub = this.filter('lowpass', 60, 0.7);
		const sg = this.gain(1.4);
		const p = this.pan(pan);
		n.connect(lp).connect(g).connect(p).connect(out);
		lp.connect(sub).connect(sg).connect(g);
		const w = this.gain(0.6);
		p.connect(w).connect(this.wet);
		this.run([n], [lp, g, sub, sg, p, w], t, tt + 5);
	}

	/** A bird: two to four quick rising chirps. */
	private bird(t: number): void {
		const f0 = 2600 + this.rand() * 1800;
		const p = this.pan(this.rand() * 1.6 - 0.8);
		const w = this.gain(0.5);
		p.connect(this.amb);
		p.connect(w).connect(this.wet);
		const srcs: OscillatorNode[] = [];
		const nodes: AudioNode[] = [p, w];
		const k = 2 + Math.floor(this.rand() * 3);
		for (let i = 0; i < k; i++) {
			const ti = t + i * (0.09 + this.rand() * 0.05);
			const o = this.osc('sine', f0);
			o.frequency.setValueAtTime(f0 * (0.9 + this.rand() * 0.1), ti);
			o.frequency.exponentialRampToValueAtTime(f0 * (1.2 + this.rand() * 0.2), ti + 0.06);
			const g = this.env(this.gain(0), ti, 0.006, 0.01, 0.03);
			o.connect(g).connect(p);
			o.start(ti);
			o.stop(ti + 0.25);
			srcs.push(o);
			nodes.push(g);
		}
		const last = srcs[srcs.length - 1];
		if (last) last.onended = () => {
			for (const x of [...srcs, ...nodes]) x.disconnect();
		};
	}

	/** A chord on the part's forces: the drone (two saws beating slowly and a sine under them), the low brass bloom,
	 *  the throat singers, the bowed metal, the hidden organ, and string saws with vibrato that the choir's formants
	 *  also take. Each force fades in over `attack`. */
	private makeLayer(chord: Chord, part: Part, t: number, attack: number): Layer {
		const srcs: Srcs = [];
		const gains: GainNode[] = [];
		const p = chord.warm ? { ...part, brass: 0, throat: 0, metal: 0 } : part;
		const level = chord.level ?? 1;
		const fader = (to: AudioNode) => {
			const g = this.gain(0);
			g.gain.setValueAtTime(0, t);
			g.gain.linearRampToValueAtTime(level, t + attack);
			g.connect(to);
			gains.push(g);
			return g;
		};
		let sub = this.gain(0);
		if (chord.bass && p.drone > 0) {
			const low = fader(this.bassBus);
			const f = mtof(chord.bass);
			const lp = this.filter('lowpass', 150, 0.7);
			const dg = this.gain(0.09 * p.drone);
			for (const df of [0, 0.33]) {
				const o = this.osc('sawtooth', f + df);
				o.connect(lp);
				srcs.push(o);
			}
			lp.connect(dg).connect(low);
			const so = this.osc('sine', f);
			sub = this.gain(0.16 * p.drone);
			so.connect(sub).connect(low);
			srcs.push(so);
		}
		const lows = chord.notes.filter((m) => m < 62).slice(0, 4);
		if (p.brass > 0 && lows.length) {
			const bg = fader(this.chordBus);
			const sum = this.gain(1 / Math.sqrt(lows.length * 3));
			lows.forEach((m, i) => {
				for (const c of [-11, 0, 11]) {
					const o = this.osc('sawtooth', mtof(m));
					o.detune.value = c + (this.rand() - 0.5) * 4;
					const pp = this.pan(((i % 2 ? 1 : -1) * c) / 16);
					o.connect(pp).connect(sum);
					srcs.push(o);
				}
			});
			const sh = this.ctx.createWaveShaper();
			sh.curve = this.drive;
			const lp = this.filter('lowpass', 140, 1);
			lp.frequency.setValueAtTime(140, t);
			lp.frequency.setTargetAtTime(250 + 1100 * p.brass, t, Math.max(0.6, attack * 0.6));
			const form = this.filter('peaking', 520, 2);
			form.gain.value = 6;
			const lvl = this.gain(0.04 * p.brass);
			sum.connect(sh).connect(lp).connect(form).connect(lvl).connect(bg);
		}
		if (chord.bass && p.throat > 0) {
			const tg = fader(this.chordBus);
			const m = chord.bass + 24 > 52 ? chord.bass + 12 : chord.bass + 24;
			const v = this.throatVoice(mtof(m), srcs, []);
			const lvl = this.gain(0.05 * p.throat);
			v.connect(lvl).connect(tg);
		}
		if (p.metal > 0 && chord.notes.length) {
			const mg = fader(this.chordBus);
			const v = this.metalVoice(mtof(Math.max(...chord.notes) + 12), srcs, []);
			const lvl = this.gain(0.012 * p.metal);
			v.connect(lvl).connect(mg);
		}
		if (p.organ > 0) {
			const og = fader(this.chordBus);
			const lvl = this.gain(0.012 * p.organ);
			lvl.connect(og);
			for (const m of chord.notes.filter((x) => x >= 50))
				for (const c of [-3, 3]) {
					const o = this.pipe(m, c);
					o.connect(lvl);
					srcs.push(o);
				}
		}
		const mids = chord.notes.filter((m) => m >= 50);
		if ((p.strings > 0 || p.choir > 0) && mids.length) {
			const sg = fader(this.padIn);
			const cg = fader(this.choirIn);
			const n = mids.length;
			const k = 0.025 / Math.sqrt(n / 4);
			mids.forEach((m, i) => {
				const vg = this.gain(k);
				const spread = n > 1 ? (i / (n - 1)) * 2 - 1 : 0;
				for (const c of [-9, 9]) {
					const o = this.osc('sawtooth', mtof(m));
					o.detune.value = c + (this.rand() - 0.5) * 4;
					this.lfo(4.4 + this.rand() * 1.2, 6, o.detune, srcs);
					const pp = this.pan(spread * 0.8 + (c > 0 ? 0.2 : -0.2));
					o.connect(pp).connect(vg);
					srcs.push(o);
				}
				vg.connect(sg);
				vg.connect(cg);
			});
		}
		for (const o of srcs) this.begin(o, t);
		return { gains, srcs, chord, sub };
	}

	private dropLayer(l: Layer, t: number, tau: number): void {
		const now = this.ctx.currentTime;
		const from = Math.max(now, t);
		for (const g of l.gains) {
			g.gain.cancelScheduledValues(now);
			g.gain.setValueAtTime(g.gain.value, now);
			g.gain.setValueAtTime(g.gain.value, from);
			g.gain.setTargetAtTime(0, from, tau);
		}
		const end = from + tau * 8 + 0.5;
		for (const o of l.srcs) o.stop(end);
		const first = l.srcs[0];
		if (first) first.onended = () => {
			for (const g of l.gains) g.disconnect();
		};
	}

	/** The drone's sub swells: up over ~2 s, back over ~5 s. */
	private swell(t: number, size: number): void {
		const l = this.layer;
		if (!l) return;
		const g = l.sub.gain;
		const base = g.value;
		g.cancelScheduledValues(t);
		g.setTargetAtTime(base * (1 + 1.2 * size), t, 0.8);
		g.setTargetAtTime(base, t + 3.5, 1.8);
	}

	/** Each place's bed under the score. */
	private makeBed(r: Region, t: number, fadeIn: number): Bed {
		const out = this.gain(0);
		out.gain.setValueAtTime(0, t);
		out.gain.linearRampToValueAtTime(1, t + fadeIn);
		out.connect(this.amb);
		const w = this.gain(0.35);
		out.connect(w).connect(this.wet);
		const srcs: AudioScheduledSourceNode[] = [];
		const noise = (type: BiquadFilterType, f: number, q: number, level: number) => {
			const n = this.noiseSrc();
			const fl = this.filter(type, f, q);
			const g = this.gain(level);
			n.connect(fl).connect(g).connect(out);
			srcs.push(n);
			return { f: fl, g };
		};
		const sines = (notes: number[], level: number) => {
			notes.forEach((m, i) => {
				const o = this.osc('sine', mtof(m));
				const g = this.gain(level);
				this.lfo(0.04 + i * 0.023, level, g.gain, srcs);
				const p = this.pan(i % 2 ? 0.7 : -0.7);
				o.connect(g).connect(p).connect(out);
				srcs.push(o);
			});
		};
		const water = (level: number) => {
			const river = noise('bandpass', 650, 1.1, 0.03 * level);
			this.drift(3, 250, river.f.frequency, srcs);
			const babble = noise('bandpass', 1800, 5, 0.03 * level);
			this.drift(45, 700, babble.f.frequency, srcs);
			this.drift(12, 0.02 * level, babble.g.gain, srcs);
		};
		if (r === 'dawn' || r === 'space') {
			const hi = noise('bandpass', 3000, 0.6, r === 'space' ? 0.003 : 0.006);
			this.drift(0.3, 1400, hi.f.frequency, srcs);
			const low = noise('lowpass', 280, 0.7, r === 'space' ? 0.006 : 0.012);
			this.drift(0.2, 0.008, low.g.gain, srcs);
			if (r === 'space') sines([93, 95, 98, 100], 0.0025);
		} else if (r === 'fork') {
			water(0.7);
			const dusk = noise('bandpass', 700, 0.8, 0.01);
			this.drift(0.25, 0.008, dusk.g.gain, srcs);
		} else if (r === 'canyon') {
			water(1);
			const rush = noise('bandpass', 1200, 0.7, 0.012);
			this.drift(0.4, 0.008, rush.g.gain, srcs);
		} else if (r === 'alpine') {
			const thin = noise('bandpass', 2200, 3, 0.012);
			this.drift(0.15, 900, thin.f.frequency, srcs);
			this.drift(0.25, 0.01, thin.g.gain, srcs);
			const whistle = noise('bandpass', 1400, 18, 0.04);
			this.drift(0.1, 400, whistle.f.frequency, srcs);
			this.drift(0.2, 0.03, whistle.g.gain, srcs);
		} else if (r === 'ocean') {
			const surf = noise('lowpass', 450, 0.7, 0.035);
			this.lfo(0.09, 0.028, surf.g.gain, srcs);
			this.drift(0.15, 0.012, surf.g.gain, srcs);
			noise('highpass', 4000, 0.5, 0.008);
			noise('bandpass', 9000, 1, 0.005);
		} else if (r === 'aurora') {
			sines([93, 95, 98, 100, 102], 0.003);
			noise('lowpass', 200, 0.7, 0.006);
		} else {
			water(0.5);
			noise('bandpass', 1600, 0.6, 0.004);
		}
		// Sand: grains of high noise whose level flickers, over the dry places.
		if (r === 'dawn' || r === 'canyon' || r === 'alpine' || r === 'space') {
			const sand = noise('highpass', 5000, 0.7, 0);
			this.drift(70, r === 'space' ? 0.004 : 0.008, sand.g.gain, srcs);
		}
		for (const s of srcs) this.begin(s, t);
		return { out, srcs };
	}

	chapter(index: number, count: number): void {
		if (this.closed) return;
		const k = count === PARTS.length ? index : Math.round((index / Math.max(1, count - 1)) * (PARTS.length - 1));
		const p = PARTS[clamp(k, 0, PARTS.length - 1)];
		if (!p) return;
		const now = this.ctx.currentTime;
		const flying = this.landAt > now + 0.05;
		const first = this.part === null;
		const t0 = flying ? this.landAt : now + (first ? 0.5 : 0.05);
		// What the last chapter had not played yet goes; what is sounding rings out. A heartbeat that runs on through
		// the flight keeps its phase.
		this.queue = [];
		if (!p.heart || p.heart.from > 0 || this.nextHeart > now + 5) this.nextHeart = Infinity;
		this.part = p;
		this.index = k;
		this.t0 = t0;
		this.settledAt = null;
		this.echoes = 0;
		this.woken = 0;
		this.struck = false;
		const len = Math.max(4, ...p.notes.map((n) => n[0] + n[2]));
		this.nextEcho = p.every > 0 ? t0 + len * BEAT + BAR : Infinity;
		this.nextT = t0 - Math.floor((t0 - now) / STEP) * STEP;
		this.nextThunder = t0 + 2;
		this.nextBird = t0 + 1;

		// The chapter's level: the music, and the hall's input, which every instrument sends to from before the music
		// bus (so the hall rises and falls with the music it carries).
		const level = 10 ** (p.db / 20);
		const mg = this.music.gain;
		for (const g of [mg, this.wet.gain]) {
			g.cancelScheduledValues(now);
			g.setValueAtTime(g.value, now);
			g.setTargetAtTime(level, Math.max(now, t0 - 0.2), 0.3);
		}
		this.glide(this.hits.gain, HITS, now, 0.1);
		this.glide(this.ret.gain, 1, now, 0.3);
		this.glide(this.amb.gain, 1, now, 0.5);
		this.glide(this.dome.frequency, 20000, now, 0.4);

		// Chords: the first blooms out of the landing, the rest move on the beat.
		let b = 0;
		p.chords.forEach((c, i) => {
			const tt = t0 + b * BEAT;
			const attack = c.attack ?? (i > 0 ? 0.6 : first ? 3 : p.id === 'descent' ? 2.5 : flying ? 0.8 : 1.2);
			const at = i === 0 ? Math.max(now + 0.01, tt - 0.15) : tt - 0.02;
			this.at(at, (ts) => {
				if (this.layer) this.dropLayer(this.layer, ts, i > 0 ? 0.25 : attack * 0.6);
				this.layer = this.makeLayer(c, p, ts, attack);
			});
			b += c.beats;
		});
		this.at(t0, (t) => {
			this.glide(this.chordBus.gain, 1, t, 0.5);
			this.glide(this.padLevel.gain, 0.5 * p.strings, t, 0.6);
			this.glide(this.choirLevel.gain, p.choir, t, 0.8);
		});
		for (const n of p.notes) this.at(t0 + n[0] * BEAT, (t) => this.note(t, n[1], n[2], n[3], n[4]));

		// The landing, `boomAt` after the camera lands.
		const hit = t0 + (p.boomAt ?? 0);
		const chord0 = p.chords.find((c) => c.bass > 0) ?? p.chords[0];
		if (!first && chord0) {
			if (p.riser > 0 && flying)
				this.at(hit - 1.1, () => {
					this.swellInto(hit, 1.05, p.riser, chord0);
					this.cymbalInto(hit, 1.05, p.riser);
				});
			if (p.boom > 0) this.at(hit, (t) => this.taiko(t, p.boom, this.hits, 0));
			if (p.braam > 0) this.at(hit, (t) => this.bigBoom(t, p.braam, chord0.bass + 12));
			if (p.gong > 0) this.at(hit, (t) => this.gong(t, p.gong, p.id === 'fork'));
			this.at(hit, (t) => this.swell(t, Math.max(p.braam, 0.4)));
		}
		// The storm: the lantern goes out.
		if (p.dark) {
			const [out, back] = p.dark;
			this.at(t0 + out - 0.01, () => this.blackout(t0 + out, t0 + back, level));
		}
		// The spire: the last thunderclap breaks on the music, which answers with light.
		if (p.clap !== undefined)
			this.at(t0 + p.clap, (t) => {
				this.thunder(t, 0.9, true, this.amb, 0);
				this.gong(t, 0.35, false);
				this.shimmer(t + 0.35, 0.8, undefined);
				this.swell(t, 0.6);
			});
		// The end: the cadence lands on D with the biggest BOOM; at the cut all goes but the spark's note (and the cursor
		// that follows it), the hall dips so the note is heard alone, and the place fades to nothing.
		const fin = p.finale;
		if (fin) {
			const land = t0 + fin.land * BEAT;
			const cut = t0 + fin.cut * BEAT;
			let acc = 0;
			const at = p.chords.find((c) => (acc += c.beats) > fin.land + 1e-6 || c.beats === 0);
			if (at)
				this.at(land - 1.15, () => {
					this.swellInto(land, 1.05, 0.9, at);
					this.cymbalInto(land, 1.05, 1);
				});
			this.at(land, (t) => {
				this.bigBoom(t, 1, 38);
				this.swell(t, 1);
			});
			this.at(cut, (t) => {
				this.glide(mg, 0, t, 0.025);
				this.glide(this.hits.gain, 0, t, 0.025);
				this.glide(this.ret.gain, 0.3, t, 0.08);
				this.ret.gain.setTargetAtTime(1, t + 2.5, 1.5);
				this.glide(this.amb.gain, 0, t, 1.2);
				if (this.layer) this.dropLayer(this.layer, t, 0.03);
				this.layer = null;
			});
		}

		// The place under it, crossfaded through the flight.
		if (!this.bed || this.bedRegion !== p.region) {
			const old = this.bed;
			if (old) {
				old.out.gain.cancelScheduledValues(now);
				old.out.gain.setValueAtTime(old.out.gain.value, now);
				old.out.gain.linearRampToValueAtTime(0, now + (flying ? t0 - now + 0.5 : 2));
				for (const s of old.srcs) s.stop(now + 4);
				const f = old.srcs[0];
				if (f) f.onended = () => old.out.disconnect();
			}
			this.bed = this.makeBed(p.region, now, flying ? t0 - now + 1 : first ? 5 : 2);
			this.bedRegion = p.region;
		}
	}

	/** The lantern goes out at `t`: every bus and the hall's input cut, not faded, the chord gone; only the hall's tail
	 *  rings on, 22 dB down, so what is heard is the silence; at `back` all return, and the place is heard through the
	 *  dome. */
	private blackout(t: number, back: number, level: number): void {
		const buses: [GainNode, number][] = [[this.music, level], [this.hits, HITS], [this.lone, 1], [this.amb, 1], [this.sfx, SFX], [this.wet, level]];
		for (const [g, v] of buses) {
			g.gain.cancelScheduledValues(t);
			g.gain.setTargetAtTime(0, t, 0.004);
			g.gain.setValueAtTime(0, back);
			g.gain.linearRampToValueAtTime(v, back + 0.02);
		}
		this.ret.gain.cancelScheduledValues(t);
		this.ret.gain.setTargetAtTime(0.08, t, 0.01);
		this.ret.gain.setValueAtTime(0.08, back);
		this.ret.gain.linearRampToValueAtTime(1, back + 0.5);
		if (this.layer) this.dropLayer(this.layer, t, 0.004);
		this.layer = null;
		this.dome.frequency.setValueAtTime(320, back);
	}

	flight(seconds = FLIGHT): void {
		if (this.closed) return;
		const now = this.ctx.currentTime;
		this.flightAt = now;
		this.landAt = now + seconds;
		if (!this.started || !this.part) return;
		const t = now + 0.01;
		const d = seconds;
		// A breath: the chord's forces dip while the camera flies, so the landing swells out of a hush.
		this.glide(this.chordBus.gain, 0.35, t, 0.25);
		this.glide(this.padLevel.gain, 0.5 * this.part.strings * 0.3, t, 0.25);
		this.glide(this.choirLevel.gain, this.part.choir * 0.3, t, 0.25);
		// The rise: a Shepard tone climbing faster with each chapter, and hand drums and a shaker that speed up and
		// swell into the landing, all on one bus the comet's turn can cut.
		const bus = this.gain(1);
		bus.connect(this.hits);
		this.send(bus, 0.6);
		this.rise = bus;
		this.shepard(t, d, 1 + 0.35 * this.index, 0.035 + 0.01 * this.index, bus);
		const hits = 10 + 2 * this.index;
		for (let i = 0; i < hits; i++) {
			const x = i / hits;
			const ti = t + d * x ** 0.65 * 0.97;
			this.shake(ti, i % 4 === 0, 0.3 + 0.9 * x, bus);
			if (i % 4 === 0) this.handDrum(ti, i % 8 === 0, 0.3 + 0.7 * x, bus);
		}
		const n = this.noiseSrc();
		const bp = this.filter('bandpass', 400, 0.9);
		bp.frequency.setValueAtTime(400, t);
		bp.frequency.exponentialRampToValueAtTime(5000, t + d - 0.05);
		const a = this.gain(0);
		a.gain.setValueAtTime(0, t);
		a.gain.linearRampToValueAtTime(0.05, t + d - 0.06);
		a.gain.linearRampToValueAtTime(0, t + d);
		n.connect(bp).connect(a).connect(this.sfx);
		this.send(a, 0.5);
		this.run([n], [bp, a], t, t + d + 0.2);
	}

	settle(): void {
		if (this.closed || this.settledAt !== null) return;
		this.settledAt = this.ctx.currentTime;
	}

	// Effects: a pool of voices, each through its own fader (stolen when the pool is full) and, with a position, an
	// HRTF panner.
	private voice(level: number, dur: number, at: Vec3 | undefined, wet: number): Voice {
		const now = this.ctx.currentTime;
		this.voices = this.voices.filter((v) => v.end > now);
		if (this.voices.length >= VOICES) {
			let q = 0;
			let ql = Infinity;
			this.voices.forEach((v, i) => {
				const l = v.level * clamp((v.end - now) / Math.max(0.01, v.end - v.t0));
				if (l < ql) {
					ql = l;
					q = i;
				}
			});
			const old = this.voices.splice(q, 1)[0];
			if (old) {
				old.out.gain.cancelScheduledValues(now);
				old.out.gain.setTargetAtTime(0, now, 0.012);
				for (const s of old.srcs) {
					try {
						s.stop(now + 0.08);
					} catch {
						// not started yet: it stops at its own end
					}
				}
			}
		}
		const out = this.gain(1);
		const nodes: AudioNode[] = [out];
		let tail: AudioNode = out;
		if (at) {
			const p = this.ctx.createPanner();
			p.panningModel = 'HRTF';
			p.distanceModel = 'inverse';
			p.refDistance = 20;
			p.rolloffFactor = 0.9;
			p.maxDistance = 600;
			p.positionX.value = at[0];
			p.positionY.value = at[1];
			p.positionZ.value = at[2];
			out.connect(p);
			tail = p;
			nodes.push(p);
		}
		tail.connect(this.sfx);
		if (wet > 0) {
			const w = this.gain(wet);
			tail.connect(w).connect(this.wet);
			nodes.push(w);
		}
		const v: Voice = { out, level, t0: now, end: now + dur, srcs: [], nodes };
		this.voices.push(v);
		return v;
	}
	private track(v: Voice, srcs: AudioScheduledSourceNode[], nodes: AudioNode[], t: number, end: number): void {
		v.srcs = srcs;
		v.end = end;
		this.run(srcs, [...nodes, ...v.nodes], t, end);
	}
	/** Noise through a filter whose frequency moves through `fs` (Hz) over `d` seconds. */
	private sweep(v: Voice, t: number, type: BiquadFilterType, q: number, fs: number[], d: number, g: GainNode): void {
		const n = this.noiseSrc();
		const f = this.filter(type, fs[0] ?? 1000, q);
		fs.forEach((x, i) => {
			if (i === 0) f.frequency.setValueAtTime(x, t);
			else f.frequency.exponentialRampToValueAtTime(x, t + (d * i) / (fs.length - 1));
		});
		n.connect(f).connect(g).connect(v.out);
		this.track(v, [n], [f, g], t, t + d + 0.3);
	}

	cue(name: Cue, strength = 1, at?: Vec3): void {
		if (!this.started || this.closed || this.muted || this.paused || !this.part) return;
		const now = this.ctx.currentTime;
		// A keystroke (the cursor typing `hello, world`): each one plays, however close. 'key' joins film-scenes.ts's
		// Cue union when a scene sends it; until then the comparison is on the string.
		if ((name as string) === 'key') {
			this.key(now + 0.003, clamp(strength));
			return;
		}
		const gap = GAP[name] ?? 0.15;
		if (now - (this.lastCue.get(name) ?? -9) < gap) return;
		this.lastCue.set(name, now);
		const s = clamp(strength);
		const chord = this.harmony();
		const notes = chord.notes;
		const t = now + 0.005;
		const pick = () => notes[Math.floor(this.rand() * notes.length)] ?? 62;
		switch (name) {
			case 'impact': {
				const v = this.voice(0.5 * s, 2, at, 0.8);
				const g = this.env(this.gain(0), t, 0.55 * s, 0.004, 0.25);
				const o = this.osc('sine', 120);
				o.frequency.setValueAtTime(120, t);
				o.frequency.exponentialRampToValueAtTime(38, t + 0.2);
				o.connect(g).connect(v.out);
				const n = this.noiseSrc();
				const f = this.filter('lowpass', 420, 0.8);
				const ng = this.env(this.gain(0), t, 0.3 * s, 0.003, 0.08);
				n.connect(f).connect(ng).connect(v.out);
				this.track(v, [o, n], [g, f, ng], t, t + 1.8);
				break;
			}
			case 'thud': {
				const v = this.voice(0.35 * s, 1, at, 0.4);
				const g = this.env(this.gain(0), t, 0.38 * s, 0.003, 0.12);
				const o = this.osc('sine', 110);
				o.frequency.setValueAtTime(110, t);
				o.frequency.exponentialRampToValueAtTime(40, t + 0.12);
				o.connect(g).connect(v.out);
				const n = this.noiseSrc();
				const f = this.filter('lowpass', 600, 0.7);
				const ng = this.env(this.gain(0), t, 0.18 * s, 0.002, 0.04);
				n.connect(f).connect(ng).connect(v.out);
				this.track(v, [o, n], [g, f, ng], t, t + 0.9);
				break;
			}
			case 'clack': {
				const v = this.voice(0.2 * s, 0.25, at, 0.25);
				const f0 = 700 + this.rand() * 500;
				const o = this.osc('triangle', f0);
				o.frequency.setValueAtTime(f0, t);
				o.frequency.exponentialRampToValueAtTime(f0 * 0.6, t + 0.05);
				const g = this.env(this.gain(0), t, 0.26 * s, 0.001, 0.018);
				o.connect(g).connect(v.out);
				const n = this.noiseSrc();
				const f = this.filter('bandpass', 2200 + this.rand() * 1200, 2.5);
				const ng = this.env(this.gain(0), t, 0.4 * s, 0.001, 0.008);
				n.connect(f).connect(ng).connect(v.out);
				this.track(v, [o, n], [g, f, ng], t, t + 0.2);
				break;
			}
			case 'tick': {
				const v = this.voice(0.06 * s, 0.12, at, 0.2);
				const o = this.osc('sine', mtof(pick() + 36));
				const g = this.env(this.gain(0), t, 0.07 * s, 0.001, 0.014);
				o.connect(g).connect(v.out);
				this.track(v, [o], [g], t, t + 0.1);
				break;
			}
			case 'chime': {
				const up = [...notes].sort((a, b) => a - b);
				this.chimeAt = (this.chimeAt + 1) % Math.max(1, up.length);
				const v = this.voice(0.05 * s, 3, at, 0);
				this.bell(t, (up[this.chimeAt] ?? 62) + 24, 0.05 * s, v.out, 0.9);
				this.track(v, [], [], t, t + 3);
				break;
			}
			case 'success': {
				const v = this.voice(0.07 * s, 3, at, 0.9);
				const up = [...notes].sort((a, b) => a - b);
				const srcs: OscillatorNode[] = [];
				const nodes: AudioNode[] = [];
				[(up[up.length - 2] ?? 66) + 12, (up[up.length - 1] ?? 69) + 12].forEach((m, i) => {
					const f = mtof(m);
					const ti = t + i * 0.11;
					const car = this.osc('sine', f);
					const mod = this.osc('sine', f);
					const mg = this.gain(0);
					mg.gain.setValueAtTime(f * 1.2, ti);
					mg.gain.exponentialRampToValueAtTime(f * 0.1, ti + 0.6);
					mod.connect(mg).connect(car.frequency);
					const g = this.gain(0);
					g.gain.setValueAtTime(0, ti);
					g.gain.linearRampToValueAtTime(0.06 * s, ti + 0.005);
					g.gain.setTargetAtTime(0, ti + 0.005, 0.6);
					car.connect(g).connect(v.out);
					srcs.push(car, mod);
					nodes.push(mg, g);
				});
				this.track(v, srcs, nodes, t, t + 3);
				break;
			}
			case 'error': {
				const v = this.voice(0.08 * s, 0.6, at, 0.3);
				const bass = chord.bass || 38;
				const f = this.filter('lowpass', 650, 1);
				const g = this.env(this.gain(0), t, 0.07 * s, 0.006, 0.09);
				const o1 = this.osc('triangle', mtof(bass + 24));
				const o2 = this.osc('triangle', mtof(bass + 25));
				o1.connect(f);
				o2.connect(f);
				f.connect(g).connect(v.out);
				this.track(v, [o1, o2], [f, g], t, t + 0.6);
				break;
			}
			case 'rise': {
				const v = this.voice(0.08 * s, 1.7, at, 0.6);
				const g = this.gain(0);
				g.gain.setValueAtTime(0, t);
				g.gain.linearRampToValueAtTime(0.07 * s, t + 1.35);
				g.gain.linearRampToValueAtTime(0, t + 1.45);
				this.sweep(v, t, 'highpass', 0.8, [250, 6000], 1.4, g);
				break;
			}
			case 'rumble': {
				const v = this.voice(0.25 * s, 2.2, at, 0.3);
				const g = this.gain(0);
				g.gain.setValueAtTime(0, t);
				g.gain.linearRampToValueAtTime(0.8 * s, t + 0.5);
				g.gain.setTargetAtTime(0, t + 0.9, 0.35);
				this.sweep(v, t, 'lowpass', 1.2, [70, 140, 60], 2, g);
				break;
			}
			case 'whoosh': {
				const v = this.voice(0.1 * s, 0.7, at, 0.4);
				const g = this.gain(0);
				g.gain.setValueAtTime(0, t);
				g.gain.linearRampToValueAtTime(0.11 * s, t + 0.22);
				g.gain.setTargetAtTime(0, t + 0.24, 0.1);
				this.sweep(v, t, 'bandpass', 1.4, [300, 2200, 500], 0.5, g);
				break;
			}
			case 'swish': {
				const v = this.voice(0.15 * s, 0.35, at, 0.2);
				const g = this.gain(0);
				g.gain.setValueAtTime(0, t);
				g.gain.linearRampToValueAtTime(0.2 * s, t + 0.08);
				g.gain.setTargetAtTime(0, t + 0.09, 0.05);
				this.sweep(v, t, 'bandpass', 2, [1800, 5200, 1500], 0.22, g);
				break;
			}
			case 'servo': {
				const v = this.voice(0.1 * s, 0.45, at, 0.15);
				const o = this.osc('sawtooth', 170);
				o.frequency.setValueAtTime(170, t);
				o.frequency.linearRampToValueAtTime(250, t + 0.3);
				const f = this.filter('bandpass', 1300, 4);
				const g = this.gain(0);
				g.gain.setValueAtTime(0, t);
				g.gain.linearRampToValueAtTime(0.14 * s, t + 0.04);
				g.gain.setValueAtTime(0.14 * s, t + 0.26);
				g.gain.linearRampToValueAtTime(0, t + 0.34);
				o.connect(f).connect(g).connect(v.out);
				this.track(v, [o], [f, g], t, t + 0.4);
				break;
			}
			case 'spark': {
				const v = this.voice(0.1 * s, 0.4, at, 0.3);
				const n = this.noiseSrc();
				const f = this.filter('highpass', 3000, 0.7);
				const g = this.gain(0);
				for (let i = 0; i < 6; i++) {
					const ti = t + this.rand() * 0.28;
					g.gain.setValueAtTime((0.08 + this.rand() * 0.12) * s, ti);
					g.gain.setTargetAtTime(0, ti + 0.001, 0.004);
				}
				n.connect(f).connect(g).connect(v.out);
				this.track(v, [n], [f, g], t, t + 0.35);
				break;
			}
			case 'pulse': {
				const v = this.voice(0.25 * s, 1, at, 0.3);
				const f = mtof((chord.bass || 38) + 12);
				const o = this.osc('sine', f * 2);
				o.frequency.setValueAtTime(f * 2, t);
				o.frequency.exponentialRampToValueAtTime(f, t + 0.1);
				const g = this.env(this.gain(0), t, 0.26 * s, 0.004, 0.12);
				o.connect(g).connect(v.out);
				this.track(v, [o], [g], t, t + 0.9);
				break;
			}
			case 'shimmer':
				this.shimmer(t, s, at);
				break;
			case 'thunder': {
				const v = this.voice(0.4 * s, 5, at, 0);
				this.thunder(t, s, s > 0.6, v.out, 0);
				this.track(v, [], [], t, t + 5);
				break;
			}
			case 'lightning': {
				// The storm's first lightning on the dome brings its BOOM.
				if (this.part.strike && !this.struck) {
					this.struck = true;
					this.bigBoom(t + 0.05, this.part.strike, (this.layer?.chord.bass ?? 26) + 12);
				}
				// The crack: a bright burst and crackle; then close thunder.
				const v = this.voice(0.45 * s, 5, at, 0.5);
				const n = this.noiseSrc();
				const f = this.filter('highpass', 1500, 0.7);
				const g = this.env(this.gain(0), t, 0.4 * s, 0.001, 0.05);
				for (let i = 0; i < 7; i++) {
					const ti = t + 0.03 + this.rand() * 0.18;
					g.gain.setValueAtTime((0.1 + this.rand() * 0.15) * s, ti);
					g.gain.setTargetAtTime(0, ti + 0.001, 0.008);
				}
				n.connect(f).connect(g).connect(v.out);
				this.track(v, [n], [f, g], t, t + 0.5);
				this.thunder(t + 0.3, s, true, v.out, 0);
				v.end = t + 5;
				break;
			}
			case 'launch': {
				// A brilliant whoosh up and away, a rising glint, and a kick under it.
				const v = this.voice(0.3 * s, 1.8, at, 0.6);
				const g = this.gain(0);
				g.gain.setValueAtTime(0, t);
				g.gain.linearRampToValueAtTime(0.22 * s, t + 0.75);
				g.gain.setTargetAtTime(0, t + 0.8, 0.25);
				this.sweep(v, t, 'bandpass', 1.2, [250, 8000], 0.9, g);
				const top = Math.max(...notes);
				const o = this.osc('sine', mtof(top));
				o.frequency.setValueAtTime(mtof(top), t);
				o.frequency.exponentialRampToValueAtTime(mtof(top + 24), t + 0.9);
				const og = this.gain(0);
				og.gain.setValueAtTime(0, t);
				og.gain.linearRampToValueAtTime(0.035 * s, t + 0.7);
				og.gain.setTargetAtTime(0, t + 0.9, 0.3);
				o.connect(og).connect(v.out);
				o.start(t);
				o.stop(t + 2.5);
				o.onended = () => og.disconnect();
				this.thump(t, 0.3 * s, 0.2, v.out);
				break;
			}
			case 'arrive':
				this.shimmer(t, 0.8 * s, at);
				this.thump(t, 0.22 * s, 0.35, this.sfx, 110, 45);
				this.swell(t, 0.6 * s);
				break;
			case 'ignite': {
				// In peaks each device that wakes adds a voice: five notes rising through the chord, each held.
				const w = this.part.id === 'peaks' ? WAKE[this.woken] : undefined;
				if (w) {
					this.woken++;
					this.note(t, w[0], w[1], w[2], w[3]);
					this.shimmer(t, 0.5 * s, at);
				} else {
					this.shimmer(t, s, at);
					this.thump(t, 0.25 * s, 0.4, this.sfx, 90, 35);
				}
				break;
			}
		}
	}

	camera(eye: Vec3, at: Vec3, dt: number): void {
		if (!this.started || this.closed) return;
		const l = this.ctx.listener;
		let fx = at[0] - eye[0];
		let fy = at[1] - eye[1];
		let fz = at[2] - eye[2];
		const fl = Math.hypot(fx, fy, fz) || 1;
		fx /= fl;
		fy /= fl;
		fz /= fl;
		if (l.positionX) {
			l.positionX.value = eye[0];
			l.positionY.value = eye[1];
			l.positionZ.value = eye[2];
			l.forwardX.value = fx;
			l.forwardY.value = fy;
			l.forwardZ.value = fz;
			l.upX.value = 0;
			l.upY.value = 1;
			l.upZ.value = 0;
		} else {
			l.setPosition(eye[0], eye[1], eye[2]);
			l.setOrientation(fx, fy, fz, 0, 1, 0);
		}
		const last = this.lastEye;
		this.lastEye = [eye[0], eye[1], eye[2]];
		if (!last || dt <= 0) return;
		const v = Math.hypot(eye[0] - last[0], eye[1] - last[1], eye[2] - last[2]) / Math.max(dt, 1 / 240);
		if (v > 600) return; // a cut, not a move
		this.speed += (v - this.speed) * (1 - Math.exp(-dt * 7));
		const w = clamp(this.speed / 90);
		const now = this.ctx.currentTime;
		this.wind.gain.setTargetAtTime(0.004 + 0.2 * w ** 1.4, now, 0.06);
		this.windFilter.frequency.setTargetAtTime(280 + 2600 * w, now, 0.08);
		this.rumble.gain.setTargetAtTime(0.5 * w ** 1.2, now, 0.1);
	}

	setMuted(muted: boolean): void {
		if (muted === this.muted || this.closed) return;
		this.muted = muted;
		try {
			localStorage.setItem(KEY, muted ? '1' : '0');
		} catch {
			// storage refused (private mode): the choice holds for this film only
		}
		const now = this.ctx.currentTime;
		const g = this.mute.gain;
		g.cancelScheduledValues(now);
		g.setValueAtTime(g.value, now);
		g.linearRampToValueAtTime(muted ? 0 : 1, now + 0.15);
		const live = this.live;
		if (!live) return;
		if (muted)
			setTimeout(() => {
				if (this.muted && !this.closed) void live.suspend();
			}, 220);
		else if (!this.paused) void live.resume();
	}

	close(): void {
		if (this.closed) return;
		this.closed = true;
		if (this.timer) clearInterval(this.timer);
		for (const u of this.undo) u();
		const now = this.ctx.currentTime;
		const g = this.fade.gain;
		g.cancelScheduledValues(now);
		g.setValueAtTime(g.value, now);
		g.linearRampToValueAtTime(0, now + 0.4);
		const live = this.live;
		if (live) setTimeout(() => void live.close().catch(() => {}), 450);
	}
}

function storedMute(): boolean {
	try {
		return localStorage.getItem(KEY) === '1';
	} catch {
		return false;
	}
}

/** The film's score on a new AudioContext; call it inside the press that opens the film. Null without Web Audio. */
export function createScore(): Score | null {
	if (typeof AudioContext === 'undefined') return null;
	let ctx: AudioContext;
	try {
		ctx = new AudioContext({ latencyHint: 'interactive' });
	} catch {
		return null;
	}
	return new Engine(ctx, { live: ctx, muted: storedMute(), seed: (Math.random() * 2 ** 32) >>> 0 });
}

/** The score on any context with a fixed seed, its scheduler run by `pump`: for rendering it offline. */
export function scoreOn(ctx: BaseAudioContext, seed = 7): ManualScore {
	return new Engine(ctx, { live: null, muted: false, seed });
}

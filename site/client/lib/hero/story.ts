/**
 * What moves in "First fire", as a function of time: `at(t, input)` gives the engine's `Frame` for second `t` (bones,
 * lights, which lamps burn, the terminal's text). mount.ts calls it at stepped times (sprites move like a game's) and
 * gives the shaders the running clock, so the grass, the fire and the air move smoothly.
 *
 * The robot and the fox are simulated, not keyframed: behave.ts steps the two of them (where they walk, what they
 * do, each foot) at `DT`, and this file runs that simulation up to the second asked for and dresses the result: the
 * skeletons (rig.ts) turn their poses into bones; the fire, the lamps, the gauges, the reels and the birds follow the
 * story's clock and the day's. The simulation is deterministic and starts the same way every time, so the same second
 * with the same inputs gives the same frame; asked for an earlier second, it starts again from the beginning.
 *
 * Two clocks. The day, `DAY` seconds (sky.ts): afternoon, a golden hour, dusk and night, dawn. And the fire story,
 * `S` seconds on its own clock: it starts by itself each dusk (`STORY_AT`, once both have walked to their marks) and
 * whenever the terminal, the firebox or the fox is pressed (`input.pressed`). The robot strikes a key; the fox stands
 * and flicks its burning tail back onto the terminal (`S.touch`); a spark runs down the cable (`S.catch`); fire
 * blooms behind the firebox's glass, the gauges swing, the lamps come on one after another up the machine, smoke and
 * sparks leave the stack; the robot throws its arms up and the fox's tail fluffs; it holds, then sinks back to embers.
 *
 * `lit` slots: 0 the fire, 1 embers in the grate and vent, 2..7 the machine's lamps from the lowest, 8 the lamp on the
 * post, 9 daylight (dust, butterflies), 10 the stove, 11 the fox's tail, 12 the robot's eyes, 13 night (fireflies),
 * 14 sparks adrift, 15 power in the cabinets.
 */
import { Math } from './dmath';
import { birdBones, wormCards } from './birds';
import { squirrelBones } from './squirrel';
import { worksBones } from './projects';
import { BURNS, DT, KETTLE_MOUTH, S, STORY_AT, Sim, type SimEvent, TERMINAL_FRONT, THORN_PAD, askedScenes, groundAt, rehearsal } from './behave';
import type { Frame, LightSpec } from './engine';
import { type M4, type V3, about, add, chain, clamp, hex, ident, lerp3, mul, rotY, rotZ, scale, smooth, translate, xform } from './math';
import { THORN } from './foxacts';
import { flicker, reelsAt } from './motion';
import { ABONE, foxBones, robotBones } from './rig';
import { CLEAR, DAY, type Weather, hour, weatherAt } from './sky';
import { type Fns, type WriteOpts, fits, headOf, read, write } from './state';
import { BONE, BONES, C, FLOOR, KETTLE_SPOUT, PLACES, SCREEN, STOVE, onDesk } from './world';

export { DAY } from './sky';
export { S, STORY_AT } from './behave';
/** Steps a second for everything on bones and cards: the page draws a new frame of them only this often (mount.ts). */
export const FPS = 12;
/** The moment the stills show: night falling, the fire up, every lamp on, the robot's arms up, the fox's tail fluffed. */
export const STILL_TIME = STORY_AT + 6.9;
/** What can be pressed: the terminal, the fox, the robot. The last two are kept where those two are (`at`). */
export const CLICKS: { at: V3; who: 'terminal' | 'fox' | 'robot' }[] = [
	{ at: SCREEN, who: 'terminal' },
	{ at: [0, 0, 0], who: 'fox' },
	{ at: [0, 0, 0], who: 'robot' },
];

export type Input = {
	pointer: V3;
	push: number;
	wind: number;
	/** When the terminal, the firebox or the fox was last pressed (the clock's second), or a time long ago. */
	pressed: number;
	/** When the fox and the robot were last poked: each answers in its own way. */
	poked: [number, number];
	/** When the page's Copy button was last pressed (behave.ts `SimInput.copied`). */
	copied?: number;
	/** A press on open ground: x, z and when. The fox goes to look. */
	sent?: [number, number, number];
	/** The weather of this step (sky.ts); fair when left out. */
	weather?: Weather;
};
export const REST: Input = { pointer: [0, -50, 0], push: 0, wind: 1, pressed: -1e9, poked: [-1e9, -1e9] };

/** 0 before 0, up past 1 (a flare), settling at 1. */
const flare = (x: number) => (x <= 0 ? 0 : 1 - Math.exp(-x * 5) * Math.cos(x * 7) + 0.35 * Math.exp(-((x - 0.28) ** 2) / 0.02));
const bump = (x: number, at: number, w: number) => Math.exp(-((x - at) ** 2) / (w * w));
const hash = (n: number) => {
	const s = Math.sin(n * 127.1) * 43758.5453;
	return s - Math.floor(s);
};
/** The igniter's spark (blue-white) and the gas's first flame (blue), on the firebox's burner. */
const SPARK_BLUE: V3 = [0.75, 0.88, 1];
const LICK_BLUE: V3 = [0.35, 0.55, 1];
function along(pts: V3[], u: number): V3 {
	const f = clamp(u) * (pts.length - 1);
	const i = Math.min(pts.length - 2, Math.floor(f));
	const k = f - i;
	return [pts[i][0] + (pts[i + 1][0] - pts[i][0]) * k, pts[i][1] + (pts[i + 1][1] - pts[i][1]) * k, pts[i][2] + (pts[i + 1][2] - pts[i][2]) * k];
}
const IDENT = ident();
const STEAM = hex('#e9e4f0');
const SMOKE = hex('#6b6f78');
/** The clover's moth: a warm pale buff. */
const MOTH = hex('#e8dcc0');
/**
 * A coyote's eyeshine (behave.ts `Sim.visitorEyes`): the tapetum throws light back the way it came, tinted its own
 * yellow-green gold (coyotes "shine greenish-gold": Gese, in wildaboututah.org "The eyes have it"; "yellow-green",
 * Buckmasters "Ask the Biologist"), times the colour of the light it comes from: the fire's amber, the robot's warm
 * lamps. Each eye a point about an art pixel across (`EYESHINE_R`, half of it); never above white.
 */
const TAPETUM: V3 = [0.78, 0.95, 0.45];
const EYESHINE_FIRE: V3 = [1.0, 0.82, 0.55];
const EYESHINE_LAMP: V3 = hex('#ffd98a');
const EYESHINE_R = 0.021;

/** The fire after the story: how strong it burns on (of the blaze's 1), and for how many seconds before it starts to die down. */
const LOW = 0.5;
let held = false;
/** Keeps the firebox lit from now on, at any hour (the page's `?hero-fire=1`; a still's `fire`). */
export const holdFire = (on = true) => {
	held = on;
};

// ---- the simulation behind the frames ----
const SEED = 1;
/** Asked for a second further ahead than this many steps, the simulation starts afresh a day before it instead of walking there. */
const FAR = Math.round((3 * DAY) / DT);
// (Made at the first `at`, not when the module loads: a worker that loads it only for the model never needs one.)
let sim: Sim | null = null;
/**
 * What the simulation was begun with: a rehearsal (behave.ts `rehearsal`'s text) and scenes asked for (behave.ts
 * `askedScenes`' text), or ''. scripts/hero-shot.ts `--rehearse` sets `globalThis.__heroRehearse`, for a still of an act
 * of the robot's that the day would not bring to that second, and `--scene` `globalThis.__heroScenes`.
 */
let rehearsed = '';
const begin = (rehearse: string, scenes: string) => {
	const s = new Sim(SEED);
	if (rehearse) s.rehearse(rehearsal(rehearse));
	if (scenes) s.asked = askedScenes(scenes);
	return s;
};
/**
 * The input the opening is walked with, as the still is (mount.ts `still`: fair, seed 1): so the page's first live
 * frame is the still's, whatever the visit's weather goes on to be (it is the page's input from the next step on).
 */
export const OPENING: Input = { ...REST, weather: weatherAt(STILL_TIME, { seed: 1, origin: 0, force: 'clear', calm: false }) };
/** The opening's step: the still's second on the frames' steps (mount.ts `tick` rounds so). */
export const OPENING_TICK = Math.round(Math.round(STILL_TIME * FPS) / FPS / DT);
/**
 * The functions the simulation's graph holds, each with why it keeps no state of its own: a record of the simulation
 * (state.ts) keeps the reader's function at each and cannot see what one has closed over, so it refuses any other.
 */
export const SIM_FNS: Fns = {
	r: 'math.ts rng: its state is its own key st, which the record holds',
	lightR: 'rng (r)',
	visitR: 'rng (r)',
	thornR: 'rng (r)',
	spellR: 'rng (r)',
	stalkR: 'rng (r)',
	chaseR: 'rng (r)',
	in: "rng's helpers: they call it",
	pick: "rng's helpers",
	s: "rng's helpers",
	land: "behave.ts landing: the walker's level and the deck's fields, read each call",
	roomFast: "the fox's arrows over its own fields, read each call",
	tailCost: "the fox's arrows",
	tailSweep: "the fox's arrows",
	tailFits: "the fox's arrows",
	lastAt: "body.ts Give: the last step's rig, read only by posedPts and drawnPts (scripts/hero-collide-check.ts) after a step, which sets it again",
	wetAt: "sky.ts weatherAt: the spell's wetness, a function of the second",
	tall: 'Sim.deck: which solids stand as walls on a level',
};
/** A simulation as the page's restore begins one: begun, and stepped once on the opening's input (which builds what it builds on first use). */
const reference = () => {
	const s = begin('', '');
	s.step(OPENING);
	return s;
};
const walkedTo = (tick: number) => {
	const s = begin('', '');
	while (s.tick < tick) s.step(OPENING);
	return s;
};
/**
 * The step the opening's record is of: the last before the opening at which the next step makes both walkers'
 * routines anew (the story gathering them at dusk, behave.ts `startStory`). A routine is a generator, and where it
 * is and its locals are in no key, so no record holds one (state.ts); after that step none of the old ones runs again.
 * The page walks the rest, from there to the opening.
 */
function recordTick(): number {
	const s = begin('', '');
	let at = -1;
	while (s.tick < OPENING_TICK) {
		const [r, f] = [s.robot.run, s.fox.run];
		s.step(OPENING);
		if (r && f && s.robot.run !== r && s.fox.run !== f) at = s.tick - 1;
	}
	if (at < 0) throw new Error('story: no step before the opening makes both routines anew, so no record of it can be written');
	return at;
}
/**
 * The opening's record (scripts/pictures.ts `state`, made with the still by scripts/hero-shot.ts): the simulation
 * walked to `recordTick`, as bytes against a reference begun as `restore` begins one; its head is that step and the
 * opening's. `plant` plants a fault (state.ts `WriteOpts.omit`, `WriteOpts.short`). Two more simulations, one walked
 * and one begun, tell the record what is shared.
 */
export function opening(plant: Pick<WriteOpts, 'omit' | 'short'> = {}): Uint8Array {
	const at = recordTick();
	const drop = "the next step makes both walkers' routines anew (story.ts `recordTick`)";
	return write(walkedTo(at), { ref: reference(), apart: [walkedTo(at), reference()], fns: SIM_FNS, head: [at, OPENING_TICK], drop, ...plant });
}
/**
 * The page's simulation made the record's (`opening`), from which it is walked on to the opening instead of from the
 * start; false when `time` is not the opening's, and false, saying why on the console, when the record is not of this
 * code's opening or does not fit this code (state.ts `fits`, checked before any of it is read): the page walks from
 * the start then, slower and the same. Never throws: a stale record costs the page time, not its picture.
 */
export function restore(rec: Uint8Array, time: number): boolean {
	if (Math.max(0, Math.round(time / DT)) !== OPENING_TICK) return false;
	const s = reference();
	const refuse = (why: string) => {
		console.warn(`hero: the opening's record is refused, the simulation walked from the start: ${why}`);
		return false;
	};
	const why = fits(rec, s);
	if (why) return refuse(why);
	const [at, to] = headOf(rec);
	if (to !== OPENING_TICK || !(at! < OPENING_TICK)) return refuse(`story: a record for step ${to} (from ${at}), and this code's opening is step ${OPENING_TICK}`);
	try {
		// (Its layout was held to this code's above; what else does not fit, read names.)
		read(rec, s, true);
	} catch (e) {
		return refuse(e instanceof Error ? e.message : String(e));
	}
	if (s.tick !== at) return refuse(`story: a record whose simulation is at step ${s.tick}, and its head says ${at}`);
	sim = s;
	rehearsed = '|';
	return true;
}
/**
 * For scripts/hero-state-check.ts: a simulation restored from `rec` and walked on to the opening, as the page does,
 * or one walked there from the start.
 */
export function openingSim(rec: Uint8Array | null): Sim {
	if (!rec) return walkedTo(OPENING_TICK);
	const s = reference();
	read(rec, s);
	while (s.tick < OPENING_TICK) s.step(OPENING);
	return s;
}
/** The simulation at second `time`: stepped on from where it was, or begun again when `time` is behind it or far ahead. */
function simAt(time: number, input: Input, by = Infinity): Sim {
	const target = Math.max(0, Math.round(time / DT));
	const g = globalThis as { __heroRehearse?: string; __heroScenes?: string };
	const asked = `${g.__heroRehearse ?? ''}|${g.__heroScenes ?? ''}`;
	if (!sim || asked !== rehearsed) {
		rehearsed = asked;
		sim = begin(g.__heroRehearse ?? '', g.__heroScenes ?? '');
	} else if (target < sim.tick || target - sim.tick > FAR) {
		sim = begin(g.__heroRehearse ?? '', g.__heroScenes ?? '');
		// A whole number of days in, so the hour is right; the day before the one asked for, so the two are in their routine.
		sim.tick = Math.max(0, Math.floor(time / DAY) - 1) * Math.round(DAY / DT);
	}
	while (sim.tick < target && performance.now() < by) sim.step(input);
	return sim;
}
/**
 * Steps the simulation toward second `time` until `by` (`performance.now()`), and says whether it got there: mount.ts
 * walks it to the still's second in slices, so the page and the GPU's set-up run between them; `at` then only draws.
 */
export const walk = (time: number, input: Input, by: number): boolean => simAt(time, input, by).tick >= Math.max(0, Math.round(time / DT));
/** Whether a press now would start the story (it does not while the two are on their way to their marks, or it runs). */
export const canStart = (_time?: number, _pressed?: number) => sim?.canStart ?? false;
/** What happened in the simulation after second `from`, up to second `to`: footfalls, keys, a yawn, a shake, a splash. */
export const cues = (from: number, to: number): SimEvent[] => (sim?.events ?? []).filter((e) => e.time > from && e.time <= to);

/** The frame at second `time`: the page's simulation stepped there. */
export const at = (time: number, input: Input): Frame => frameOf(simAt(time, input), time, input);
/**
 * The frame of simulation `w` as it stands, at second `time`. For a script that steps a simulation of its own and
 * directs it (scripts/hero-fox-sound-render.ts tells the fox to nap); the page goes through `at`.
 */
export function frameOf(w: Sim, time: number, input: Input): Frame {
	const d = w.d;
	const st = w.story;
	const inStory = st.phase === 'run';
	const s = inStory ? st.s : -1;
	const { night } = hour(d);
	const bones: M4[] = [];
	const lit: number[] = new Array(16).fill(0);

	// ---- the fire and the lamps ----
	// Once caught it stays lit: it sinks from the story's blaze to a low fire, burns so for a good while and dies down
	// slowly. And there is a fire every night whoever came to light it: if the two are late to their marks (rain), it
	// comes up by itself at the second the spark would have reached it, and burns low until the morning. (`holdFire` keeps it lit at any hour, for looking.)
	const out = smooth(S.settle, S.settle + 3, s);
	const kept = held ? 1 : Math.max(1 - smooth(BURNS, BURNS + 14, w.time - w.caught), smooth(STORY_AT + S.catch, STORY_AT + S.catch + 2.5, d) * (1 - smooth(57, 66, d)));
	const low = LOW * kept * (0.86 + 0.14 * Math.sin(time * 0.9) * Math.sin(time * 0.37 + 1));
	// (A Copy while it burns stirs it: it flickers up for a moment.)
	const fire = Math.max(inStory ? flare(s - S.catch) * (1 - out) : 0, low) * (1 + 0.8 * bump(w.time - w.stoked, 0.3, 0.3));
	// How bright it burns this moment is `fire` times motion.ts `flicker`, on the smooth clock (sky.ts `ambient`): the
	// flame's height, its light, its image in the water and its sound are that one number. This step's value is the
	// same, for whoever reads a frame that `ambient` has not seen.
	lit[0] = fire * flicker(time);
	lit[1] = 0.16 + 0.84 * clamp(fire) + 0.05 * Math.sin(time * 2.1);
	for (let i = 0; i < 6; i++) lit[2 + i] = inStory ? flare((s - (S.run + i * 0.2)) * 1.8) * (1 - smooth(S.settle + (5 - i) * 0.3, S.settle + (5 - i) * 0.3 + 0.4, s)) : 0;
	// The post's lamp comes on with the dusk; it is old, and dips now and then.
	lit[8] = (0.1 + 0.9 * Math.max(smooth(0.15, 0.6, night), w.gloom)) * (0.94 - 0.5 * bump((time * 0.21) % 1, 0, 0.03) + 0.05 * Math.sin(time * 13));
	lit[9] = 1 - smooth(0.2, 0.7, night);
	lit[10] = 0.8 + 0.15 * Math.sin(time * 9);
	const touch = inStory ? bump(s, S.touch, 0.14) : 0;
	// The tail's flame: a flare as it touches the terminal; small and spitting in the rain.
	const flame = w.fox.flame * (1 + 0.12 * w.rainy * Math.sin(time * 21) * Math.sin(time * 5.3));
	lit[11] = (1 + 0.9 * touch + 0.08 * Math.sin(time * 15)) * flame;
	lit[12] = w.robot.eyes;
	lit[13] = smooth(0.5, 1, night) * (1 - 0.6 * clamp(fire));
	lit[14] = clamp(fire) * smooth(S.catch + 0.3, S.catch + 2, s);
	lit[15] = 0.3 + 0.7 * clamp(fire);

	// ---- the robot and the fox ----
	const rp = w.robot.pose;
	const fp = w.fox.pose;
	const robot = robotBones(rp, bones);
	const fox = foxBones(fp, bones);
	// (The fox up on the machine, or in the air on a jump there: over what its feet are on, `rise` up.)
	const fm = w.fox.mover;
	const under = fm.level || fm.flight ? (fp.ground[0] + fp.ground[1] + fp.ground[2] + fp.ground[3]) / 4 + fp.rise : groundAt(fp.x, fp.z);
	CLICKS[1].at = [fp.x, under + 0.26, fp.z];
	CLICKS[2].at = [rp.x, groundAt(rp.x, rp.z) + 0.6, rp.z];
	const tailTip = fox.tailTip;

	// ---- the machine and the place ----
	const power = clamp(fire);
	PLACES.needles.forEach((p, i) => {
		// A knock on the glass makes the needle under it jump.
		const kick = w.kick * (i === 1 ? 0.5 : 0.12);
		const a = 0.95 - (1.5 + 0.2 * i) * power * (1 - 0.25 * Math.exp(-(inStory ? Math.max(0, s - S.catch) : 99) * 0.8) * Math.cos((s - S.catch) * 9 + i)) + 0.04 * Math.sin(time * 3 + i * 2) - kick;
		bones[[BONE.needleA, BONE.needleB, BONE.needleC][i]] = about(p, rotZ(a));
	});
	// (The reels are drawn by the shader from `Frame.spin`, on the smooth clock: sky.ts `ambient`. These two bones only say the same angles to whoever reads them.)
	const reels = reelsAt(d, DAY);
	bones[BONE.reelA] = about(PLACES.reels[0], rotZ(reels[0].angle));
	bones[BONE.reelB] = about(PLACES.reels[1], rotZ(reels[1].angle));
	// The kettle's lid rattles on its steam now and then; it jumps when the robot comes to look.
	// (In the robot's hand, to put out the tail fire, the kettle goes where the hand does, its lid with it: behave.ts `Robot.kettle`.)
	const kettle = w.robot.kettle ?? IDENT;
	bones[BONE.kettle] = kettle;
	bones[BONE.lid] = mul(kettle, translate(0, w.robot.kettle ? 0 : 0.02 * Math.max(0, Math.sin(time * 19)) * smooth(0.0, 0.5, Math.sin(time * 0.8)) + 0.05 * w.lid * Math.abs(Math.sin(time * 11.5)), 0));
	// The crumb on the robot's palm while it holds one out (behave.ts `Robot.crumb`); else shrunk to nothing.
	bones[BONE.crumb] = w.robot.crumb ?? scale(0, 0, 0);
	// (The sliver lies where it lands this long, then is lost in the grass.)
	const THORN_FLY_SEEN = THORN.pull.fly + 4;
	// The thorn (behave.ts scene `thorn`, `Sim.thornTick`): the sliver in the pad, in the robot's fingertips, flicked
	// away and lying where it lands a little while; the strip in the robot's other hand going onto the paw as it is
	// wound on, worn, slid off in the fox's teeth and dropped, then lying on the ground till the next dawn.
	{
		const th = w.thorn;
		const none = scale(0, 0, 0);
		const leg = bones[th.paw ? ABONE.foxRFl : ABONE.foxLFl];
		const fly = w.time - th.flick;
		let sliver = none;
		if (th.in) sliver = chain(leg, translate(THORN_PAD[0], THORN_PAD[1], THORN_PAD[2]), rotZ(-0.35));
		// (Held, it stands up out of the fingers, held up to be seen.)
		else if (th.held) sliver = chain(translate(...w.thornTip()), rotY(rp.h), rotZ(Math.PI));
		else if (fly >= 0 && fly < THORN_FLY_SEEN) {
			const u = clamp(fly / THORN.pull.fly);
			const p = lerp3(th.from, th.to, u);
			sliver = chain(translate(p[0], p[1] + 0.006 + THORN.pull.arc * Math.sin(Math.PI * u), p[2]), rotY(rp.h), rotZ(Math.PI / 2 + 14 * u));
		}
		bones[BONE.thornSliver] = sliver;
		const wrapping = w.robot.act === 'bandageWrap';
		bones[BONE.thornBand] = (th.worn || wrapping) && !th.mouth
			? chain(leg, translate(0, -0.142 - 0.05 * th.off, 0), scale(1 - 0.25 * th.off, Math.max(0.02, (th.worn ? 1 : th.wrap) * (1 - 0.7 * th.off)), 1 - 0.25 * th.off), translate(0, 0.142, 0))
			: none;
		const lying = w.bandageLying;
		bones[BONE.thornStrip] = wrapping
			? chain(translate(...(w.robot.leadR ? robot.handL : robot.handR)), rotY(rp.h + Math.PI / 2), scale(Math.max(0.05, 1 - th.wrap), 1, 1))
			: th.mouth
				? chain(translate(...fox.nose), rotY(w.fox.mover.h + 1.3), rotZ(-0.9), translate(0.095, 0, 0))
				: lying
					? chain(translate(lying.x, groundAt(lying.x, lying.z) + 0.006, lying.z), rotY(lying.yaw))
					: none;
	}
	// The birds (birds.ts): their daily trips and what the Sim asked of them. sky.ts `ambient` sets the same bones again
	// on the smooth clock, so the wingbeat is drawn at the screen's rate.
	const birdMoves = w.birdMoves.slice();
	birdBones(bones, time, (input.weather ?? CLEAR).wetAt, birdMoves);
	// The squirrel (squirrel.ts), from the legs the Sim planned: sky.ts `ambient` poses it again on the smooth clock.
	const squirrel = w.squirrel.legs.slice();
	squirrelBones(bones, squirrel, time);
	// What the robot builds (projects.ts): each part where it is, on the heap, in its hands, laid out or fitted.
	worksBones(w, bones);
	for (let i = 0; i < BONES; i++) if (!bones[i]) bones[i] = IDENT;

	// ---- cards: the flame on the fox's tail, its sparks, the butterfly, a splash, the spark on the cable ----
	const cards: number[] = [];
	const card = (p: V3, size: number, kind: number, phase: number, slot: number, aspect: number, col: V3, strength = 1) => cards.push(p[0], p[1], p[2], size, kind, phase, slot, aspect, col[0], col[1], col[2], strength);
	// The worms first (birds.ts `wormCards`, `WORMS` of them): sky.ts `ambient` redraws them on the smooth clock with the
	// birds, so one in the robin's beak stays in it.
	wormCards(cards, 0, time, (input.weather ?? CLEAR).wetAt, birdMoves);
	card(add(tailTip, [0, -0.04, 0]), 0.24, 0, 0.5, 11, 1, C.verm);
	// At a trot the flame sheds sparks that hang where the tail was.
	const pace = clamp((w.fox.pace - 0.75) / 0.5);
	if (pace > 0.02)
		w.fox.wake.forEach((q, i) => {
			if (i === 0) return;
			card([q[0], tailTip[1] + 0.03 * i - 0.02, q[1]], (0.085 - 0.014 * i) * pace, 4, 0, 12, 0, i < 2 ? C.yellow : C.ember, 0);
		});
	// In the rain it hisses: a wisp of steam off it.
	if (w.rainy > 0.05) card(add(tailTip, [0, 0.1, 0]), 0.1 * w.rainy, 2, 0.37, 11, 0, C.cream);
	// Steam from the kettle's spout, where the kettle is.
	const spout = xform(kettle, KETTLE_SPOUT);
	for (let i = 0; i < 3; i++) card(spout, 0.12, 2, i / 3, 13, 0, STEAM);
	// The tail fire (behave.ts `Sim.blaze`): small flames in a dry tuft, sparks, a thin smoke; put out, a hiss of steam;
	// while the kettle pours, its water in a falling string. It never spreads past its spot.
	const bz = w.blaze;
	const size = w.blazeSize;
	const bg = groundAt(bz.x, bz.z);
	if (size > 0.01) {
		for (let k = 0; k < 4; k++) {
			const a = k * 1.9 + 0.4;
			const r = (k ? 0.07 : 0) * (0.5 + 0.5 * size);
			card([bz.x + Math.cos(a) * r, bg + 0.02, bz.z + Math.sin(a) * r], (k ? 0.17 : 0.26) * size, 0, 0.13 + k * 0.29, 10, 1, k % 2 ? C.yellow : C.verm);
		}
		for (let k = 0; k < 3; k++) card([bz.x, bg + 0.1, bz.z], 0.045 * size, 3, 0.21 + k * 0.33, 10, 0, C.ember);
		for (let k = 0; k < 2; k++) card([bz.x, bg + 0.3, bz.z], 0.2 * size, 2, k / 2 + 0.1, 10, 1, SMOKE);
	}
	const hiss = w.time - bz.out;
	if (bz.out > bz.lit && hiss >= 0 && hiss < 3.5) {
		const k = 1 - smooth(1.2, 3.5, hiss);
		for (let i = 0; i < 5; i++) card([bz.x + 0.06 * Math.cos(i * 1.3), bg + 0.08, bz.z + 0.06 * Math.sin(i * 1.3)], 0.26 * k, 2, i / 5 + 0.05, 13, 0, STEAM);
	}
	if (w.robot.pouring > 0.02 && w.robot.kettle) {
		const mouth = xform(kettle, KETTLE_MOUTH);
		const to: V3 = [bz.x, bg + 0.03, bz.z];
		for (let i = 0; i < 6; i++) {
			const u = (time * 2.6 + i / 6) % 1;
			const p = lerp3(mouth, to, u);
			card([p[0], p[1] + 0.12 * Math.sin(Math.PI * u) * (1 - u), p[2]], 0.05 * w.robot.pouring, 4, 0, 12, 0, [0.82, 0.9, 0.95], 0);
		}
	}
	// The butterfly the fox watches (by day).
	// (It does not loop on the GPU, strength 0: its phase is its heading instead, so it faces the way it flies.)
	card([w.fly.x, w.fly.y, w.fly.z], 0.13, 5, w.fly.heading, 9, 0, C.yellow, 0);
	// The moth over the clover up the meadow (the fox pounces at it when it finds it there): small and pale.
	card([w.moth.x, w.moth.y, w.moth.z], 0.085, 5, w.moth.heading, 9, 0, MOTH, 0);
	// A night visitor's eyes at the meadow's edge (`TAPETUM`): dim with the fire's light alone, up as the lamps find
	// them; each its own, as its head turns and its lids shut (kind 12: still, flat, no line round it).
	const ve = w.visitorEyes();
	if (ve)
		for (let k = 0; k < 2; k++) {
			const g = Math.min(1, ve.glow[k]);
			if (g < 0.03) continue;
			const light = lerp3(EYESHINE_FIRE, EYESHINE_LAMP, ve.lamp);
			card(ve.eyes[k], EYESHINE_R, 12, 0, 0, 0, [TAPETUM[0] * light[0] * g, TAPETUM[1] * light[1] * g, TAPETUM[2] * light[2] * g], 1);
		}
	// A foot down in a puddle: drops thrown up and out.
	for (const e of w.events) {
		const age = w.time - e.time;
		if (e.kind !== 'splash' || age < 0 || age > 0.42) continue;
		for (let k = 0; k < 5; k++) {
			const a = k * 1.2566 + e.x * 7;
			const r = (0.22 + 0.1 * hash(k + e.time)) * e.strength;
			card([e.x + Math.cos(a) * r * age * 2.4, groundAt(e.x, e.z) + 0.03 + (1.5 + 0.5 * hash(k * 3 + e.time)) * e.strength * age - 4.9 * age * age, e.z + Math.sin(a) * r * age * 2.4], 0.05 * (1 - age / 0.42), 4, 0, 12, 0, [0.82, 0.9, 0.92], 0);
		}
	}
	const lights: LightSpec[] = [];
	const door = PLACES.door;
	const f1 = clamp(fire, 0, 1.4);
	lights.push({ pos: [door[0], door[1], door[2] + 0.9], radius: 2.5 + 6 * Math.sqrt(clamp(fire)), col: [3.4 * f1, 1.55 * f1, 0.45 * f1] });
	for (let i = 0; i < 5; i++) {
		const p = PLACES.lamps[i];
		const k = clamp(lit[2 + i], 0, 1.3);
		lights.push({ pos: [p[0], p[1], p[2] + 0.25], radius: 2.8, col: [2.0 * k, 1.3 * k, 0.5 * k] });
	}
	lights.push({ pos: [PLACES.post[0] + 0.3, PLACES.post[1] - 0.5, PLACES.post[2] + 0.3], radius: 4.2 + 1.4 * night, col: [(2.3 + 2.2 * night) * lit[8], (1.5 + 1.3 * night) * lit[8], (0.62 + 0.3 * night) * lit[8]] });
	// The screen's glow: on the desk, and on whoever stands at it; it jumps when a key is struck, and at the tail's touch.
	const glow = (0.6 + 0.9 * night) * (1 + 0.5 * w.robot.struck);
	lights.push({ pos: onDesk(0, SCREEN[1], 0.5), radius: 2.1, col: [(0.3 + 2 * touch) * glow, (0.9 + touch) * glow, 0.55 * glow] });
	const tl = lit[11] * (0.7 + 0.8 * night);
	lights.push({ pos: add(tailTip, [0, 0.15, 0]), radius: 1.9, col: [1.7 * tl, 0.8 * tl, 0.25 * tl] });
	lights.push({ pos: [STOVE[0], STOVE[1] + 0.35, STOVE[2]], radius: 1.3 + 0.5 * night, col: [1.1 * lit[10], 0.5 * lit[10], 0.15] });
	lights.push({ pos: [-0.9, FLOOR + 1.1, -0.55], radius: 2.2, col: [0.35 * glow, 0.6 * glow, 0.5 * glow] });
	// The splice fizzing in the wet (sky.ts `Weather.fizz`, world.ts `PLACES.splice`), its light the twelfth (engine.ts
	// `MAX_LIGHTS`): at each crack a blue-white burst at the joint for three frames, its light on the wet stone and the
	// water's rim for two, and a spray of sparks in short falling arcs (each with two fainter points where it just was),
	// all gone in well under a second; then a puff of steam off the wet spot. Under reduced motion (`glow` 0) the steam only.
	const wz = input.weather;
	if (wz?.fizz) {
		const fz = wz.fizz;
		const at0 = PLACES.splice;
		const blue: V3 = [0.5, 0.72, 1];
		const trail: V3 = [0.36, 0.52, 0.95];
		fz.pops.forEach((pop, j) => {
			const a = wz.sinceFizz - pop;
			const k = fz.k * (j ? 0.6 : 1) * fz.glow;
			if (a < 0 || a > 0.6 || k <= 0) return;
			if (a < 0.05) card(add(at0, [0, 0.13, 0]), 0.03 + 0.1 * k * (1 - a / 0.05), 4, 0, 12, 0, blue, 1);
			if (a < 0.034) lights.push({ pos: add(at0, [0, 0.14, 0.12]), radius: 1.7, col: [2.6 * k, 3.8 * k, 6.4 * k] });
			const n = 5 + Math.round(4 * k);
			for (let i = 0; i < n; i++) {
				const h = (m: number) => hash(fz.at * 13.1 + j * 7.3 + i * 3.7 + m);
				const life = 0.18 + 0.3 * h(1);
				if (a > life) continue;
				const turn = 6.2832 * h(2);
				const out = (0.7 + 1.1 * h(3)) * k;
				const up = (0.9 + 1.4 * h(4)) * k;
				const along = (u: number): V3 => [at0[0] + Math.cos(turn) * out * u, Math.max(FLOOR + 0.01, at0[1] + 0.08 + up * u - 4.9 * u * u), at0[2] + Math.sin(turn) * out * u];
				const fade = 1 - a / life;
				card(along(a), 0.01 + 0.02 * fade, 4, 0, 12, 0, blue, 0.55 + 0.45 * fade);
				for (const b of [0.014, 0.03]) if (a > b) card(along(a - b), 0.006 + (0.014 - 0.2 * b) * fade, 4, 0, 12, 0, trail, 0.55);
			}
		});
		const sf = wz.sinceFizz - 0.08;
		if (sf > 0 && sf < 1.8) {
			const k = fz.k * smooth(0, 0.15, sf) * (1 - smooth(0.6, 1.8, sf));
			for (let i = 0; i < 4; i++) card([at0[0] + 0.05 * Math.cos(i * 1.6), at0[1] + 0.08 + 0.12 * sf, at0[2] + 0.05 * Math.sin(i * 1.6)], 0.12 * k, 2, i / 4 + 0.05, 13, 0, STEAM);
		}
	}
	// The tail fire's light: it comes up with the flames over seconds and flickers gently (never a flash).
	if (size > 0.01) {
		const k = size * (0.88 + 0.12 * Math.sin(time * 6.3) * Math.sin(time * 2.1 + 1));
		lights.push({ pos: [bz.x, bg + 0.3, bz.z], radius: 1.1 + 1.1 * size, col: [2.2 * k, 1.0 * k, 0.28 * k] });
	}
	if (inStory && s > S.touch && s < S.catch + 0.05) {
		// The spark: off the terminal where the tail touched it, slow off the mark, fast down the cable.
		const u0 = clamp((s - S.touch) / (S.catch - S.touch));
		const u = u0 * u0 * (3 - 2 * u0) * 0.6 + u0 * 0.4;
		const p = along(PLACES.cable, u);
		card(add(p, [0, 0.04, 0]), 0.15, 4, 0, 12, 0, C.yellow, 0);
		for (let k = 1; k <= 5; k++) card(add(along(PLACES.cable, u - k * 0.014), [0, 0.04, 0]), 0.11 - k * 0.014, 4, 0, 12, 0, k < 3 ? C.yellow : C.ember, 0);
		lights.push({ pos: add(p, [0, 0.25, 0]), radius: 1.8, col: [2.6, 1.4, 0.4] });
	}
	if (touch > 0.3) card(TERMINAL_FRONT, 0.2 * touch, 4, 0, 12, 0, C.yellow, 0);
	// The burner lit (behave.ts `Igniter`): a blue-white spark at it on each of the igniter's ticks, held three frames,
	// and at the catch a brief lick of blue flame along it before the fire takes over. Tiny and low on the door's glass.
	const L = w.lighting;
	const u = L ? w.time - L.at : -1;
	if (L && u >= 0 && u < L.dur + 0.4) {
		const g = PLACES.doorGlass;
		const burner: V3 = [g[0], g[1] - 0.62 * g[2], g[3] + 0.05];
		for (const t of L.ticks) {
			const age = u - t;
			if (age < 0 || age >= 1 / FPS) continue; // every tick on the one step that follows it
			const j = hash(t * 37);
			card(add(burner, [0.08 * (j - 0.5), 0.02 * j, 0]), 0.055 * (1 - 4 * age), 4, 0, 12, 0, SPARK_BLUE, 0);
			card(add(burner, [0.08 * (j - 0.5) + 0.03 * (hash(t * 53) - 0.5), 0.03 + 0.03 * hash(t * 71), 0]), 0.022, 4, 0, 12, 0, SPARK_BLUE, 0);
		}
		// (The lick: a row of small blue tongues along the burner, up in a few hundredths of a second as the gas takes,
		// each flickering, and gone under the fire in under half a second.)
		const c = u - L.dur + 0.05;
		if (c >= 0 && c < 0.4) {
			const k = c < 0.06 ? c / 0.06 : 1 - (c - 0.06) / 0.34;
			const f = Math.floor(u * 30);
			for (let i = 0; i < 9; i++) {
				const x = (i - 4) * 0.022;
				card(add(burner, [x, 0.012 + 0.02 * hash(i * 3 + f), 0]), (0.034 + 0.016 * hash(i * 7 + f)) * k, 4, 0, 12, 0, LICK_BLUE, 0);
				if (i % 2) card(add(burner, [x, 0.04 + 0.03 * hash(i * 5 + f) + 0.08 * c, 0]), 0.02 * k, 4, 0, 12, 0, SPARK_BLUE, 0);
			}
		}
	}
	return { time, bones, birdMoves, squirrel, lights, lit, fire, scroll: w.screen.lines - 1 + smooth(0, 0.25, w.time - w.screen.at), typed: w.screen.typed, prints: w.printsNow(), wind: input.wind, pointer: input.pointer, push: input.push, cards: new Float32Array(cards) };
}

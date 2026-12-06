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
import { BIRD_PIVOT, RIG } from './actors';
import { BURNS, DT, S, STORY_AT, Sim, type SimEvent, TERMINAL_FRONT, groundAt, rehearsal } from './behave';
import type { Frame, LightSpec } from './engine';
import { type M4, type V3, about, add, clamp, ident, mul, rotY, rotZ, smooth, translate } from './math';
import { flicker, reelsAt } from './motion';
import { foxBones, robotBones } from './rig';
import { DAY, type Weather, hour } from './sky';
import { BONE, C, FLOOR, PLACES, SCREEN, STOVE, onDesk } from './world';

export { DAY } from './sky';
export { S, STORY_AT } from './behave';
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
function along(pts: V3[], u: number): V3 {
	const f = clamp(u) * (pts.length - 1);
	const i = Math.min(pts.length - 2, Math.floor(f));
	const k = f - i;
	return [pts[i][0] + (pts[i + 1][0] - pts[i][0]) * k, pts[i][1] + (pts[i + 1][1] - pts[i][1]) * k, pts[i][2] + (pts[i + 1][2] - pts[i][2]) * k];
}
const IDENT = ident();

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
let sim = new Sim(SEED);
/** The rehearsal the simulation was begun with (behave.ts `rehearsal`'s text; none: ''). scripts/hero-shot.ts `--rehearse` sets `globalThis.__heroRehearse` for a still of an act of the robot's that the day would not bring to that second. */
let rehearsed = '';
/** The simulation at second `time`: stepped on from where it was, or begun again when `time` is behind it or far ahead. */
function simAt(time: number, input: Input): Sim {
	const target = Math.max(0, Math.round(time / DT));
	const asked = (globalThis as { __heroRehearse?: string }).__heroRehearse ?? '';
	if (asked !== rehearsed) {
		rehearsed = asked;
		sim = new Sim(SEED);
		if (asked) sim.rehearse(rehearsal(asked));
	} else if (target < sim.tick || target - sim.tick > FAR) {
		sim = new Sim(SEED);
		if (asked) sim.rehearse(rehearsal(asked));
		// A whole number of days in, so the hour is right; the day before the one asked for, so the two are in their routine.
		sim.tick = Math.max(0, Math.floor(time / DAY) - 1) * Math.round(DAY / DT);
	}
	while (sim.tick < target) sim.step(input);
	return sim;
}
/** Whether a press now would start the story (it does not while the two are on their way to their marks, or it runs). */
export const canStart = (_time?: number, _pressed?: number) => sim.canStart;
/** What happened in the simulation after second `from`, up to second `to`: footfalls, keys, a yawn, a shake, a splash. */
export const cues = (from: number, to: number): SimEvent[] => sim.events.filter((e) => e.time > from && e.time <= to);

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
	robotBones(rp, bones);
	const fox = foxBones(fp, bones);
	CLICKS[1].at = [fp.x, groundAt(fp.x, fp.z) + 0.26, fp.z];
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
	bones[BONE.lid] = translate(0, 0.02 * Math.max(0, Math.sin(time * 19)) * smooth(0.0, 0.5, Math.sin(time * 0.8)) + 0.05 * w.lid * Math.abs(Math.sin(time * 11.5)), 0);
	RIG.birds.forEach((b, i) => {
		const beat = time * 0.9 + i * 0.37;
		const k = Math.floor(beat);
		const u = beat - k;
		const yaw = (hash(k + i * 17) - 0.5) * 2.2;
		const prev = (hash(k - 1 + i * 17) - 0.5) * 2.2;
		const hopNow = hash(k * 3 + i) > 0.6 ? Math.sin(Math.PI * clamp(u / 0.25)) * 0.06 : 0;
		// Each bird leaves its perch for a while, twice a day, and comes back the way it went (behave.ts `birdSight`
		// has the same flight: the two below look up at it).
		const ft = (d + i * 19) % 36;
		const away = smooth(20, 21.6, ft) - smooth(29, 30.6, ft);
		const side = i === 0 ? -1 : 1;
		const flight: V3 = [side * 9 * away, 3.2 * Math.sin(Math.PI * Math.min(1, away * 1.4)) + 2 * away + 0.12 * Math.sin(time * 16) * (away > 0.01 && away < 0.99 ? 1 : 0), -5 * away];
		const bodyM = translate(flight[0], flight[1] + hopNow * (1 - away), flight[2]);
		bones[i === 0 ? BONE.birdA : BONE.birdB] = bodyM;
		bones[i === 0 ? BONE.birdAHead : BONE.birdBHead] = mul(bodyM, about(BIRD_PIVOT(b.at), rotY(prev + (yaw - prev) * smooth(0, 0.12, u))));
	});
	for (let i = 0; i < 48; i++) if (!bones[i]) bones[i] = IDENT;

	// ---- cards: the flame on the fox's tail, its sparks, the butterfly, a splash, the spark on the cable ----
	const cards: number[] = [];
	const card = (p: V3, size: number, kind: number, phase: number, slot: number, aspect: number, col: V3, strength = 1) => cards.push(p[0], p[1], p[2], size, kind, phase, slot, aspect, col[0], col[1], col[2], strength);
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
	// The butterfly the fox watches (by day).
	// (It does not loop on the GPU, strength 0: its phase is its heading instead, so it faces the way it flies.)
	card([w.fly.x, w.fly.y, w.fly.z], 0.13, 5, w.fly.heading, 9, 0, C.yellow, 0);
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
	return { time, bones, lights, lit, fire, scroll: w.screen.lines - 1 + smooth(0, 0.25, w.time - w.screen.at), typed: w.screen.typed, prints: w.printsNow(), wind: input.wind, pointer: input.pointer, push: input.push, cards: new Float32Array(cards) };
}

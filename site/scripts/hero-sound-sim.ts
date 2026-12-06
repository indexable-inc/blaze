/**
 * A simulated minute of "First fire" for scripts/hero-sound-render.ts, bundled into a headless page. It poses a
 * `Frame` the way the story does (the bones, the `lit` slots, the spark's card), steps it 12 times a second, and runs
 * the real ear (client/lib/hero/ear.ts `Listener`) and the real sound (client/lib/hero/sound.ts) on it in an
 * OfflineAudioContext: so a render hears what the page would, from the same numbers, without a GPU.
 *
 * The minute (72 s, one whole day of the scene, from before dawn round to night):
 *   0  night ends, dawn from 4 s;  2 the robot types (keys), all the time it is home;
 *   12 the terminal is pressed: the spark runs down the cable 12.3..14.9, the burner's gas opens at 13.35 and its
 *      igniter ticks (behave.ts `igniter`, seed 1's), the firebox catches at 15, the machine's
 *      lamps come on 15.5..18, the gauges swing, the stack puffs at 19.5;
 *   20..23 the fox hops (paws), 22 the fox is poked;  30..38 the robot walks to the gauges and back (feet);
 *   40 a bird leaves the wire, back at 52;  44..48 the pointer brushes through the grass;
 *   48 the camp stove is lit (the kettle simmers, its lid rattles);  55..62 the fire dies to embers, lamps go off;
 *   4..11 the thorn scene's beats, close together (the yelp, the licks, the whimper, the thorn out and its tink, the
 *      bandage wound), its second whimper at 23.4, the licks of the robot's hand at 24.8 and 25.3, the bandage pulled
 *      off at 54.5;  58 the fox yawns;  night from about 64 with the post lamp;
 *   14.5 the squirrel chatters at the robot from the ground, 16.4..18.4 scolds from the crate stack, 27 cracks a nut up
 *      on the catwalk's rail.
 * The weather over it (`weatherAt`; the world's own weather replaces it once it publishes one):
 *   clear and breezy to 22;  22..28 the cloud comes over and the wind rises;  28..31 the first
 *   separate drops;  31..44 a shower (lightning at 37 and 41.5, a far rumble after);  44..50 it eases, the drips go on
 *   and slow;  48..56 it clears;  62.. a little fog.
 * Three short scenes show the listener's head (space.ts; scripts/hero-space-check.ts renders and measures them):
 * `walk`, the fox trotting left to right across the front, then again behind the machine; `zoom`, the fox sniffing
 * at its place while the view closes in on its head and out again; `thunder`, two strokes in the wood on the left, a
 * far one (only its roll) and a nearer one (its crack).
 */
// The engine first, as the page loads it: world.ts and shaders.wgsl.ts import each other through it.
import { type Frame } from '../client/lib/hero/engine';
import { cameraAxes } from '../client/lib/hero/frames';
import { RIG } from '../client/lib/hero/actors';
import { type Beat, S, type SimEvent, igniter } from '../client/lib/hero/behave';
import { type Cue, Listener, type ViewNow, headFor } from '../client/lib/hero/ear';
import { type M4, type V3, add, chain, clamp, ident, lerp, lerp3, mulS, rng, rotZ, smooth, translate } from '../client/lib/hero/math';
import { ABONE, RB } from '../client/lib/hero/rig';
import { type Family, type SoundKind, createHeroSound } from '../client/lib/hero/sound';
import { type EarLaw, type Spot, Voice, earsOf } from '../client/lib/hero/space';
import { CLEAR, type Strike, type Weather, pourOf } from '../client/lib/hero/sky';
import { REST, type Input } from '../client/lib/hero/story';
import { BONE, DESK, FLOOR, FOX, PLACES, ROBOT, SCREEN, SOLIDS, TREE } from '../client/lib/hero/world';
import type { SqSound } from '../client/lib/hero/squirrel';

export const SECONDS = 72;
const FPS = 12;
const RATE = 60;
/** The day's second the minute starts at (sky.ts: dawn is about 56). */
const DAY_FROM = 50;

/**
 * The minute's weather at second `t` (a fixed script, so a render is repeatable; the page runs sky.ts `weatherAt`):
 * `wet` is how wet the ground is now (it fills while it rains and dries slowly), the hollows fill slower.
 */
function weatherAt(t: number, wet: number, since: number): Weather {
	const cloud = smooth(22, 28, t) * (1 - smooth(48, 56, t));
	const rain = 0.06 * smooth(28, 29, t) * (1 - smooth(30.5, 31, t)) + 0.85 * smooth(30.5, 34, t) * (1 - smooth(43, 50, t));
	const flash = [37, 41.5].some((f) => t >= f && t < f + 0.15) ? 1 : 0;
	const kind: Weather['kind'] = rain > 0.02 ? 'rain' : wet > 0.25 ? 'clearing' : cloud > 0.55 ? 'overcast' : 'clear';
	return { ...CLEAR, kind, wet, pool: wet * 0.8, rain, wind: 1 + 0.7 * smooth(22, 30, t) * (1 - smooth(44, 52, t)), cloud, fog: 0.5 * smooth(62, 70, t), flash, sinceFlash: since };
}

/**
 * A storm cell for the thunder render (`scene: 'storm'`): a dark storm held the whole minute, strokes coming in far,
 * nearer, near and going away again (second, metres, bearing in radians). `scene: 'rain'` is the same minute as a
 * plain shower with no strokes, to compare the storm's level with; `scene: 'storm-still'` the storm without its
 * strokes (its beds alone: the thunder is what the storm has over it).
 */
export type Scene = 'day' | 'storm' | 'storm-still' | 'rain' | Space;
/** The listener's scenes (see the header). */
export type Space = 'walk' | 'zoom' | 'thunder';
const SPACES: readonly Scene[] = ['walk', 'zoom', 'thunder'];
const isSpace = (s: Scene): s is Space => SPACES.includes(s);
const CELL: [number, number, number][] = [
	[3, 5200, 0.6],
	[13, 3900, 1.0],
	[22, 2300, 1.6],
	[30, 1200, 2.2],
	[38, 420, 2.9],
	[46, 700, 3.6],
	[54, 1800, 4.4],
	[63, 4200, 5.0],
];
function sceneWeather(scene: Exclude<Scene, 'day' | Space>, t: number): Weather {
	const storm = scene !== 'rain';
	const last = scene === 'storm' ? CELL.filter(([at]) => at <= t).pop() : undefined;
	const since = last ? t - last[0] : 1e6;
	const w: Weather = { ...CLEAR, kind: 'rain', cloud: 1, rain: storm ? 1 : 0.75, wet: 1, pool: 1, wind: storm ? 1.7 : 1.3, gloom: storm ? 1 : 0.3, flash: since < 0.15 ? 1 : 0, sinceFlash: since };
	// The splice fizzing in the wet (sky.ts `Weather.fizz`), in all three: a double crack at 9 s, one at 42 s (4 s clear of the strokes).
	const fz = [{ at: 9, k: 0.8, pops: [0, 0.26] }, { at: 42, k: 1, pops: [0] }].filter((f) => f.at <= t && t - f.at < 3).pop();
	if (fz) Object.assign(w, { fizz: { ...fz, glow: 1 }, sinceFizz: t - fz.at });
	if (!last) return w;
	const strike: Strike = { at: last[0], bearing: last[2], distance: last[1], strength: 0.9, strokes: [{ at: 0, k: 1, hold: 0.04 }] };
	// (After a near one the sky opens, as sky.ts says.)
	return Object.assign(w, { strike, pour: pourOf(strike, since) });
}

const at3 = (p: V3) => translate(p[0], p[1], p[2]);
const bump = (t: number, a: number, b: number) => smooth(a, a + 0.3, t) * (1 - smooth(b - 0.3, b, t));

// ---- the listener's scenes ----

/** The machine's middle on the ground (world.ts `SOLIDS`). */
const MACHINE = SOLIDS.find((x) => x.name === 'machine') ?? { x: -2.3, z: -3.25 };
/** Across the picture (the camera's right) and along it, level (mount.ts's yaw). */
const ACROSS: V3 = [Math.SQRT1_2, 0, -Math.SQRT1_2];
const ALONG: V3 = [-Math.SQRT1_2, 0, -Math.SQRT1_2];
/**
 * The fox's walk (`walk`): 0.5..9.5 s left to right across the front, past its place (7 m each side); 12..22 s from
 * the left of the machine, 5 m behind its middle, to the right behind it, where the machine hides it from the head
 * (space.ts `occlusion`) from about a third of the way.
 */
export const WALK = { front: [0.5, 9.5, -7, 7] as const, behind: [12, 22, -9, 1] as const, stride: 0.45 };
export function walkAt(t: number): V3 {
	const leg = t < 11 ? WALK.front : WALK.behind;
	const [t0, t1, u0, u1] = leg;
	const u = lerp(u0, u1, clamp((t - t0) / (t1 - t0)));
	const o: V3 = t < 11 ? [FOX[0], FLOOR, FOX[2]] : [MACHINE.x + ALONG[0] * 5, FLOOR, MACHINE.z + ALONG[2] * 5];
	return [o[0] + ACROSS[0] * u, FLOOR, o[2] + ACROSS[2] * u];
}
/** The view in `zoom`: wide to 4 s, in on the fox's head by 9 (half-height 1), held to 14, out again by 19. */
export function zoomOf(t: number): number {
	return smooth(4, 9, t) * (1 - smooth(14, 19, t));
}
const ZOOM_HALF = 1;
/** `thunder`'s strokes: [second, metres, bearing], both in the wood on the picture's left (the camera's -right). */
export const THUNDER: [number, number, number][] = [
	[0.5, 3000, (3 * Math.PI) / 4],
	[25, 700, (3 * Math.PI) / 4],
];
function spaceWeather(scene: Space, t: number): Weather {
	const calm: Weather = { ...CLEAR, wind: 0.4 };
	if (scene !== 'thunder') return calm;
	const last = THUNDER.filter(([at]) => at <= t).pop();
	const since = last ? t - last[0] : 1e6;
	const w: Weather = { ...calm, kind: 'overcast', cloud: 1, gloom: 0.6, flash: since < 0.15 ? 1 : 0, sinceFlash: since };
	if (!last) return w;
	return { ...w, strike: { at: last[0], bearing: last[2], distance: last[1], strength: 0.9, strokes: [{ at: 0, k: 1, hold: 0.04 }] } };
}
/** The instants of a listener's scene, as behave.ts would tell them. */
function spaceTold(scene: Space): SimEvent[] {
	const at = (t: number) => t + DAY_FROM;
	const out: SimEvent[] = [];
	const fox = (act: Extract<SimEvent, { kind: 'fox' }>['act'], t: number, dur: number, p: V3) => out.push({ kind: 'fox', act, dur, x: p[0], z: p[2], time: at(t), strength: 1 });
	if (scene === 'walk') {
		// A trot: four paws a stride, each a little ahead of the last.
		for (const [t0, t1] of [WALK.front, WALK.behind])
			for (let t = t0; t < t1; t += WALK.stride)
				for (let k = 0; k < 4; k++) {
					const p = walkAt(t + k * 0.1);
					out.push({ kind: 'paw', x: p[0] + (k % 2 ? 0.07 : -0.07), z: p[2], time: at(t + k * 0.1), strength: 0.9 });
				}
		fox('sniff', 13, 2.4, walkAt(13));
		fox('sniff', 21, 2.4, walkAt(21));
	}
	if (scene === 'zoom') for (let t = 1; t < 22; t += 3) fox('sniff', t, 2.4, FOX);
	return out.sort((a, b) => a.time - b.time);
}
/** A wrong head for scripts/hero-space-check.ts's planted bugs: the ears swapped, or nothing hidden. */
export type Plant = 'swap' | 'open';
const PLANTS: Record<Plant, EarLaw> = {
	swap: (s, c, a) => earsOf({ ...s, x: -s.x }, c, a),
	open: (s, c, a) => earsOf({ ...s, occ: 0 }, c, a),
};

/**
 * One voice alone (space.ts `Voice`, as sound.ts makes them) playing `seconds` of white noise from each spot, dry: for
 * scripts/hero-space-check.ts to measure the two ears' level and time differences. Each spot's channels, base64 float32.
 */
export async function probeVoice(a: { spots: Spot[]; seconds: number; plant?: Plant }): Promise<{ L: string; R: string }[]> {
	const sr = 48000;
	const out: { L: string; R: string }[] = [];
	for (const spot of a.spots) {
		const ctx = new OfflineAudioContext(2, Math.round(sr * a.seconds), sr);
		const n = rng(99);
		const b = ctx.createBuffer(1, Math.round(sr * a.seconds), sr);
		const x = b.getChannelData(0);
		for (let i = 0; i < x.length; i++) x[i] = (n() * 2 - 1) * 0.25;
		const src = ctx.createBufferSource();
		src.buffer = b;
		const wet = ctx.createGain();
		const v = new Voice(ctx, ctx.destination, wet, { fog: 0 }, 1, 14000, a.plant ? PLANTS[a.plant] : earsOf);
		v.jump(spot, 0);
		src.connect(v.input);
		src.start(0);
		const buf = await ctx.startRendering();
		out.push({ L: pack(buf.getChannelData(0)), R: pack(buf.getChannelData(1)) });
	}
	return out;
}

const pack = (x: Float32Array) => {
	const b = new Uint8Array(x.buffer, x.byteOffset, x.byteLength);
	let s = '';
	for (let i = 0; i < b.length; i += 0x8000) s += String.fromCharCode(...b.subarray(i, i + 0x8000));
	return btoa(s);
};

/** The head the wide frame stands for (ear.ts `headFor`). */
export const homeHead = () => headFor(wideView());

/** The wide frame's camera (mount.ts `FRAMES.wide`, no pan). */
export function wideView(): ViewNow {
	const yaw = Math.PI / 4;
	const pitch = Math.PI / 6;
	const { right, up } = cameraAxes(yaw, pitch);
	const ih = 675;
	return { centre: add(mulS(right, 1.5), mulS(up, 2.45)), halfH: 4.6, yaw, pitch, shadow: [2, 0, 0, 0], internal: [1200, ih] };
}

const GAUGE: V3 = [-3.2, FLOOR, 0.2];
const PERCH: [V3, V3] = [
	[TREE[0] - 2.4, 3.1, TREE[2] + 2.2],
	[TREE[0] - 1.9, 3.15, TREE[2] + 2.0],
];

/** The pose at step time `t`. */
function pose(t: number, input: Input, space: Space | null = null): Frame {
	const bones: M4[] = Array.from({ length: 48 }, () => ident());
	const lit = new Array<number>(16).fill(0);
	const d = (DAY_FROM + t) % 72;
	const night = smooth(27, 36, d) * (1 - smooth(54, 63, d));

	// The robot: home, typing; 30..38 a walk to the gauges and back.
	const bodyAt = (u: number) => lerp3(ROBOT, GAUGE, u < 30 ? 0 : u < 34 ? smooth(30, 34, u) : u < 34.5 ? 1 : 1 - smooth(34.5, 38.5, u));
	const go = smooth(30, 34, t) * (1 - smooth(34.5, 38.5, t));
	const body = bodyAt(t);
	bones[BONE.robotBody] = at3([body[0], body[1] + RB.seat, body[2]]);
	bones[BONE.robotHead] = chain(bones[BONE.robotBody], translate(0, RB.neck, 0), rotZ(0.1 * Math.sin(t * 0.7)));
	const walking = (t > 30 && t < 34) || (t > 34.5 && t < 38.5);
	// Each foot swings for a quarter second while the other stands: a step every 0.25 s. A swinging foot keeps up
	// with the body; a standing one stays where it came down.
	for (const [i, bone] of [ABONE.robotFootL, ABONE.robotFootR].entries()) {
		const c = t * 2 + i * 0.5;
		const swing = walking && c - Math.floor(c) < 0.5;
		const p = bodyAt(swing ? t : (Math.floor(c) + 0.5 - i * 0.5) / 2);
		bones[bone] = at3([p[0] + (i ? 0.15 : -0.15), FLOOR + (swing ? 0.04 : 0), p[2]]);
	}
	// The hands: a key pressed every 0.25 s, hands in turn, each held down a step (a press lands).
	const home = go < 0.01;
	for (const [i, bone] of [ABONE.robotForeL, ABONE.robotForeR].entries()) {
		const k = Math.floor(t * FPS);
		const press = home && t > 2 && !(t > 12 && t < 16) && k % 6 === (i ? 3 : 0) + 1;
		const held = home && t > 2 && !(t > 12 && t < 16) && k % 6 === (i ? 3 : 0) + 2;
		const hand: V3 = [SCREEN[0] + (i ? 0.1 : -0.1), SCREEN[1] - 0.3 - (press || held ? 0.025 : 0), SCREEN[2] + 0.4];
		bones[bone] = at3([hand[0], hand[1] + RB.fore, hand[2]]);
	}

	// The fox: hops 20..23 (all four paws up and down; their landings and its moments are told as instants, TOLD).
	const hop = !space && t > 20 && t < 23 ? Math.max(0, Math.sin((t - 20) * Math.PI * 2)) * 0.1 : 0;
	const walk = space === 'walk' ? walkAt(t) : null;
	const fox: V3 = walk ? [walk[0], FLOOR + 0.12, walk[2]] : [FOX[0] + (!space && t > 20 && t < 23 ? 0.3 * Math.sin((t - 20) * 1.2) : 0), FLOOR + 0.12 + hop, FOX[2]];
	bones[BONE.foxBody] = at3(fox);
	bones[BONE.foxHead] = at3([fox[0] + 0.2, fox[1] + 0.2, fox[2]]);
	bones[BONE.foxTailTip] = at3([fox[0] - 0.4, fox[1] + 0.2, fox[2]]);
	for (const [k, bone] of [ABONE.foxLFl, ABONE.foxRFl, ABONE.foxLHl, ABONE.foxRHl].entries()) {
		bones[bone] = at3([fox[0] + (k < 2 ? 0.2 : -0.2), fox[1] + 0.05, fox[2] + (k % 2 ? 0.07 : -0.07)]);
	}

	// The fire story: pressed at 12, the spark 12.3..14.9, the catch at 15, the lamps, the puff; dying 55..62.
	const fire = space ? 0 : t < 15 ? 0 : t < 55 ? clamp((t - 15) / 1.2) * (1 + 0.3 * bump(t, 15, 17.5)) : 1 - smooth(55, 62, t);
	lit[0] = fire;
	lit[1] = t > 55 ? 0.6 * (1 - smooth(62, 72, t)) : 0;
	for (let i = 0; i < 6; i++) lit[2 + i] = t > 15.5 + i * 0.5 && t < 56 + i * 0.6 ? 1 : 0;
	lit[8] = night > 0.3 ? 1 : 0;
	lit[10] = t > 48 && t < 66 ? 1 : 0;
	lit[11] = 0.8;
	lit[14] = bump(t, 19.5, 21);
	const cards = new Float32Array(12);
	if (t > 12.3 && t < 14.9) {
		const u = (t - 12.3) / 2.6;
		const p = lerp3(SCREEN, PLACES.door, u);
		cards.set([p[0], p[1], p[2], 0.1, 4]);
	}

	// The machine: reels turn with the power; the gauges swing after the catch.
	const power = clamp(fire);
	bones[BONE.reelA] = chain(at3(PLACES.reels[0]), rotZ(-t * (1.4 + 2.5 * power)));
	for (const [i, bone] of [BONE.needleA, BONE.needleB, BONE.needleC].entries()) {
		const s = t - 15.3 - i * 0.4;
		const a = s < 0 ? 0 : power * (1.2 - Math.exp(-s * 0.6) * Math.cos(s * 6));
		bones[bone] = chain(at3(PLACES.needles[i]), rotZ(-a));
	}
	// The kettle's lid lifts and drops every couple of seconds once it boils.
	const boil = t > 52 && t < 66;
	bones[BONE.lid] = translate(0, boil && (t * 0.6) % 1 < 0.15 ? 0.012 : 0, 0);

	// The birds: A off its perch at 40 and back at 52.
	const flown = t > 40 && t < 52 ? Math.min(1, (t - 40) / 1.5) * (1 - smooth(50.5, 52, t)) : 0;
	bones[BONE.birdA] = translate(flown * -6, flown * 3, flown * 4);
	bones[BONE.birdB] = ident();
	return {
		time: t,
		bones,
		lights: [],
		lit,
		scroll: 0,
		typed: 1,
		wind: input.wind,
		pointer: input.pointer,
		push: input.push,
		cards,
	};
}

/**
 * The instants as behave.ts tells them. The firebox's burner lit: the gas opening the story's `S.catch - S.touch`
 * before the catch at 15, with its igniter's ticks. The fox's: its paws down as each hop lands (20.5, 21.5, 22.5), the
 * chirp at the press (22), a sniff about the ground at 26, a shake as the rain ends (52), a yawn at 57.6, and asleep in
 * the dark a breath every 3.6 s from 62. The thorn scene's beats (behave.ts `Beat`, with foxacts.ts's lengths), told
 * closer together than the scene plays them so the minute holds them all: every one, the silent ones too, so the ear
 * is seen to give voice only to those it should.
 */
/** The thorn scene's beats in the minute (seconds from its start; `p` where told, the fox's place but for the tink). */
const THORN_ROWS: [Beat, 'fox' | 'robot', number, number, number?, V3?][] = [
	['thorn_yelp', 'fox', 4, 0.35],
	['paw_shake', 'fox', 4.4, 0.6],
	['paw_lick', 'fox', 5.2, 1.3],
	['fox_whimper', 'fox', 7, 1.1],
	['paw_take', 'robot', 8.6, 0],
	['thorn_pull', 'robot', 9, 0],
	['thorn_tink', 'robot', 9.4, 0, 1, [FOX[0] - 0.6, FLOOR, FOX[2] - 0.3]],
	['bandage_wrap', 'robot', 9.8, 1.9],
	['paw_test', 'fox', 11.9, 0],
	['fox_whimper', 'fox', 23.4, 1.1, 0.7],
	['hand_lick', 'fox', 24.8, 0],
	['hand_lick', 'fox', 25.3, 0, 0.7],
	['bandage_pull', 'fox', 54.5, 0.5],
];
export const THORN_TOLD: { beat: Beat; who: 'fox' | 'robot'; t: number; dur: number; strength: number; p: V3 }[] = THORN_ROWS.map(([beat, who, t, dur, strength, p]) => ({ beat, who, t, dur, strength: strength ?? 1, p: p ?? FOX }));
/** The squirrel's sounds in the minute (squirrel.ts `SqSound`): what, when, how long, where (its places in the yard). */
const SQUIRREL_ROWS: [SqSound, number, number, V3][] = [
	['chatter', 14.5, 0, [-4.3, FLOOR, 2.0]],
	...Array.from({ length: 4 }, (_, i): [SqSound, number, number, V3] => ['scold', 16.4 + 0.55 * i, 0.33, [-4.22, 1.17, 1.36]]),
	['crack', 27, 0, [-1.25, 3.48, -0.92]],
];
export const SQUIRREL_TOLD = SQUIRREL_ROWS.map(([what, t, dur, p]) => ({ what, t, dur, p }));
/** The burner's lighting in the minute: the second its gas opens, its ticks (seconds from then) and its catch (at 15). */
export const LIGHTING = { at: 15 - (S.catch - S.touch), ...igniter(rng(1), S.catch - S.touch) };
const TOLD: SimEvent[] = (() => {
	const at = (t: number) => t + DAY_FROM;
	const out: SimEvent[] = [];
	out.push({ kind: 'igniter', ticks: LIGHTING.ticks, dur: LIGHTING.dur, x: PLACES.door[0], z: PLACES.door[2], time: at(LIGHTING.at), strength: 1 });
	for (const land of [20.5, 21.5, 22.5])
		for (let k = 0; k < 4; k++) out.push({ kind: 'paw', x: FOX[0] + 0.3 * Math.sin((land - 20) * 1.2), z: FOX[2], time: at(land + 0.03 * k), strength: 0.8 });
	const fox = (act: Extract<SimEvent, { kind: 'fox' }>['act'], t: number, dur: number) => out.push({ kind: 'fox', act, dur, x: FOX[0], z: FOX[2], time: at(t), strength: 1 });
	fox('chirp', 22, 0.4);
	fox('sniff', 26, 2.4);
	fox('shake', 52, 1.05);
	fox('yawn', 57.6, 1.9);
	for (let t = 62; t < 72; t += 1 / 0.28) fox('breath', t, 1 / 0.28);
	for (const b of THORN_TOLD) out.push({ kind: 'scene', scene: 'thorn', beat: b.beat, who: b.who, dur: b.dur, x: b.p[0], z: b.p[2], time: at(b.t), strength: b.strength });
	for (const q of SQUIRREL_TOLD) out.push({ kind: 'squirrel', what: q.what, dur: q.dur, x: q.p[0], y: q.p[1], z: q.p[2], time: at(q.t), strength: 1 });
	return out.sort((a, b) => a.time - b.time);
})();

export type SimOut = { L: string; R: string; cues: Record<string, number> };

/**
 * Renders the minute (or `seconds` of it) into an OfflineAudioContext; returns the channels as base64 float32 and the
 * cues heard. `kinds`: only these cues are played (the loops of `only`'s families still sound). `igniter`: the igniter's
 * bank, static/sound/igniter.wav as base64 (igniter-bank.ts `readBank`); a render that plays the lighting needs it.
 * `thorn`: the thorn scene's, static/sound/thorn.wav as base64 (thorn-bank.ts `readThornBank`); a render that plays
 * the fox's yelp or whimper needs it. `squirrel`: the squirrel's, static/sound/squirrel.wav as base64 (squirrel-bank.ts
 * `readSquirrelBank`); a render that plays its sounds needs it.
 */
/**
 * `early` (s): a splice fizz cue that fell that long before the first step after zero; `untrimmed`: the sound's planted
 * control (sound.ts `SoundOpts.untrimmed`). hero-sound-render.ts renders both: trimmed it must render, planted it must
 * fail by name.
 */
export async function renderHero(a: {
	only: Family[] | null;
	seed: number;
	seconds: number;
	scene?: Scene;
	kinds?: SoundKind[];
	plant?: Plant;
	igniter?: string;
	thorn?: string;
	squirrel?: string;
	early?: number;
	untrimmed?: boolean;
	/** More instants told, on the minute's clock (scripts/fox-voice-check.ts: the fox's growl and bark at a visitor). */
	more?: SimEvent[];
}): Promise<SimOut> {
	const scene = a.scene ?? 'day';
	const space = isSpace(scene) ? scene : null;
	const told = (space ? spaceTold(space) : TOLD).concat((a.more ?? []).map((e) => ({ ...e, time: e.time + DAY_FROM }))).sort((p, q) => p.time - q.time);
	const sr = 48000;
	const ctx = new OfflineAudioContext(2, Math.round(sr * a.seconds), sr);
	const igniter = a.igniter === undefined ? undefined : Promise.resolve(Uint8Array.from(atob(a.igniter), (c) => c.charCodeAt(0)).buffer);
	const thorn = a.thorn === undefined ? undefined : Promise.resolve(Uint8Array.from(atob(a.thorn), (c) => c.charCodeAt(0)).buffer);
	const squirrel = a.squirrel === undefined ? undefined : Promise.resolve(Uint8Array.from(atob(a.squirrel), (c) => c.charCodeAt(0)).buffer);
	const sound = createHeroSound({ ctx, only: a.only ?? undefined, seed: a.seed, law: a.plant ? PLANTS[a.plant] : undefined, igniter, thorn, squirrel, untrimmed: a.untrimmed });
	await sound.ready;
	await sound.start();
	// The keys as the simulation tells them (behave.ts): the posed hands' presses above, each a step ahead.
	const keys = new Map<number, SimEvent>();
	const keyAt = (k: number): SimEvent | null => {
		const u = k / FPS;
		if (!(k % 6 === 2 || k % 6 === 5) || u <= 2 || (u > 12 && u < 16) || smooth(30, 34, u) * (1 - smooth(34.5, 38.5, u)) >= 0.01) return null;
		const e = keys.get(k) ?? { kind: 'key' as const, x: SCREEN[0], z: SCREEN[2], time: u + DAY_FROM, strength: 0.8, hand: k % 6 === 2 ? (0 as const) : (1 as const) };
		keys.set(k, e);
		return e;
	};
	const ear = new Listener((from, to) => {
		// What has happened by the pose's second (the page's simulation tells nothing ahead but the keys).
		const out: SimEvent[] = told.filter((e) => e.time > from && e.time <= Math.min(to, lastT + DAY_FROM));
		for (let k = Math.ceil((from - DAY_FROM) * FPS); k <= Math.min(to - DAY_FROM, lastT + 0.1) * FPS; k++) {
			const e = keyAt(k);
			if (e && e.time > from) out.push(e);
		}
		return out;
	});
	const wide = wideView();
	let view = wide;
	// The perches (actors.ts fills them when it builds the birds; their bones move them from there).
	RIG.birds = PERCH.map((p) => ({ at: p, yaw: 0 }));
	const input: Input = { ...REST, poked: [-1e9, -1e9] };
	const count: Record<string, number> = {};
	const send = (c: Cue) => {
		if (a.kinds && !a.kinds.includes(c.kind)) return;
		count[c.kind] = (count[c.kind] ?? 0) + 1;
		sound.event(c.kind, c.at, c.strength, c.to, c.key, c.act);
	};
	const presses: [number, SoundKind, V3][] = space
		? []
		: [
				[12, 'press', SCREEN],
				[22, 'poke-fox', FOX],
			];
	let frame: Frame | null = null;
	let step = -1;
	let wet = 0;
	let lastT = 0;
	let since = 1e6;
	const tick = (t: number) => {
		const dt = t - lastT;
		lastT = t;
		since = [37, 41.5].some((f) => t >= f && t - dt < f) ? 0 : since + dt;
		const rainNow = weatherAt(t, wet, since).rain;
		wet += rainNow > 0.01 ? (clamp(rainNow * 1.3) - wet) * (1 - Math.exp(-dt / 6)) : -wet * (1 - Math.exp(-dt / 40));
		// The pointer brushes left to right through the grass in front, 44..48.
		if (t > 44 && t < 48) {
			const u = (t - 44) / 4;
			input.pointer = [DESK[0] - 2 + 5 * u, 0.3, DESK[2] + 1.2 + 0.4 * Math.sin(u * 9)];
			input.push = 0.55;
		} else {
			input.push = 0;
			input.pointer = [0, -50, 0];
		}
		for (const [when, kind, where] of presses) {
			const at = when > t - 1 / RATE && when <= t ? ear.spot(where) : null;
			if (at) send({ kind, at, strength: 1 });
		}
		const s = Math.floor(t * FPS);
		if (s !== step || !frame) {
			step = s;
			frame = pose(s / FPS, input, space);
		}
		frame.time = t;
		frame.weather = space ? spaceWeather(space, t) : scene === 'day' ? weatherAt(t, wet, since) : sceneWeather(scene, t);
		if (space === 'zoom') {
			// In on the fox's head: the view's centre slides onto it as the frame closes.
			const z = zoomOf(t);
			const head: V3 = [FOX[0] + 0.2, FLOOR + 0.32, FOX[2]];
			view = { ...wide, centre: lerp3(wide.centre, head, z), halfH: lerp(wide.halfH, ZOOM_HALF, z) };
		}
		const { frame: sf, cues } = ear.hear(frame, input, view, s / FPS + DAY_FROM);
		sound.frame(sf);
		for (const c of cues) send(c);
		// `early`: on the first step after zero, a fizz cue that fell that long ago (a render begun just after one).
		if (a.early && !planted && t > 0) {
			planted = true;
			const at = ear.spot(PLACES.splice);
			if (at) send({ kind: 'fizz', at, strength: 1, act: { delay: -a.early, dur: 0, ticks: [0, 0.26] } });
		}
	};
	let planted = false;
	// A step that throws still resumes the context (else the render waits for ever), and the render then fails with it.
	const failed: unknown[] = [];
	for (let k = 1; k / RATE < a.seconds - 0.05; k++) {
		const t = k / RATE;
		void ctx.suspend(t).then(() => {
			try {
				if (!failed.length) tick(t);
			} catch (error) {
				failed.push(error);
			}
			void ctx.resume();
		});
	}
	tick(0);
	const buf = await ctx.startRendering();
	if (failed.length) throw failed[0];
	return { L: pack(buf.getChannelData(0)), R: pack(buf.getChannelData(1)), cues: count };
}

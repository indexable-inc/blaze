/**
 * A simulated minute of "First fire" for scripts/hero-sound-render.ts, bundled into a headless page. It poses a
 * `Frame` the way the story does (the bones, the `lit` slots, the spark's card), steps it 12 times a second, and runs
 * the real ear (client/lib/hero/ear.ts `Listener`) and the real sound (client/lib/hero/sound.ts) on it in an
 * OfflineAudioContext: so a render hears what the page would, from the same numbers, without a GPU.
 *
 * The minute (72 s, one whole day of the scene, from before dawn round to night):
 *   0  night ends, dawn from 4 s;  2 the robot types (keys), all the time it is home;
 *   12 the terminal is pressed: the spark runs down the cable 12.3..14.9, the firebox catches at 15, the machine's
 *      lamps come on 15.5..18, the gauges swing, the stack puffs at 19.5;
 *   20..23 the fox hops (paws), 22 the fox is poked;  30..38 the robot walks to the gauges and back (feet);
 *   40 a bird leaves the wire, back at 52;  44..48 the pointer brushes through the grass;
 *   48 the camp stove is lit (the kettle simmers, its lid rattles);  55..62 the fire dies to embers, lamps go off;
 *   58 the fox yawns;  night from about 64 with the post lamp.
 * The weather over it (`weatherAt`; the world's own weather replaces it once it publishes one):
 *   clear and breezy to 22;  22..28 the cloud comes over and the wind rises;  28..31 the first
 *   separate drops;  31..44 a shower (lightning at 37 and 41.5, a far rumble after);  44..50 it eases, the drips go on
 *   and slow;  48..56 it clears;  62.. a little fog.
 */
// The engine first, as the page loads it: world.ts and shaders.wgsl.ts import each other through it.
import { type Frame, cameraAxes } from '../client/lib/hero/engine';
import { RIG } from '../client/lib/hero/actors';
import type { SimEvent } from '../client/lib/hero/behave';
import { type Cue, Listener, type ViewNow } from '../client/lib/hero/ear';
import { type M4, type V3, add, chain, clamp, ident, lerp3, mulS, rotZ, smooth, translate } from '../client/lib/hero/math';
import { ABONE, RB } from '../client/lib/hero/rig';
import { type Family, type SoundKind, createHeroSound } from '../client/lib/hero/sound';
import { CLEAR, type Strike, type Weather, pourOf } from '../client/lib/hero/sky';
import { REST, type Input } from '../client/lib/hero/story';
import { BONE, DESK, FLOOR, FOX, PLACES, ROBOT, SCREEN, TREE } from '../client/lib/hero/world';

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
export type Scene = 'day' | 'storm' | 'storm-still' | 'rain';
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
function sceneWeather(scene: Exclude<Scene, 'day'>, t: number): Weather {
	const storm = scene !== 'rain';
	const last = scene === 'storm' ? CELL.filter(([at]) => at <= t).pop() : undefined;
	const since = last ? t - last[0] : 1e6;
	const w: Weather = { ...CLEAR, kind: 'rain', cloud: 1, rain: storm ? 1 : 0.75, wet: 1, pool: 1, wind: storm ? 1.7 : 1.3, gloom: storm ? 1 : 0.3, flash: since < 0.15 ? 1 : 0, sinceFlash: since };
	if (!last) return w;
	const strike: Strike = { at: last[0], bearing: last[2], distance: last[1], strength: 0.9, strokes: [{ at: 0, k: 1, hold: 0.04 }] };
	// (After a near one the sky opens, as sky.ts says.)
	return Object.assign(w, { strike, pour: pourOf(strike, since) });
}

const at3 = (p: V3) => translate(p[0], p[1], p[2]);
const bump = (t: number, a: number, b: number) => smooth(a, a + 0.3, t) * (1 - smooth(b - 0.3, b, t));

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
function pose(t: number, input: Input): Frame {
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

	// The fox: hops 20..23 (all four paws up and down; their landings and its moments are told as instants, FOX_TOLD).
	const hop = t > 20 && t < 23 ? Math.max(0, Math.sin((t - 20) * Math.PI * 2)) * 0.1 : 0;
	const fox: V3 = [FOX[0] + (t > 20 && t < 23 ? 0.3 * Math.sin((t - 20) * 1.2) : 0), FLOOR + 0.12 + hop, FOX[2]];
	bones[BONE.foxBody] = at3(fox);
	bones[BONE.foxHead] = at3([fox[0] + 0.2, fox[1] + 0.2, fox[2]]);
	bones[BONE.foxTailTip] = at3([fox[0] - 0.4, fox[1] + 0.2, fox[2]]);
	for (const [k, bone] of [ABONE.foxLFl, ABONE.foxRFl, ABONE.foxLHl, ABONE.foxRHl].entries()) {
		bones[bone] = at3([fox[0] + (k < 2 ? 0.2 : -0.2), fox[1] + 0.05, fox[2] + (k % 2 ? 0.07 : -0.07)]);
	}

	// The fire story: pressed at 12, the spark 12.3..14.9, the catch at 15, the lamps, the puff; dying 55..62.
	const fire = t < 15 ? 0 : t < 55 ? clamp((t - 15) / 1.2) * (1 + 0.3 * bump(t, 15, 17.5)) : 1 - smooth(55, 62, t);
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
 * The fox's instants as behave.ts tells them: its paws down as each hop lands (20.5, 21.5, 22.5), the chirp at the
 * press (22), a sniff about the ground at 26, a shake as the rain ends (52), a yawn at 57.6, and asleep in the dark a breath every 3.6 s from 62.
 */
const FOX_TOLD: SimEvent[] = (() => {
	const at = (t: number) => t + DAY_FROM;
	const out: SimEvent[] = [];
	for (const land of [20.5, 21.5, 22.5])
		for (let k = 0; k < 4; k++) out.push({ kind: 'paw', x: FOX[0] + 0.3 * Math.sin((land - 20) * 1.2), z: FOX[2], time: at(land + 0.03 * k), strength: 0.8 });
	const fox = (act: Extract<SimEvent, { kind: 'fox' }>['act'], t: number, dur: number) => out.push({ kind: 'fox', act, dur, x: FOX[0], z: FOX[2], time: at(t), strength: 1 });
	fox('chirp', 22, 0.4);
	fox('sniff', 26, 2.4);
	fox('shake', 52, 1.05);
	fox('yawn', 57.6, 1.9);
	for (let t = 62; t < 72; t += 1 / 0.28) fox('breath', t, 1 / 0.28);
	return out.sort((a, b) => a.time - b.time);
})();

export type SimOut = { L: string; R: string; cues: Record<string, number> };

/** Renders the minute (or `seconds` of it) into an OfflineAudioContext; returns the channels as base64 float32 and the cues heard. */
export async function renderHero(a: { only: Family[] | null; seed: number; seconds: number; scene?: Scene }): Promise<SimOut> {
	const scene = a.scene ?? 'day';
	const sr = 48000;
	const ctx = new OfflineAudioContext(2, Math.round(sr * a.seconds), sr);
	const sound = createHeroSound({ ctx, only: a.only ?? undefined, seed: a.seed });
	await sound.ready;
	await sound.start();
	// The keys as the simulation tells them (behave.ts): the posed hands' presses above, each a step ahead.
	const told = new Map<number, SimEvent>();
	const keyAt = (k: number): SimEvent | null => {
		const u = k / FPS;
		if (!(k % 6 === 2 || k % 6 === 5) || u <= 2 || (u > 12 && u < 16) || smooth(30, 34, u) * (1 - smooth(34.5, 38.5, u)) >= 0.01) return null;
		const e = told.get(k) ?? { kind: 'key' as const, x: SCREEN[0], z: SCREEN[2], time: u + DAY_FROM, strength: 0.8, hand: k % 6 === 2 ? (0 as const) : (1 as const) };
		told.set(k, e);
		return e;
	};
	const ear = new Listener((from, to) => {
		const out: SimEvent[] = FOX_TOLD.filter((e) => e.time > from && e.time <= to);
		for (let k = Math.ceil((from - DAY_FROM) * FPS); k <= Math.min(to - DAY_FROM, lastT + 0.1) * FPS; k++) {
			const e = keyAt(k);
			if (e && e.time > from) out.push(e);
		}
		return out;
	});
	const view = wideView();
	// The perches (actors.ts fills them when it builds the birds; their bones move them from there).
	RIG.birds = PERCH.map((p) => ({ at: p, yaw: 0 }));
	const input: Input = { ...REST, poked: [-1e9, -1e9] };
	const count: Record<string, number> = {};
	const send = (c: Cue) => {
		count[c.kind] = (count[c.kind] ?? 0) + 1;
		sound.event(c.kind, c.x, c.depth, c.strength, c.to, c.key, c.act);
	};
	const presses: [number, SoundKind, V3][] = [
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
			if (when > t - 1 / RATE && when <= t) {
				const { right } = cameraAxes(view.yaw, view.pitch);
				const halfW = (view.halfH * view.internal[0]) / view.internal[1];
				const x = (right[0] * (where[0] - view.centre[0]) + right[1] * (where[1] - view.centre[1]) + right[2] * (where[2] - view.centre[2])) / halfW;
				send({ kind, x, depth: 0, strength: 1 });
			}
		}
		const s = Math.floor(t * FPS);
		if (s !== step || !frame) {
			step = s;
			frame = pose(s / FPS, input);
		}
		frame.time = t;
		frame.weather = scene === 'day' ? weatherAt(t, wet, since) : sceneWeather(scene, t);
		const { frame: sf, cues } = ear.hear(frame, input, view, s / FPS + DAY_FROM);
		sound.frame(sf);
		for (const c of cues) send(c);
	};
	for (let k = 1; k / RATE < a.seconds - 0.05; k++) {
		const t = k / RATE;
		void ctx.suspend(t).then(() => {
			tick(t);
			void ctx.resume();
		});
	}
	tick(0);
	const buf = await ctx.startRendering();
	const pack = (x: Float32Array) => {
		const b = new Uint8Array(x.buffer, x.byteOffset, x.byteLength);
		let s = '';
		for (let i = 0; i < b.length; i += 0x8000) s += String.fromCharCode(...b.subarray(i, i + 0x8000));
		return btoa(s);
	};
	return { L: pack(buf.getChannelData(0)), R: pack(buf.getChannelData(1)), cues: count };
}

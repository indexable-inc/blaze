/**
 * The fox's sounds for scripts/hero-fox-sound-render.ts, bundled into a headless page (as scripts/hero-sound-sim.ts
 * is): each sound alone, and a scene of the real simulation (behave.ts `Sim`, story.ts `frameOf`) heard through the
 * real ear and sound in an OfflineAudioContext. `foxScene` also runs in bun, without audio, to list the fox's moments.
 *
 * The scene: the page's simulation from the second the page starts its clock (story.ts `STILL_TIME`), the visit's
 * weather from a seed, and a few presses as a visitor would make them, plus two directions no visitor can give: the
 * fox told to nap (behave.ts `Fox.nap`; on the page it sleeps only at night, and then for about a second, as it
 * reaches its bed when the night is nearly over), and the fire story held off (`Sim.rehearsing`) so the gathering
 * for it does not call the fox away from its nap.
 */
// The engine first, as the page loads it: world.ts and shaders.wgsl.ts import each other through it.
import '../client/lib/hero/engine';
import type { Frame } from '../client/lib/hero/engine';
import { DT, type FoxAct, SPOTS, Sim, type SimEvent } from '../client/lib/hero/behave';
import { type Cue, Listener } from '../client/lib/hero/ear';
import { layWorld } from '../client/lib/hero/scene';
import { type Family, type SoundKind, createHeroSound } from '../client/lib/hero/sound';
import { CLEAR, type Spell, ambient, weatherAt } from '../client/lib/hero/sky';
import { type Input, REST, STILL_TIME, frameOf } from '../client/lib/hero/story';
import { wideView } from './hero-sound-sim';

const FPS = 12;
const RATE = 60;
const SR = 48000;

/** What the visitor (or the script) does, at a second of the page's clock. */
export type Direction = { at: number; nap: number } | { at: number; poke: true } | { at: number; sent: [number, number] } | { at: number; hold: boolean };
export type FoxScene = { seed: number; from: number; seconds: number; spell: Spell; plan: Direction[] };
export type FoxMoment = { time: number; act: FoxAct; dur: number; wet: number; asleep: boolean };

/**
 * The scene the render hears: two minutes from the page's start (the end of a night); a press on the grass at 14 s
 * (the fox goes to look: ears up, a sniff); at dawn (21 s) told to nap on the warm slab (it walks there, lies down,
 * yawns, sleeps 20 s, wakes with a stretch, maybe a yawn, and a shake); a shower from about 70 s; pressed at 104 s.
 * The weather is seed 11's, begun 22 s after the visit.
 */
export const SCENE: FoxScene = {
	seed: 1,
	from: STILL_TIME,
	seconds: 120,
	spell: { seed: 11, origin: STILL_TIME + 22 },
	plan: [
		{ at: STILL_TIME, hold: true },
		{ at: STILL_TIME + 14, sent: [1.2, 2.2] },
		{ at: STILL_TIME + 21, nap: 20 },
		{ at: STILL_TIME + 104, poke: true },
	],
};

const FOX_SOUNDS: ReadonlySet<string> = new Set<SoundKind>(['paw-stone', 'paw-grass', 'paw-splash', 'yawn', 'shake', 'shiver', 'sniff', 'alert', 'happy', 'sleepyLook', 'chirp', 'flinch', 'breath']);

let laid = false;
/** The page's simulation at `s.from`, with what it needs to step the scene on frame by frame. */
function begin(s: FoxScene) {
	if (!laid) layWorld();
	laid = true;
	const sim = new Sim(s.seed);
	const input: Input = { ...REST, poked: [-1e9, -1e9] };
	let done = 0;
	/** Steps the simulation to frame `k` (second k / FPS), as the page does: the weather of the frame, then its steps. */
	const stepTo = (k: number) => {
		const t = k / FPS;
		input.weather = weatherAt(t, s.spell);
		for (; done < s.plan.length && s.plan[done].at <= t; done++) {
			const d = s.plan[done];
			if ('nap' in d) sim.fox.interrupt(sim.fox.nap(d.nap, SPOTS.warm));
			else if ('hold' in d) sim.rehearsing = d.hold;
			else if ('poke' in d) input.poked = [t, -1e9];
			else input.sent = [d.sent[0], d.sent[1], t];
		}
		while (sim.tick < Math.round(t / DT)) sim.step(input);
	};
	stepTo(Math.round(s.from * FPS));
	return { sim, input, stepTo };
}

/** The fox's moments in the scene (no audio: for bun). */
export function foxScene(s: FoxScene = SCENE): FoxMoment[] {
	const { sim, input, stepTo } = begin(s);
	const out: FoxMoment[] = [];
	const seen = new Set<SimEvent>();
	for (let k = Math.round(s.from * FPS) + 1; k / FPS < s.from + s.seconds; k++) {
		stepTo(k);
		for (const e of sim.events) {
			if (seen.has(e)) continue;
			seen.add(e);
			if (e.kind === 'fox') out.push({ time: e.time - s.from, act: e.act, dur: e.dur, wet: input.weather?.wet ?? 0, asleep: sim.fox.asleep });
		}
	}
	return out;
}

const pack = (x: Float32Array) => {
	const b = new Uint8Array(x.buffer, x.byteOffset, x.byteLength);
	let s = '';
	for (let i = 0; i < b.length; i += 0x8000) s += String.fromCharCode(...b.subarray(i, i + 0x8000));
	return btoa(s);
};
export type Rendered = { L: string; R: string; cues: Record<string, number> };

/** The scene heard: everything (`fox: false`), or the fox alone (the life family, and of its cues only the fox's). */
export async function renderScene(a: { seed: number; fox: boolean; scene?: FoxScene }): Promise<Rendered> {
	const s = a.scene ?? SCENE;
	const ctx = new OfflineAudioContext(2, Math.round(SR * s.seconds), SR);
	const only: Family[] | undefined = a.fox ? ['life'] : undefined;
	const sound = createHeroSound({ ctx, only, seed: a.seed });
	await sound.ready;
	await sound.start();
	const { sim, input, stepTo } = begin(s);
	const ear = new Listener((from, to) => sim.events.filter((e) => e.time > from && e.time <= to));
	const view = wideView();
	const count: Record<string, number> = {};
	const send = (c: Cue) => {
		if (a.fox && !FOX_SOUNDS.has(c.kind)) return;
		count[c.kind] = (count[c.kind] ?? 0) + 1;
		sound.event(c.kind, c.x, c.depth, c.strength, c.to, c.key, c.act);
	};
	let frame: Frame | null = null;
	let step = -1;
	const tick = (u: number) => {
		const t = s.from + u;
		const k = Math.floor(t * FPS);
		if (k !== step || !frame) {
			step = k;
			stepTo(k);
			frame = frameOf(sim, k / FPS, input);
		}
		frame.time = t;
		const weather = weatherAt(t, s.spell);
		ambient(frame, t, weather);
		frame.weather = weather;
		const { frame: sf, cues } = ear.hear(frame, input, view, k / FPS);
		sound.frame(sf);
		for (const c of cues) send(c);
	};
	for (let i = 1; i / RATE < s.seconds - 0.05; i++) {
		const u = i / RATE;
		void ctx.suspend(u).then(() => {
			tick(u);
			void ctx.resume();
		});
	}
	tick(0);
	const buf = await ctx.startRendering();
	return { L: pack(buf.getChannelData(0)), R: pack(buf.getChannelData(1)), cues: count };
}

/** A sound alone: [second, kind, strength, act seconds] each, the fox standing where the page starts it, the ground `wet` from `wetFrom`. */
export type Solo = { name: string; seconds: number; events: [number, SoundKind, number, number][]; wetFrom?: number };

/** Each solo heard through the scene's master, the fox family alone, the fox where the page's clock starts it. */
export async function renderSolo(a: { seed: number; solo: Solo }): Promise<Rendered> {
	const { solo } = a;
	const ctx = new OfflineAudioContext(2, Math.round(SR * solo.seconds), SR);
	const sound = createHeroSound({ ctx, only: ['life'], seed: a.seed });
	await sound.ready;
	await sound.start();
	const { sim, input } = begin(SCENE);
	const frame = frameOf(sim, SCENE.from, input);
	const ear = new Listener(() => []);
	const view = wideView();
	const count: Record<string, number> = {};
	let next = 0;
	const tick = (u: number) => {
		frame.time = SCENE.from + u;
		frame.weather = { ...CLEAR, wet: solo.wetFrom !== undefined && u >= solo.wetFrom ? 1 : 0 };
		const { frame: sf } = ear.hear(frame, input, view, SCENE.from);
		sound.frame(sf);
		for (; next < solo.events.length && solo.events[next][0] <= u + 1e-9; next++) {
			const [, kind, strength, dur] = solo.events[next];
			count[kind] = (count[kind] ?? 0) + 1;
			sound.event(kind, sf.fox.x, sf.fox.depth, strength, undefined, undefined, { delay: 0, dur });
		}
	};
	for (let i = 1; i / RATE < solo.seconds - 0.05; i++) {
		const u = i / RATE;
		void ctx.suspend(u).then(() => {
			tick(u);
			void ctx.resume();
		});
	}
	tick(0);
	const buf = await ctx.startRendering();
	return { L: pack(buf.getChannelData(0)), R: pack(buf.getChannelData(1)), cues: count };
}

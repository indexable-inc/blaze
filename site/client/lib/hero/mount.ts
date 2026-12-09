/**
 * "First fire" on the page: `mount(figure)` finds `canvas.print-live` in the home page's `<figure class="print">`,
 * builds the model, and draws it over the still for as long as the figure is on screen and the tab is showing.
 *
 * The picture is pixel art: the scene is drawn small (one art pixel is `artPx` device pixels a side) and enlarged
 * without filtering. The camera sits on the art-pixel grid and moves in whole pixels (a slow drift, and a slide after
 * the pointer), so what stands still stays still; the robot, the fox and the machine's parts move at `FPS` steps a
 * second, like a game's sprites, while the wind, the fire and the air run smoothly, every frame.
 *
 * The live picture shows the same view as the still: the still is one of two fixed frames (`FRAMES`: the wide one and
 * the phone one, whichever the `<picture>` chose), and the camera here is worked out from where the browser put that
 * frame in the figure (its box, `object-fit`, `object-position`).
 *
 * `still` and `bench` are for scripts/hero-shot.ts: one frame at a given time and size, and the frame time.
 */
import { type Frame, type Hdr, type Peak, type View, Engine } from './engine';
import { FRAMES, type FrameName, PITCH, YAW, cameraAxes } from './frames';
import { type V3, add, clamp, mulS } from './math';
import { heroEar } from './ear';
import { BIRD_NAMES, type BirdName, birdEye } from './birds';
import { squirrelEye } from './squirrel';
import { WHO, type Who } from './mesh';
import type { ModelOff } from './modelstart';
import { buildModel, layWorld, withPage } from './scene';
import { type Env, type Spell, CLOUD_PACE, FLASH_CAP, ambient, envAt, weatherAt } from './sky';
import { type Input, CLICKS, FPS, OPENING, REST, STILL_TIME, at, canStart, holdFire, restore, walk } from './story';
import { inWater, leafDump } from './water';
import { WIND_TURN } from './wind';
import { BONE, DAY_DIAL, DESK, FLOOR, FOX, PLACES, ROBOT, WORLD_BONE } from './world';

/** Where a frame sits in the canvas, in CSS pixels of the canvas's own box. */
type Rect = { left: number; top: number; width: number; height: number };
type Shot = View & { upp: number; internal: [number, number] };

/** Cached camera basis for the fixed hero isometric angle (avoiding per-frame trig & allocations). */
const HERO_AXES = cameraAxes(YAW, PITCH);

/**
 * The camera for a canvas of `cw` x `ch` CSS pixels in which the frame `name` occupies `rect`. `px` is the side of an
 * art pixel in CSS pixels, `artPx` in device pixels. `pan` moves the view, in art pixels and parts of one: the whole
 * art pixels move the camera (so the scene is always drawn on the world's art-pixel grid and nothing shimmers), and
 * the rest slides the finished picture by whole device pixels when it is enlarged (`present`). The scene is drawn an
 * art pixel wider and taller than the canvas needs, so the slide never shows an edge.
 */
function viewFor(name: FrameName, cw: number, ch: number, rect: Rect, px: number, artPx: number, pan: [number, number]): Shot {
	const f = FRAMES[name];
	const upp = (2 * f.halfH) / rect.height;
	const iw = Math.max(2, Math.ceil(cw / px - 1e-6)) + 1;
	const ih = Math.max(2, Math.ceil(ch / px - 1e-6)) + 1;
	// The art image starts at the canvas's top left corner and may run a part of a pixel past its right and bottom.
	const dx = (iw * px) / 2 - (rect.left + rect.width / 2);
	const dy = (ih * px) / 2 - (rect.top + rect.height / 2);
	const u = upp * px;
	// Rightwards the camera stands at the art pixel at or left of where it is asked to be, upwards at or above: what
	// is left over slides the picture left and up, never the other way, so the spare column and row are enough.
	const ia = Math.round((f.look[0] + dx * upp) / u) + Math.floor(pan[0]);
	const ib = Math.round((f.look[1] - dy * upp) / u) + Math.ceil(pan[1]);
	const slide0 = Math.round((pan[0] - Math.floor(pan[0])) * artPx);
	const slide1 = Math.round((Math.ceil(pan[1]) - pan[1]) * artPx);
	const { right, up } = HERO_AXES;
	const ax = ia * u;
	const by = ib * u;
	return {
		centre: [right[0] * ax + up[0] * by, right[1] * ax + up[1] * by, right[2] * ax + up[2] * by],
		halfH: (u * ih) / 2,
		yaw: YAW,
		pitch: PITCH,
		shadow: [artPx, slide0, slide1, 0],
		grid: [((ia % 4) + 4) % 4, ((-ib % 4) + 4) % 4],
		upp,
		internal: [iw, ih],
		quiet: rect.width > cw * 1.2 ? undefined : f.quiet,
	};
}

/** The view's slow drift and its lean after the pointer, in art pixels (and parts of one: viewFor makes it a glide). */
const driftAt = (since: number, px: number, py: number): [number, number] => [px * 5 + 3 * Math.sin(since * 0.11), -py * 3 + 2 * Math.sin(since * 0.07)];

const fullRect = (w: number, h: number): Rect => ({ left: 0, top: 0, width: w, height: h });
/** The camera of a still of the whole frame `name` at `w` x `h` pixels, at the frame's own art pixel: the checks' probes look through it (probe.ts). */
export function frameView(name: FrameName, w: number, h: number): Shot {
	const art = Math.max(1, Math.round((FRAMES[name].art * w) / FRAMES[name].w));
	return viewFor(name, w, h, fullRect(w, h), art, art, [0, 0]);
}

/** Where the browser drew the still inside the figure, relative to the canvas: from the image's box and object-fit. */
function stillRect(img: HTMLImageElement, canvas: HTMLCanvasElement, name: FrameName): Rect {
	const f = FRAMES[name];
	const ib = img.getBoundingClientRect();
	const cb = canvas.getBoundingClientRect();
	const cs = getComputedStyle(img);
	const fit = cs.objectFit;
	let h = ib.height;
	let w = ib.width;
	if (fit === 'cover') h = Math.max(ib.height, ib.width / f.aspect);
	else if (fit !== 'fill') h = Math.min(ib.height, ib.width / f.aspect);
	if (fit !== 'fill') w = h * f.aspect;
	const pos = cs.objectPosition.split(' ');
	const frac = (s: string | undefined) => (s && s.endsWith('%') ? parseFloat(s) / 100 : 0.5);
	const left = ib.left - cb.left + (ib.width - w) * frac(pos[0]);
	const top = ib.top - cb.top + (ib.height - h) * frac(pos[1]);
	return { left, top, width: w, height: h };
}

/** The side of an art pixel in device pixels: about a pixel and a half of the page on a desk, one on a phone. */
const artPxFor = (dpr: number, phone: boolean) => Math.max(2, Math.round(dpr * (phone ? 1 : 1.5)));

export type Handle = { stop(): void };

/** How long the story walks at a time before the scene's first frame (`mount`): between slices the page and the GPU's set-up go on. */
const SLICE_MS = 25;
/** The next task, without setTimeout's clamp: what is queued behind the slice (a GPU promise, the page's own work) runs first. */
const nextTask = () =>
	new Promise<void>((r) => {
		const c = new MessageChannel();
		c.port1.onmessage = () => r();
		c.port2.postMessage(null);
	});

/**
 * What can be pointed at and pressed, and where its middle is (for the sound of a press and a still's `follow`). Which
 * one the pointer is over is read from the picture (Engine.pick: each pixel's WHO), never from these places.
 */
type Spot = { who: Who; at: V3 };
/**
 * Where those things are now: the terminal and the firebox stand still; the robot's and the fox's middles are the
 * story's to say (`CLICKS`, which it keeps at where they stand).
 */
/**
 * Rings where the robot or the fox stands or walks in standing water (the mirror breaks under them): from each a
 * ring every 0.45 s, strong when it moves and faint when it stands. `Frame.rings` holds six; these use four.
 */
const WADE = 0.45;
const waded: Record<string, { x: number; z: number; t: number; speed: number }> = {};
const wadeRingPool: [number, number, number, number][] = [
	[0, 0, 0, 0],
	[0, 0, 0, 0],
	[0, 0, 0, 0],
	[0, 0, 0, 0],
];
const wadeRings: [number, number, number, number][] = [];
const wadeWalkers: [[number, number, number, number], [number, number, number, number]] = [
	[0, 0, 0, -100],
	[0, 0, 0, -100],
];
function wade(frame: Frame, t: number, pool: number) {
	wadeRings.length = 0;
	let rAt: V3 | undefined;
	let fAt: V3 | undefined;
	for (let i = 0; i < CLICKS.length; i++) {
		const c = CLICKS[i]!;
		if (c.who === 'robot') rAt = c.at;
		else if (c.who === 'fox') fAt = c.at;
		else continue;
		const x = c.at[0];
		const z = c.at[2];
		let was = waded[c.who];
		if (!was) {
			was = { x, z, t, speed: 0 };
			waded[c.who] = was;
		} else {
			const dt = t - was.t;
			const speed = dt > 0.001 && dt < 0.5 ? Math.hypot(x - was.x, z - was.z) / dt : dt === 0 ? was.speed : 0;
			was.x = x;
			was.z = z;
			was.t = t;
			was.speed = speed;
		}
		if (!inWater(x, z, pool)) continue;
		const k = Math.floor(t / WADE);
		const strength = Math.min(1, 0.12 + was.speed * 1.6);
		for (let j = 0; j < 2 && wadeRings.length < wadeRingPool.length; j++) {
			const slot = wadeRingPool[wadeRings.length]!;
			slot[0] = x;
			slot[1] = z;
			slot[2] = (k - j) * WADE;
			slot[3] = strength;
			wadeRings.push(slot);
		}
	}
	frame.rings = wadeRings;
	// (And where the two stand, for the shadows they throw in the firebox's light.)
	const rw = wadeWalkers[0];
	if (rAt) {
		rw[0] = rAt[0];
		rw[1] = rAt[2];
		rw[2] = 0.3;
		rw[3] = FLOOR + 1.15;
	} else {
		rw[0] = 0;
		rw[1] = 0;
		rw[2] = 0;
		rw[3] = -100;
	}
	const fw = wadeWalkers[1];
	if (fAt) {
		fw[0] = fAt[0];
		fw[1] = fAt[2];
		fw[2] = 0.2;
		fw[3] = FLOOR + 0.5;
	} else {
		fw[0] = 0;
		fw[1] = 0;
		fw[2] = 0;
		fw[3] = -100;
	}
	frame.walkers = wadeWalkers;
}
function spots(): Spot[] {
	const of = (who: 'robot' | 'fox', rest: V3): V3 => CLICKS.find((c) => c.who === who)?.at ?? rest;
	return [
		{ who: 'robot', at: of('robot', [ROBOT[0], FLOOR + 0.7, ROBOT[2]]) },
		{ who: 'fox', at: of('fox', [FOX[0], FLOOR + 0.4, FOX[2]]) },
		{ who: 'terminal', at: [DESK[0], FLOOR + 0.83, DESK[2] - 0.14] },
		{ who: 'firebox', at: [PLACES.door[0], PLACES.door[1] + 0.12, PLACES.door[2] - 0.075] },
		// The day dial: one of the firebox's gauges, whose needle tells the hour. To look at, not to press.
		{ who: 'dial', at: PLACES.needles[DAY_DIAL] },
	];
}
/**
 * The lamps' and fires' light, eased on the smooth clock toward what the story's last step asked for: a jump in a
 * light's strength flips the dither over everything it reaches, twelve times a second if it follows the steps.
 * `aim` after each new step, `ease` before each frame drawn.
 */
function calmer() {
	const held = new Float32Array(36);
	const want = new Float32Array(36);
	let primed = false;
	return {
		aim(f: Frame) {
			for (let i = 0; i < 12; i++) {
				const col = f.lights[i]?.col;
				const j = i * 3;
				want[j] = col ? col[0] : 0;
				want[j + 1] = col ? col[1] : 0;
				want[j + 2] = col ? col[2] : 0;
			}
		},
		ease(f: Frame, dt: number) {
			if (!primed) {
				held.set(want);
				primed = true;
			} else {
				const k = 1 - Math.exp(-dt * 7);
				for (let j = 0; j < 36; j++) held[j] = held[j]! + (want[j]! - held[j]!) * k;
			}
			for (let i = 0; i < 12; i++) {
				const L = f.lights[i];
				if (!L) continue;
				const j = i * 3;
				L.col[0] = held[j]!;
				L.col[1] = held[j + 1]!;
				L.col[2] = held[j + 2]!;
			}
		},
	};
}

const lumOf = (c: V3) => 0.25 * c[0] + 0.6 * c[1] + 0.15 * c[2];

/** The opening's record (`data-hero-state`: static/brand/first-fire.sim, gzipped), or why there is none. */
async function openingRecord(url: string | undefined): Promise<Uint8Array | string> {
	if (!url) return 'the figure names none (data-hero-state)';
	try {
		const res = await fetch(url);
		if (!res.ok || !res.body) return `${url}: ${res.status}`;
		return new Uint8Array(await new Response(res.body.pipeThrough(new DecompressionStream('gzip'))).arrayBuffer());
	} catch (e) {
		return `${url}: ${String(e)}`;
	}
}

/** `off` is the model's worker, started by the page's script for the frame of the still it shows (modelstart.ts). */
export function mount(figure: HTMLElement, off: ModelOff, onFallback?: () => void): Handle {
	const canvas = figure.querySelector<HTMLCanvasElement>('canvas.print-live');
	const img = figure.querySelector<HTMLImageElement>('.print-still img, img');
	let stopped = false;
	let cleanup = () => {};
	if (!canvas) return (off.stop(), onFallback?.(), { stop() {} });
	const phone = off.phone;
	const name: FrameName = phone ? 'phone' : 'wide';

	void (async () => {
		performance.mark('hero:mount');
		const src = figure.dataset.hero;
		if (!src) {
			console.warn('hero: the figure names no script (data-hero) to make the model with');
			if (!stopped) onFallback?.();
			return;
		}
		// Above white, on a screen that has the range (engine.ts `Engine.hdr`): the fire's core, sparks, a lamp's glass,
		// the screen's letters, the brightest of a flash. `?hero-hdr=0` never, `?hero-hdr=1` whatever the screen says of
		// itself, `?hero-hdr=map` shows in magenta where the lift is and `?hero-hdr=sim` the look with everything else
		// dimmed (both for a screen without the range).
		const wants = new URLSearchParams(location.search).get('hero-hdr');
		const range = matchMedia('(dynamic-range: high)');
		const hdr: Hdr = wants === 'map' || wants === 'sim' ? wants : wants === '0' ? 'off' : wants === '1' || range.matches ? 'on' : 'off';
		// The scene's start is three things at once, none waiting on another (README "Opening scene", start-up): the
		// model, a few hundred thousand vertices made in script, in a worker (modelwork.ts); the GPU's adapter, device
		// and pipelines, which wait for the model only at the end (Engine.create); and here the story walked to the
		// still's second, in slices, so the other two and the page go on between them. The first frame then only draws.
		cleanup = off.stop;
		let failed = false;
		const model = off.model.then((m) => (performance.mark('hero:model'), { ...withPage(m.data), air: m.air }));
		const made = Engine.create(canvas, model, false, hdr).then((e) => ((failed = typeof e === 'string'), e));
		// (The world laid here too: the story's shelter from rain reads its crowns, water.ts `setCanopy`.)
		layWorld();
		// The live picture starts at the moment the still shows, so nothing changes when it takes over.
		let clock = STILL_TIME;
		// For looking at another hour (scripts, by hand): `?hero-t=29` starts the clock there.
		const asked = new URLSearchParams(location.search);
		const from = Number(asked.get('hero-t'));
		if (Number.isFinite(from) && from > 0) clock = from;
		// This visit's weather: fair at the start (as the still is), then whatever its seed brings.
		// `?hero-weather=rain|drizzle|storm|clearing|fog|clear` holds one weather; `?hero-seed=7` picks the seed.
		// `?hero-fire=1` keeps the firebox lit at any hour (`?hero-weather=rain&hero-t=44&hero-fire=1`: the fire in the water).
		// `?hero-age=30` says the visit is already that many seconds old (a seed's first shower starts at 36).
		// Under prefers-reduced-motion (or `?hero-calm=1`) lightning never flashes: the scene only darkens a little, and
		// the thunder is still heard (sky.ts `Spell.calm`). It is read once: a storm does not change its look mid-visit.
		const held = asked.get('hero-weather');
		const seed = Number(asked.get('hero-seed')) || Math.floor(Math.random() * 1e6);
		const spell: Spell = {
			seed,
			origin: clock - (Number(asked.get('hero-age')) || 0),
			// The wind's slow swing starts from the still's way now (sky.ts `Spell.turn`), one way or the other by the seed.
			turn: (seed % 2) * Math.PI - clock * WIND_TURN.rate,
			...(held === 'rain' || held === 'drizzle' || held === 'storm' || held === 'clearing' || held === 'fog' || held === 'clear' ? { force: held } : {}),
			calm: asked.get('hero-calm') === '1' || matchMedia('(prefers-reduced-motion: reduce)').matches,
		};
		holdFire(asked.get('hero-fire') === '1');
		const input: Input = { ...REST, poked: [-1e9, -1e9] };
		// (The first frame's step and weather, as `tick` will ask for them.)
		const first = Math.round(clock * FPS) / FPS;
		Object.assign(input, { weather: weatherAt(first, spell) });
		// At the opening (not at another `?hero-t`, nor in a held weather) the story is not walked from the start: the
		// page restores its simulation from the record made with the still (story.ts `opening`, `data-hero-state`,
		// preloaded with the still) and walks only the rest, on the still's input, so the first frame is the still's.
		const opening = clock === STILL_TIME && !held;
		const record = opening ? openingRecord(figure.dataset.heroState) : null;
		// (Not before the worker runs: its start needs this thread now and then, modelwork.ts.)
		await off.started;
		performance.mark('hero:worker');
		let lost = '';
		if (record) {
			const rec = await record;
			if (typeof rec === 'string') lost = rec;
			else
				try {
					restore(rec, first);
				} catch (e) {
					lost = String(e);
				}
			performance.mark('hero:restored');
		}
		while (!stopped && !failed && !lost && !walk(first, opening ? OPENING : input, performance.now() + SLICE_MS)) await nextTask();
		performance.mark('hero:story');
		const engine = await made;
		performance.mark('hero:engine');
		if (lost) {
			console.warn("hero: the opening picture stays a still: its simulation's record:", lost);
			if (typeof engine !== 'string') engine.destroy();
			if (!stopped) onFallback?.();
			return;
		}
		if (typeof engine === 'string') console.warn('hero: the opening picture stays a still:', engine);
		const onRange = () => {
			if (typeof engine !== 'string') engine.hdr = range.matches ? 'on' : 'off';
		};
		const watchRange = typeof engine !== 'string' && engine.hdr === 'on' && wants !== '1';
		if (watchRange) {
			// (The window moved to a screen without the range, or back: there the lift would only clip the fire's colour.)
			range.addEventListener('change', onRange);
		}
		if (typeof engine !== 'string') figure.setAttribute('data-hdr', engine.hdr);
		if (typeof engine === 'string' || stopped) {
			if (watchRange) range.removeEventListener('change', onRange);
			if (typeof engine !== 'string') engine.destroy();
			if (typeof engine === 'string' && !stopped) onFallback?.();
			return;
		}
		// The scene's sound (ear.ts): off until a click or the speaker button; it hears each drawn frame.
		const ear = heroEar(figure);
		let frame: Frame | null = null;
		let cw = 1;
		let ch = 1;
		let px = 1;
		let artPx = 2;
		let rect: Rect = fullRect(1, 1);
		let dirty = true;
		const size = () => {
			const cb = canvas.getBoundingClientRect();
			cw = Math.max(1, cb.width);
			ch = Math.max(1, cb.height);
			const dpr = Math.min(window.devicePixelRatio || 1, 3);
			const w = Math.max(1, Math.round(cw * dpr));
			const h = Math.max(1, Math.round(ch * dpr));
			if (canvas.width !== w) canvas.width = w;
			if (canvas.height !== h) canvas.height = h;
			artPx = artPxFor(dpr, phone);
			px = (artPx * cw) / w;
			rect = img && img.getBoundingClientRect().width > 0 ? stillRect(img, canvas, name) : fullRect(cw, ch);
			dirty = true;
		};
		size();
		const ro = new ResizeObserver(size);
		ro.observe(figure);

		// The pointer: where it is over the picture (-1..1), eased, and where it touches the ground.
		const target = { x: 0, y: 0, on: false };
		const eased = { x: 0, y: 0, push: 0 };
		let pan: [number, number] = [0, 0];
		let view = viewFor(name, cw, ch, rect, px, artPx, pan);
		const toWorld = (x: number, y: number, height: number): V3 => {
			const { right, up, fwd } = view.yaw === YAW && view.pitch === PITCH ? HERO_AXES : cameraAxes(view.yaw, view.pitch);
			const mx = (view.internal[0] * px) / 2;
			const my = (view.internal[1] * px) / 2;
			const p = add(view.centre, add(mulS(right, (x - mx) * view.upp), mulS(up, -(y - my) * view.upp)));
			return add(p, mulS(fwd, (height - p[1]) / fwd[1]));
		};
		// The thing under a point of the page (client pixels): what the next frame draws there (Engine.pick), so the
		// thing pressed is the thing outlined. `pickN` drops an answer that a newer move or a leave has overtaken.
		const WHO_OF = Object.fromEntries(Object.entries(WHO).map(([k, v]) => [v, k as Who])) as Record<number, Who>;
		let pickN = 0;
		const pressable = (clientX: number, clientY: number, cb = canvas.getBoundingClientRect()): Promise<{ who: Who | null; n: number }> => {
			const n = ++pickN;
			if (cb.width <= 0 || cb.height <= 0) return Promise.resolve({ who: null, n });
			return engine.pick(((clientX - cb.left) * canvas.width) / cb.width, ((clientY - cb.top) * canvas.height) / cb.height).then((w) => ({ who: WHO_OF[w] ?? null, n }));
		};
		let over: Who | null = null;
		const calm = calmer();
		const onMove = (e: PointerEvent) => {
			const cb = canvas.getBoundingClientRect();
			if (cb.width <= 0 || cb.height <= 0) return;
			target.x = clamp(((e.clientX - cb.left) / cb.width) * 2 - 1, -1, 1);
			target.y = clamp(((e.clientY - cb.top) / cb.height) * 2 - 1, -1, 1);
			target.on = true;
			input.pointer = toWorld(e.clientX - cb.left, e.clientY - cb.top, 0.3);
			void pressable(e.clientX, e.clientY, cb).then(({ who, n }) => {
				if (n !== pickN || !target.on) return;
				over = who;
				figure.style.cursor = over ? 'pointer' : '';
			});
		};
		const onLeave = () => {
			pickN++;
			over = null;
			figure.style.cursor = '';
			target.on = false;
			target.x = 0;
			target.y = 0;
		};
		let cloudTravel = clock * CLOUD_PACE;
		const start = clock;
		const onClick = async (e: MouseEvent) => {
			const cb = canvas.getBoundingClientRect();
			if (cb.width <= 0 || cb.height <= 0) return;
			const who = (await pressable(e.clientX, e.clientY, cb)).who;
			const hit = who && spots().find((c) => c.who === who);
			if (!hit) {
				// A press on open ground: the fox goes to see what is there (behave.ts `investigate`).
				const g = toWorld(e.clientX - cb.left, e.clientY - cb.top, FLOOR);
				input.sent = [g[0], g[2], clock];
				return;
			}
			if (hit.who === 'dial') return;
			ear.press(hit.who, hit.at);
			// The terminal, the firebox and the fox start the fire; the fox and the robot jump when poked.
			if (hit.who !== 'robot' && canStart(clock, input.pressed)) input.pressed = clock - 1.3;
			if (hit.who === 'fox') input.poked = [clock, input.poked[1]];
			if (hit.who === 'robot') input.poked = [input.poked[0], clock];
		};
		figure.addEventListener('pointermove', onMove);
		figure.addEventListener('pointerleave', onLeave);
		figure.addEventListener('click', onClick);
		// The page's Copy button (`hero-copy`, dispatched on the figure): the robot types the line and lights the fire (behave.ts `copied`).
		const onCopy = () => {
			input.copied = clock;
		};
		figure.addEventListener('hero-copy', onCopy);

		let seen = true;
		const io = new IntersectionObserver((es) => {
			for (const e of es) seen = e.isIntersecting;
			kick();
		});
		io.observe(figure);
		const onVis = () => kick();
		document.addEventListener('visibilitychange', onVis);

		let raf = 0;
		let last = 0;
		let live = false;
		let step = -1;
		// First-storm ambient piano cue: fires once after 10 continuous seconds of active rainfall (`rain >= 0.15`)
		// during the visit's first rain/storm only (home.ts listens for `hero-first-storm`).
		let firstStormDone = false;
		let firstRainStarted = false;
		let firstRainSecs = 0;
		// The scene's light, told to the page: `--scene-light` (0..1: how bright the sky's and sun's light is; low at
		// night and in a storm, up for a moment in a flash) and `--scene-warm` (0..1: how much firelight there is), on
		// the nearest `.hero` (or the figure). Written a few times a second and only on a step one can see; a flash
		// is written at once.
		const told = { on: (figure.closest('.hero') as HTMLElement | null) ?? figure, light: -1, warm: -1, at: -1 };
		const tell = (env: Env, f: Frame) => {
			const light = Math.round(Math.min(1, (lumOf(env.up) + 0.45 * lumOf(env.sunCol)) / 0.88) ** 0.6 * 50) / 50;
			const warm = Math.round(Math.min(1, Math.max(0, (f.lights[0]?.col[0] ?? 0) / 3.4)) * 50) / 50;
			const jump = Math.abs(light - told.light) >= 0.1;
			if (!jump && clock - told.at < 0.25) return;
			if (light === told.light && warm === told.warm) return;
			told.at = clock;
			if (light !== told.light) told.on.style.setProperty('--scene-light', String((told.light = light)));
			if (warm !== told.warm) told.on.style.setProperty('--scene-warm', String((told.warm = warm)));
		};
		const tick = (now: number) => {
			raf = 0;
			if (stopped || engine.lost) return;
			if (!seen || document.visibilityState !== 'visible') {
				last = 0;
				return;
			}
			const dt = last ? Math.min(0.1, (now - last) / 1000) : 0;
			last = now;
			clock += dt;
			const k = 1 - Math.exp(-dt * 3.2);
			eased.x += (target.x - eased.x) * k;
			eased.y += (target.y - eased.y) * k;
			eased.push += ((target.on ? 0.55 : 0) - eased.push) * k;
			input.push = eased.push;
			// The view breathes: a slow drift of a few whole pixels, and a slide after the pointer.
			const since = clock - start;
			pan = driftAt(since, eased.x, eased.y);
			// The sprites move in steps, like a game's; the wind, the fire and the air run on the smooth clock. The step is
			// the nearest one, as the still's is (`still`): the first frame is the still's step, so the swap shows no jump.
			const s = Math.round(clock * FPS);
			if (s !== step || dirty || !frame) {
				step = s;
				dirty = false;
				// The story reads the weather of its step from its input.
				Object.assign(input, { weather: weatherAt(s / FPS, spell) });
				frame = at(s / FPS, input);
				calm.aim(frame);
			}
			calm.ease(frame, dt);
			frame.time = clock;
			const weather = weatherAt(clock, spell);
			if (!firstStormDone) {
				if (weather.rain >= 0.15) {
					firstRainStarted = true;
					firstRainSecs += dt;
					if (firstRainSecs >= 10) {
						firstStormDone = true;
						figure.dispatchEvent(new CustomEvent('hero-first-storm'));
					}
				} else {
					if (firstRainStarted && weather.rain < 0.05) firstStormDone = true;
					firstRainSecs = 0;
				}
			}
			ambient(frame, clock, weather);
			wade(frame, clock, weather.pool);
			frame.weather = weather;
			const env: Env = envAt(clock, weather);
			cloudTravel += dt * CLOUD_PACE * (0.4 + 0.6 * weather.wind * weather.wind);
			env.cloudTravel = cloudTravel;
			env.hover = over ? WHO[over] : 0;
			view = viewFor(name, cw, ch, rect, px, artPx, pan);
			engine.render(view, frame, env, view.internal);
			tell(env, frame);
			ear.hear(frame, input, view, step / FPS);
			if (!live) {
				live = true;
				void engine.done().then(() => requestAnimationFrame(() => !stopped && figure.setAttribute('data-live', '')));
			}
			raf = requestAnimationFrame(tick);
		};
		const kick = () => {
			if (stopped || engine.lost) return;
			if (!seen || document.visibilityState !== 'visible') {
				if (raf) {
					cancelAnimationFrame(raf);
					raf = 0;
				}
				last = 0;
				return;
			}
			if (!raf) raf = requestAnimationFrame(tick);
		};
		kick();
		cleanup = () => {
			cancelAnimationFrame(raf);
			raf = 0;
			ro.disconnect();
			io.disconnect();
			if (watchRange) range.removeEventListener('change', onRange);
			document.removeEventListener('visibilitychange', onVis);
			figure.removeEventListener('pointermove', onMove);
			figure.removeEventListener('pointerleave', onLeave);
			figure.removeEventListener('click', onClick);
			figure.removeEventListener('hero-copy', onCopy);
			figure.style.cursor = '';
			figure.removeAttribute('data-live');
			ear.stop();
			engine.destroy();
		};
		if (stopped) cleanup();
	})();

	return {
		stop() {
			stopped = true;
			cleanup();
		},
	};
}

/**
 * The weather a still, a burst or the bench is drawn in: one held (sky.ts `Spell.force`), fair when left out, or
 * 'visit' for the weather of a visit that began at second 0 (seed 1): its showers come and go, for looking at a change.
 */
export type Held = Spell['force'] | 'visit';
const spellOf = (w: Held, o: { seed?: number; calm?: boolean } = {}): Spell => ({ seed: o.seed ?? 1, origin: 0, force: w === 'visit' ? undefined : (w ?? 'clear'), calm: !!o.calm });
export type StillOpts = {
	phone: boolean;
	/** The second of the loop; `STILL_TIME` when left out. */
	time?: number;
	/** The picture's size in pixels; the canvas is set to it. */
	width: number;
	height: number;
	/** Look closer: the frame point (0..1 from its left and top) to centre on, and how many times larger. */
	zoom?: [number, number, number];
	/** Centre the closer look on the fox, the robot or a bird (its eye), where it is at `time`, instead of on `zoom`'s point. */
	follow?: 'fox' | 'robot' | 'squirrel' | BirdName;
	/** Centre `zoom`'s look on this point of the world (x, y, z). */
	at?: V3;
	/** Draw the water's mirror image in the phone's frame too. */
	mirror?: boolean;
	/** Leave the robot and the fox out (their bones are made nothing): to judge the place without them. */
	noWalkers?: boolean;
	/** Leave the birds out (their bones are made nothing): scripts/hero-bird-check.ts --render tells their pixels by it. */
	noBirds?: boolean;
	/** Keep the firebox lit at this second whatever the hour (story.ts `holdFire`). */
	fire?: boolean;
	/** Show where the picture goes above white ('map'), or its look with the rest dimmed ('sim'): engine.ts `Engine.hdr`. */
	hdr?: Hdr;
	/** The side of an art pixel in the picture's pixels; the frame's own when left out. */
	art?: number;
	/** Draw the line round this thing, as when the pointer is over it. */
	hover?: Who;
	/** Also ask what is drawn at this canvas pixel (Engine.pick); `stillShown` gives the answer. */
	pick?: [number, number];
	/** The selection line drawn off the thing, two art pixels right and one down (Engine.plantSel): its check must fail. */
	plantSel?: boolean;
	/** Hold this weather (sky.ts `Spell.force`); fair when left out. */
	weather?: Held;
	/** The weather's seed (sky.ts `Spell.seed`): 1 when left out. */
	seed?: number;
	/** Reduced motion's weather (sky.ts `Spell.calm`): no flash, no bolt. */
	calm?: boolean;
	/** Read the frame back as it went to the canvas (engine.ts `Engine.grabNext`); `stillShown().peak` gives it. */
	peak?: boolean;
};

/** The picture's rectangle for a still or a burst: the whole frame, or `zoom`'s closer look (on `follow` or `at` where they are at second `t`). */
function rectOf(o: StillOpts, name: FrameName, t: number): ReturnType<typeof fullRect> {
	const rect = fullRect(o.width, o.height);
	if (!o.zoom) return rect;
	let [u, v, k] = o.zoom;
	if (o.follow || o.at) {
		// Where that one is in the whole frame: the story is stepped to the second first, which places it.
		const wx = weatherAt(t, spellOf(o.weather, o));
		const f = at(Math.round(t * FPS) / FPS, { ...REST, weather: wx });
		const art = o.art ?? Math.max(1, Math.round((FRAMES[name].art * o.width) / FRAMES[name].w));
		const whole = viewFor(name, o.width, o.height, rect, art, art, [0, 0]);
		const { right, up } = cameraAxes(whole.yaw, whole.pitch);
		// (A bird is followed on the smooth clock, at the second itself: it moves a wingbeat's keys within a step.)
		const bird = BIRD_NAMES.indexOf(o.follow as BirdName);
		// (The squirrel too, at its eye: squirrel.ts.)
		const aim = o.at ?? (bird >= 0 ? birdEye(bird, t, wx.wetAt, f.birdMoves) : o.follow === 'squirrel' ? (squirrelEye(f.squirrel ?? [], t) ?? undefined) : spots().find((c) => c.who === o.follow)?.at);
		if (aim) {
			const d: V3 = [aim[0] - whole.centre[0], aim[1] - whole.centre[1], aim[2] - whole.centre[2]];
			u = 0.5 + (d[0] * right[0] + d[1] * right[1] + d[2] * right[2]) / whole.upp / o.width;
			v = 0.5 - (d[0] * up[0] + d[1] * up[1] + d[2] * up[2]) / whole.upp / o.height;
		}
	}
	return { left: o.width / 2 - u * o.width * k, top: o.height / 2 - v * o.height * k, width: o.width * k, height: o.height * k };
}

/** One frame of the story, drawn into `canvas`. Resolves when it is issued, or with why not. */
export async function still(canvas: HTMLCanvasElement, o: StillOpts): Promise<string | null> {
	canvas.width = o.width;
	canvas.height = o.height;
	// (A still may ask for the mirror image even in the phone's frame: it is drawn once, so its cost is nothing.)
	const model = buildModel(o.phone);
	if (o.mirror) model.mirror = true;
	const engine = await Engine.create(canvas, model, false, o.hdr ?? 'off');
	if (typeof engine === 'string') return engine;
	const name: FrameName = o.phone ? 'phone' : 'wide';
	const rect = rectOf(o, name, o.time ?? STILL_TIME);
	const art = o.art ?? Math.max(1, Math.round((FRAMES[name].art * o.width) / FRAMES[name].w));
	const view = viewFor(name, o.width, o.height, rect, art, art, [0, 0]);
	const t = o.time ?? STILL_TIME;
	holdFire(!!o.fire);
	// (The two who live here are told the weather too: in a still of rain they have gone for shelter.)
	const weather = weatherAt(t, spellOf(o.weather, o));
	const f = at(Math.round(t * FPS) / FPS, { ...REST, weather });
	f.time = t;
	ambient(f, t, weather);
	wade(f, t, weather.pool);
	if (o.noWalkers) {
		// (The animator's bones: 1..11 and 26..47. The world's own are 24 and 25.)
		for (let i = 1; i < f.bones.length; i++) if (i <= 11 || i >= 26) f.bones[i] = f.bones[i].map(() => 0) as typeof f.bones[number];
		f.rings = [];
		f.prints = undefined;
	}
	if (o.noBirds) hideBirds(f.bones);
	const env = envAt(t, weather);
	if (o.hover) env.hover = WHO[o.hover];
	engine.plantSel = !!o.plantSel;
	const picked = o.pick ? engine.pick(o.pick[0], o.pick[1]) : null;
	engine.grabNext = !!o.peak;
	engine.render(view, f, env, view.internal);
	stillEngine = engine;
	shown = { engine, view, picked, peak: engine.peak };
	// (The footprints this frame holds that have not faded (twenty seconds), for scripts/hero-shot.ts --prints.)
	printsShown = [];
	const p = f.prints;
	for (let k = 0; p && k < p.length / 4; k++) {
		const age = t - p[k * 4 + 2];
		if (age >= 0 && age < 20) printsShown.push({ who: p[k * 4 + 3] % 2 ? 'fox' : 'robot', x: +p[k * 4].toFixed(2), z: +p[k * 4 + 1].toFixed(2), age: +age.toFixed(1) });
	}
	return null;
}
let printsShown: { who: 'robot' | 'fox'; x: number; z: number; age: number }[] = [];
/** After `still`: the footprints on its ground younger than twenty seconds, newest first (where to look for them). */
export const stillPrints = () => printsShown;
let stillEngine: Engine | null = null;
type Shown = { engine: Engine; view: View; picked: Promise<number> | null; peak: Promise<Peak> | null };
let shown: Shown | null = null;
/** After `still`: its engine (to read its targets), its view (where an art pixel lands), its `pick`'s answer and its `peak`'s read. For the checks. */
export function stillShown(): Shown | null {
	return shown;
}
/** After `still`: waits for the GPU, then frees it. */
export async function stillDone(): Promise<void> {
	await stillEngine?.done();
	stillEngine?.destroy();
	stillEngine = null;
	shown = null;
}

/** What `burst` counts in one part of the picture, a number per frame after the first. */
export type BurstPart = {
	/** Pixels that differ from the frame before, per thousand. */
	changed: number[];
	/** Pixels that went A, B, A over three frames (a thing shaking between two places), per thousand. */
	flips: number[];
	/** The mean brightness, 0..255: a shadow crossing the part moves it one way. */
	lum: number[];
	/**
	 * With `ink`: the pixels the ink lines and crease lights hold, per thousand of the part, and of those, per
	 * thousand, the ones whose ink went on, off, on (or off, on, off) over three frames where the picture without ink
	 * held still: the lines' own flicker, crawl and jumps, apart from what they are drawn on moving.
	 */
	ink?: number[];
	inkFlicker?: number[];
	/** With `rel`: the mean relative luminance (WCAG 2, 0..1), for the flash check (scripts/hero-flash-check.ts). */
	rel?: number[];
};
/**
 * Draws `n` frames `1 / fps` apart from second `from`, as the page would in a row, and counts what changes from frame
 * to frame in each of `parts` (left, top, right, bottom as shares of the picture). Leaves `canvas` holding a map of
 * where pixels flipped back and forth (white: on most frames). The check that nothing buzzes and shadows move evenly.
 * `zoom` (with `follow` or `at`, placed at second `from`) holds a closer look still for the whole burst; `keep`
 * hands back that many frames from frame `keepFrom` (0 if not given) as PNG data URLs (`frames`), to lay side by side.
 */
/** Make every bird's bones nothing (StillOpts `noBirds`). */
function hideBirds(bones: Frame['bones']) {
	for (const [name, b] of Object.entries(BONE)) if (name.startsWith('bird')) bones[b] = bones[b].map(() => 0) as (typeof bones)[number];
}

export async function burst(
	canvas: HTMLCanvasElement,
	o: StillOpts & { from: number; n: number; fps: number; parts: Record<string, [number, number, number, number]>; drift?: number; still?: [number, number, number, number]; pan?: boolean; resize?: boolean; keep?: number; keepFrom?: number; ink?: boolean; rel?: boolean; plant?: boolean; track?: boolean },
): Promise<string | { parts: Record<string, BurstPart>; shift?: BurstPart & { moved: [number, number][]; resizedAt?: number }; frames: string[] }> {
	const gl = document.createElement('canvas');
	gl.width = o.width;
	gl.height = o.height;
	const engine = await Engine.create(gl, buildModel(o.phone));
	if (typeof engine === 'string') return engine;
	// (`plant`, for scripts/hero-flash-check.ts: lightning without its safety cap, every return stroke a real flash has.)
	const cap = { ...FLASH_CAP };
	if (o.plant) Object.assign(FLASH_CAP, { perSecond: Number.POSITIVE_INFINITY, mostly: Number.POSITIVE_INFINITY });
	const name: FrameName = o.phone ? 'phone' : 'wide';
	const art = o.art ?? Math.max(1, Math.round((FRAMES[name].art * o.width) / FRAMES[name].w));
	const rect = rectOf(o, name, o.from);
	let view = viewFor(name, o.width, o.height, rect, art, art, [0, 0]);
	const frames: string[] = [];
	// With `drift` the view moves as the page's does (that many times as fast), and `still`, a part that holds still
	// in the world (the cabinets), is followed: `moved` is how far it went from each frame to the next, in pixels.
	const moved: [number, number][] = [];
	const lean = [0, 0];
	let size: [number, number] = [o.width, o.height];
	let resizedAt: number | undefined;
	canvas.width = o.width;
	canvas.height = o.height;
	const c2 = canvas.getContext('2d', { willReadFrequently: true });
	if (!c2) return 'no 2d canvas';
	const px = o.width * o.height;
	let a: Uint32Array | null = null;
	let b: Uint32Array | null = null;
	const heat = new Uint16Array(px);
	const out: Record<string, BurstPart> = {};
	for (const k of Object.keys(o.parts)) out[k] = { changed: [], flips: [], lum: [], ...(o.ink ? { ink: [], inkFlicker: [] } : {}), ...(o.rel ? { rel: [] } : {}) };
	// (`rel`: each part's mean relative luminance, WCAG's, from the canvas's sRGB: a table of the 256 levels.)
	const lin = new Float32Array(256).map((_, v) => (v / 255 <= 0.04045 ? v / 255 / 12.92 : ((v / 255 + 0.055) / 1.055) ** 2.4));
	// (`ink`: each frame drawn again without its lines; the last three of both, to tell the lines' flicker.)
	const bare: Uint32Array[] = [];
	const inked: Uint8Array[] = [];
	const calm = calmer();
	let step = -1;
	let f: Frame | null = null;
	for (let i = 0; i < o.n; i++) {
		const t = o.from + i / o.fps;
		const s = Math.floor(t * FPS + 1e-6);
		if (s !== step || !f) {
			step = s;
			f = at(s / FPS, { ...REST, weather: weatherAt(s / FPS, spellOf(o.weather, o)) });
			calm.aim(f);
		}
		calm.ease(f, 1 / o.fps);
		f.time = t;
		const weather = weatherAt(t, spellOf(o.weather, o));
		ambient(f, t, weather);
		wade(f, t, weather.pool);
		if (o.noBirds) hideBirds(f.bones);
		// `pan`: the pointer goes to one corner of the picture, then the far one, then leaves, eased as the page eases
		// it. `resize`: halfway, the canvas gets smaller, as when the window does (that one frame the picture is laid
		// out anew: `resizedAt` names its pair, which is not a glide and not counted as one).
		const since = i / o.fps;
		const target = !o.pan ? [0, 0] : since >= 1 && since < 4 ? [0.9, -0.7] : since >= 4 && since < 7 ? [-0.8, 0.6] : [0, 0];
		const ek = 1 - Math.exp(-3.2 / o.fps);
		lean[0] += (target[0] - lean[0]) * ek;
		lean[1] += (target[1] - lean[1]) * ek;
		if (o.resize && i === Math.floor(o.n / 2)) {
			size = [o.width - 38, o.height - 22];
			gl.width = size[0];
			gl.height = size[1];
			resizedAt = moved.length;
		}
		if (o.drift || o.resize) view = viewFor(name, size[0], size[1], fullRect(size[0], size[1]), art, art, o.drift ? driftAt(since * o.drift, lean[0], lean[1]) : [0, 0]);
		// `track`: the closer look follows `follow` frame by frame (a bird's flight on a strip), not held where it was at `from`.
		else if (o.track && o.follow) view = viewFor(name, o.width, o.height, rectOf(o, name, t), art, art, [0, 0]);
		engine.render(view, f, envAt(t, weather), view.internal);
		// The canvas holds the frame only until it is presented: copy it now.
		c2.drawImage(gl, 0, 0);
		if (i >= (o.keepFrom ?? 0) && i < (o.keepFrom ?? 0) + (o.keep ?? 0)) frames.push(canvas.toDataURL('image/png'));
		const cur = new Uint32Array(c2.getImageData(0, 0, o.width, o.height).data.buffer);
		if (o.ink) {
			engine.inkOff = true;
			engine.render(view, f, envAt(t, weather), view.internal);
			engine.inkOff = false;
			c2.drawImage(gl, 0, 0);
			const off = new Uint32Array(c2.getImageData(0, 0, o.width, o.height).data.buffer);
			const m = new Uint8Array(px);
			for (let j = 0; j < px; j++) m[j] = cur[j] !== off[j] ? 1 : 0;
			bare.push(off);
			inked.push(m);
			if (bare.length > 3) (bare.shift(), inked.shift());
		}
		if (b && o.still) {
			// The shift of the still part that leaves the fewest pixels different.
			const [l, tp, r, bt] = o.still.map((v, k) => Math.floor(v * (k % 2 ? o.height : o.width)));
			let best: [number, number] = [0, 0];
			let least = Infinity;
			for (let dy = -5; dy <= 5; dy++) {
				for (let dx = -5; dx <= 5; dx++) {
					let diff = 0;
					for (let y = tp; y < bt; y += 2) for (let x = l; x < r; x += 2) if (cur[y * o.width + x] !== b[(y + dy) * o.width + x + dx]) diff++;
					if (diff < least || (diff === least && Math.abs(dx) + Math.abs(dy) < Math.abs(best[0]) + Math.abs(best[1]))) {
						least = diff;
						best = [dx, dy];
					}
				}
			}
			moved.push(best);
		}
		for (const [k, [l, tp, r, bt]] of Object.entries(o.parts)) {
			let changed = 0;
			let flips = 0;
			let lum = 0;
			let rel = 0;
			let count = 0;
			for (let y = Math.floor(tp * o.height); y < Math.floor(bt * o.height); y++) {
				for (let x = Math.floor(l * o.width); x < Math.floor(r * o.width); x++) {
					const j = y * o.width + x;
					const v = cur[j];
					count++;
					lum += ((v & 255) * 3 + ((v >> 8) & 255) * 6 + ((v >> 16) & 255)) / 10;
					if (o.rel) rel += 0.2126 * lin[v & 255] + 0.7152 * lin[(v >> 8) & 255] + 0.0722 * lin[(v >> 16) & 255];
					if (b && v !== b[j]) {
						changed++;
						if (a && v === a[j]) flips++;
					}
				}
			}
			if (o.ink) {
				const [ma, mb, mc] = inked.length === 3 ? inked : [null, null, inked[inked.length - 1]];
				const [oa, ob, oc] = bare;
				let ink = 0;
				let flick = 0;
				for (let y = Math.floor(tp * o.height); y < Math.floor(bt * o.height); y++) {
					for (let x = Math.floor(l * o.width); x < Math.floor(r * o.width); x++) {
						const j = y * o.width + x;
						ink += mc[j];
						if (ma && mb && mc[j] !== mb[j] && mc[j] === ma[j] && oa[j] === ob[j] && ob[j] === oc[j]) flick++;
					}
				}
				out[k].ink!.push(Math.round((ink / count) * 10000) / 10);
				if (ma) out[k].inkFlicker!.push(Math.round((flick / Math.max(1, ink)) * 10000) / 10);
			}
			if (b) out[k].changed.push(Math.round((changed / count) * 10000) / 10);
			if (a) out[k].flips.push(Math.round((flips / count) * 10000) / 10);
			out[k].lum.push(Math.round((lum / count) * 100) / 100);
			if (o.rel) out[k].rel!.push(Math.round((rel / count) * 1e5) / 1e5);
		}
		if (a && b) for (let j = 0; j < px; j++) if (cur[j] !== b[j] && cur[j] === a[j]) heat[j]++;
		a = b;
		b = cur;
		await engine.done();
	}
	engine.destroy();
	Object.assign(FLASH_CAP, cap);
	const img = c2.createImageData(o.width, o.height);
	for (let j = 0; j < px; j++) {
		const v = Math.min(255, Math.round((heat[j] / Math.max(1, o.n - 2)) * 2 * 255));
		img.data[j * 4] = v;
		img.data[j * 4 + 1] = v;
		img.data[j * 4 + 2] = v;
		img.data[j * 4 + 3] = 255;
	}
	c2.putImageData(img, 0, 0);
	return { parts: out, frames, ...(o.still ? { shift: { changed: [], flips: [], lum: [], moved, resizedAt } } : {}) };
}

/** What `film` draws: the whole picture (wide or phone), `n` frames `1 / fps` apart from second `from`. */
export type FilmOpts = { width: number; height: number; from: number; n: number; fps: number; weather?: Held; seed?: number; fire?: boolean; light?: number; phone?: boolean };
/**
 * Draws a run of frames as the page draws them in a row (the story's steps, the lamps eased between them, the weather
 * and the water on the smooth clock, as `burst` steps them) and hands each to `sink` as it is drawn, `canvas` holding
 * it: scripts/og-video.ts's link-preview loop. `fire` keeps the firebox lit (story.ts `holdFire`); `light` holds the
 * sky's hour at that second (sky.ts `envAt`) and the day dial's needle with it, while all else runs on, so the loop's
 * two ends are lit alike and the needle does not jump where it closes.
 */
export async function film(canvas: HTMLCanvasElement, o: FilmOpts, sink: (i: number) => Promise<void>): Promise<string | null> {
	const gl = document.createElement('canvas');
	gl.width = o.width;
	gl.height = o.height;
	const engine = await Engine.create(gl, buildModel(!!o.phone));
	if (typeof engine === 'string') return engine;
	holdFire(!!o.fire);
	const frameKind: FrameName = o.phone ? 'phone' : 'wide';
	const art = Math.max(1, Math.round((FRAMES[frameKind].art * o.width) / FRAMES[frameKind].w));
	const view = viewFor(frameKind, o.width, o.height, fullRect(o.width, o.height), art, art, [0, 0]);
	canvas.width = o.width;
	canvas.height = o.height;
	const c2 = canvas.getContext('2d');
	if (!c2) return 'no 2d canvas';
	const spell = spellOf(o.weather, o);
	const calm = calmer();
	let step = -1;
	let f: Frame | null = null;
	let dial: Frame['bones'][number] | undefined;
	for (let i = 0; i < o.n; i++) {
		const t = o.from + i / o.fps;
		const s = Math.floor(t * FPS + 1e-6);
		if (s !== step || !f) {
			step = s;
			f = at(s / FPS, { ...REST, weather: weatherAt(s / FPS, spell) });
			calm.aim(f);
		}
		calm.ease(f, 1 / o.fps);
		f.time = t;
		const weather = weatherAt(t, spell);
		if (o.light !== undefined && !dial) {
			// The dial's needle at the held hour: the world's bones at that second, then the firebox's light put back
			// (ambient scales it by this moment's flicker; the call for `t` below does that once).
			const col = f.lights[0]?.col;
			const lit = f.lit[0];
			ambient(f, o.light, weather);
			dial = f.bones[WORLD_BONE.dial];
			if (f.lights[0] && col) f.lights[0].col = col;
			if (lit !== undefined) f.lit[0] = lit;
		}
		ambient(f, t, weather);
		if (dial) f.bones[WORLD_BONE.dial] = dial;
		wade(f, t, weather.pool);
		engine.render(view, f, envAt(o.light ?? t, weather), view.internal);
		// The canvas holds the frame only until it is presented: copy it now.
		c2.drawImage(gl, 0, 0);
		await sink(i);
		await engine.done();
	}
	engine.destroy();
	return null;
}

/** Draws `frames` frames as the page would (canvas of `width` x `height` device pixels at `dpr`), and gives the GPU time of each in ms. */
export async function bench(canvas: HTMLCanvasElement, o: { phone: boolean; width: number; height: number; dpr: number; frames: number; weather?: Held }): Promise<{ gpu: number[]; cpu: number[]; rope: number[]; internal: [number, number] } | string> {
	canvas.width = o.width;
	canvas.height = o.height;
	const engine = await Engine.create(canvas, buildModel(o.phone), true);
	if (typeof engine === 'string') return engine;
	const name: FrameName = o.phone ? 'phone' : 'wide';
	const cw = o.width / o.dpr;
	const ch = o.height / o.dpr;
	const f = FRAMES[name];
	const h = Math.max(ch, cw / f.aspect);
	const rect: Rect = { left: (cw - h * f.aspect) / 2, top: (ch - h) / 2, width: h * f.aspect, height: h };
	const artPx = artPxFor(o.dpr, o.phone);
	const view = viewFor(name, cw, ch, rect, artPx / o.dpr, artPx, [0, 0]);
	const cpu: number[] = [];
	const rope: number[] = [];
	for (let i = 0; i < o.frames; i++) {
		const t0 = performance.now();
		const t = STILL_TIME - 3 + i / 60;
		const f = at(t, { ...REST, pointer: [0, 0.3, 0], push: 0.3 });
		const weather = weatherAt(t, spellOf(o.weather));
		ambient(f, t, weather);
		wade(f, t, weather.pool);
		engine.render(view, f, envAt(t, weather), view.internal);
		cpu.push(performance.now() - t0);
		rope.push(engine.ropeMs);
		await engine.done();
		await new Promise((r) => requestAnimationFrame(r));
	}
	await new Promise((r) => setTimeout(r, 100));
	const gpu = engine.gpuMs.slice();
	engine.destroy();
	return { gpu, cpu, rope, internal: view.internal };
}

/**
 * The dripping leaf nearest a point, in the open if there is one near, and when it next dumps its water at or after
 * `after` (for a close look: `hero-shot.ts --leaf-dump`).
 */
export function leafNear(p: V3, after: number, phone = false): { p: V3; key: number; open: number; at: number; period: number } | null {
	const all = buildModel(phone).drippers ?? [];
	let best: (typeof all)[number] | null = null;
	let least = Infinity;
	for (const d of all) {
		const dist = Math.hypot(d.p[0] - p[0], d.p[1] - p[1], d.p[2] - p[2]) + (1 - d.open) * 2;
		if (dist < least) [least, best] = [dist, d];
	}
	return best ? { ...best, ...leafDump(best.key, after) } : null;
}

/**
 * Where plants of one kind are, nearest `near` first (for aiming a close look: `hero-shot.ts --where`). `kind` is a
 * draw's name (grass, fern, stem, flower, crown, ivy, falling) or `dripper` / `ivy-dripper`: the leaves that let drops
 * go, with the second each next dumps at or after `after`.
 */
export function where(kind: string, near: V3 = [-1, 0.5, 0.5], after = 0, phone = false): { kinds: string[]; found: { p: V3; key: number; at?: number }[] } {
	const m = buildModel(phone);
	const kinds = [...m.plantDraws.map((d) => d.name ?? '?'), 'dripper', 'ivy-dripper'];
	const r3 = (p: ArrayLike<number>): V3 => [Math.round(p[0] * 1000) / 1000, Math.round(p[1] * 1000) / 1000, Math.round(p[2] * 1000) / 1000];
	let found: { p: V3; key: number; at?: number }[] = [];
	if (kind === 'dripper' || kind === 'ivy-dripper') found = (m.drippers ?? []).filter((d) => (kind === 'dripper') !== !!d.ivy).map((d) => ({ p: r3(d.p), key: d.key, at: leafDump(d.key, after).at }));
	else for (const d of m.plantDraws) if (d.name === kind) for (let i = d.inst; i < d.inst + d.n; i++) found.push({ p: r3(m.plantInst.subarray(i * 12, i * 12 + 3)), key: m.plantInst[i * 12 + 6] });
	const far = (p: V3) => Math.hypot(p[0] - near[0], p[1] - near[1], p[2] - near[2]);
	return { kinds, found: found.sort((a, b) => far(a.p) - far(b.p)).slice(0, 6) };
}

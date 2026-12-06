/**
 * The film's player: a full-screen dialog over the page that plays content/film.flecs chapter by chapter.
 *
 * Each chapter is a place of its own (client/lib/film-scenes.ts) drawn by client/lib/film-gpu.ts. Moving to another
 * chapter is a cut the next place names (`Scene.enter`): the renderer keeps the last frame of the place before and
 * blends it into the new one, which is already moving (a zoom through one light into the next, a whip, a bend), so
 * one place flows into the next. Going back, or with less motion, it is a quick dissolve. Nothing moves on by itself: a chapter plays its beats, then rests on its last
 * caption with the place alive until the reader moves on. A tap the scene uses stays in the scene; any other tap moves
 * on (the left fifth goes back). Keys: arrows, space, enter, page up and down, f, m, Escape. Captions pop in word by
 * word from the chapter's beats.
 *
 * The reader stands in the place: the pointer turns the camera a little on top of the chapter's own move and of a
 * cut (`Look`: a few degrees and a small step sideways, on a critically damped spring; a finger drags the view, a
 * phone that reports its tilt unasked tilts it), the sound turns with it, and scenes get the pointer as a world ray
 * (`SceneCtx.pointer`). A reader who asked for less motion gets none of it.
 *
 * `preview` draws the first chapter's place into a small canvas with the same look (the home page's poster on hover,
 * client/home.ts); `openFilm({ from })` takes that canvas and renderer over and cuts from where it was into the film.
 *
 * Started from client/film.ts, which home.ts imports by URL when the reader hovers the poster or presses play.
 */
import { Batch, Gpu, type Camera, type Mat4, type Vec3, type World } from './film-gpu';
import { LAND_OF, SCENES, blendOf, type Enter, type Env, type Scene, type SceneCtx } from './film-scenes';
import { createScore } from './film-audio';

export type FilmBeat = { text: string; from: number; to: number; card?: true };
export type FilmChapter = { id: string; title: string; scene: string; seconds: number; beats: FilmBeat[]; nums: Record<string, number>; texts: Record<string, string> };
export type FilmScript = { chapters: FilmChapter[] };
export type FilmOpts = {
	script: FilmScript;
	track(name: string, props?: Record<string, string | number | boolean | null>): void;
	/** Close the film and take the reader to the page's first section. */
	read(): void;
	/** Play the film's video instead, where the page has one: offered when the film cannot start. */
	video?(): void;
	onClose?(): void;
	/** The chapter to open at (`#watch-5` opens the sixth); 0 when absent. */
	start?: number;
	/** A running `preview`: the film takes its canvas, renderer and view, and cuts from there into the first chapter. */
	from?: FilmPreview;
	/**
	 * For an offline renderer (a trailer, the poster, a still): called once the renderer is up. The film then draws
	 * only when asked, each frame at an exact time; the reader's look and the cuts are left out.
	 */
	control?(c: FilmControl): void;
};

/** The offline renderer's hold on an open film (`FilmOpts.control`). */
export type FilmControl = {
	/** The renderer: `gpu.setQuality('offline', { scale })` before drawing (see the top of client/lib/film-gpu.ts). */
	gpu: Gpu;
	/**
	 * Draws chapter `index` at `seconds` into it, as `subframes` jittered sub-frames spread over the `shutter` seconds
	 * before it (supersampling and motion blur; 1 and 0 if unset). The clock is the film's own (no wall clock), so the
	 * same call draws the same picture. Resolves when the GPU is done. Captions and labels are page text, not pixels.
	 */
	frame(index: number, seconds: number, o?: { subframes?: number; shutter?: number }): Promise<void>;
};

/**
 * `window.__film` when the page was opened with `?film-render` (scripts/film-render.ts): the film stands still, makes
 * no sound and draws at the renderer's offline quality, and `seek` puts it at an exact frame. Its timeline is fixed:
 * the first chapter lands 0.5 s in; every chapter plays its `seconds` from its landing, then the next one's cut
 * begins and lands 1.25 s later (the plan scripts/film-audio-render.ts renders the score to, so the two
 * fit). The same seeks give the same frames: the clock is the film's, the page's animations are held to it, and the
 * reader's look is left out. Query: `fps` (60), `scale` (render pixels per CSS pixel; the screen's), `sub` (sub-frames
 * averaged into a frame, 1) and `shutter` (the share of a frame they are spread over, 0.5), `ui=1` (the bar and
 * buttons, hidden otherwise), `captions=0` (no captions).
 */
export type FilmRender = {
	fps: number;
	/** Each chapter on the timeline, in seconds: its cut begins (`go`), it lands, it ends (the next `go`). */
	plan: { go: number; land: number; end: number }[];
	/**
	 * Puts the film `seconds` after chapter `chapter`'s `go` and draws that frame; resolves once it is presented.
	 * Frames asked for in order cost one step each; any other frame is reached by playing, undrawn, from the landing of
	 * the chapter before.
	 */
	seek(chapter: number, seconds: number): Promise<void>;
};
/** The first chapter's landing and a later chapter's, in seconds after its `go`, on a rendered film's timeline. */
const RENDER_FIRST = 0.5;
const RENDER_LAND = 1.25;

function renderPlan(chapters: FilmChapter[]): FilmRender['plan'] {
	let t = 0;
	return chapters.map((c, i) => {
		const go = t;
		const land = go + (i ? RENDER_LAND : RENDER_FIRST);
		t = land + c.seconds;
		return { go, land, end: t };
	});
}

function renderMode(): { fps: number; scale: number; sub: number; shutter: number; ui: boolean; captions: boolean } | null {
	const q = new URLSearchParams(location.search);
	if (!q.has('film-render')) return null;
	const num = (k: string, d: number, lo: number, hi: number) => {
		const v = Number(q.get(k) ?? d);
		return Number.isFinite(v) ? clamp(v, lo, hi) : d;
	};
	// At least 20 frames a second: the scenes are written for steps of 50 ms or less.
	return { fps: num('fps', 60, 20, 240), scale: num('scale', window.devicePixelRatio || 1, 0.25, 4), sub: Math.round(num('sub', 1, 1, 64)), shutter: num('shutter', 0.5, 0, 1), ui: q.get('ui') === '1', captions: q.get('captions') !== '0' };
}

/** Seconds of a cut between chapters when the next place names none. */
const FLIGHT = 1.4;
/** A reader who asked for less motion gets a plain cross-dissolve. */
const FADE = 1;
/** Going back is a quick dissolve. */
const BACK = 0.45;
/** Scene metres to the score's units (client/lib/film-audio.ts hears a few hundred units around the camera). */
const AUDIO = 0.1;

const clamp = (x: number, a = 0, b = 1) => (x < a ? a : x > b ? b : x);
const lerp = (a: number, b: number, t: number) => a + (b - a) * t;
const smooth = (a: number, b: number, x: number) => {
	const t = clamp((x - a) / (b - a));
	return t * t * (3 - 2 * t);
};

function el<K extends keyof HTMLElementTagNameMap>(tag: K, cls: string, parent?: HTMLElement, html?: string): HTMLElementTagNameMap[K] {
	const e = document.createElement(tag);
	e.className = cls;
	if (html !== undefined) e.innerHTML = html;
	parent?.append(e);
	return e;
}

const esc = (s: string) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');

/**
 * A beat's text as word spans that pop in one after another; `*words*` burn. Words with no space between them (a hot
 * word and the stop after it), and a number and its short unit ("0.88 s"), are held in one unbreakable group, so a
 * line never starts with punctuation or a bare unit.
 */
function captionHtml(text: string): string {
	let i = 0;
	const out: string[] = [];
	let run: string[] = [];
	const flush = () => {
		if (run.length > 1) out.push(`<span class="wg">${run.join('')}</span>`);
		else out.push(...run);
		run = [];
	};
	for (const part of text.split(/(\*[^*]+\*)/).filter(Boolean)) {
		const hot = part.startsWith('*') && part.endsWith('*');
		const ws = (hot ? part.slice(1, -1) : part).split(/(\s+)/);
		ws.forEach((w, k) => {
			if (!w) return;
			if (/^\s+$/.test(w)) {
				if (/^[\d.,]+$/.test(ws[k - 1] ?? '') && /^[a-z]{1,2}\W*$/i.test(ws[k + 1] ?? '')) run.push(' ');
				else {
					flush();
					out.push(w);
				}
			} else run.push(`<span class="w${hot ? ' hot' : ''}" data-i="${i++}">${esc(w)}</span>`);
		});
	}
	flush();
	return out.join('');
}

type Live = { index: number; scene: Scene; layer: HTMLElement; s: number; cam: Camera | null };

// ---------------------------------------------------------------------------------------------------------------
// The look: the reader's pointer turns the camera a little, so the place is stood in, not watched.

const RAD = Math.PI / 180;
/** The turn with the pointer at the picture's edge, sideways and up or down. */
const LOOK_YAW = 4 * RAD;
const LOOK_PITCH = 2.5 * RAD;
/**
 * The eye's step sideways at the edge, as a share of its distance to the point it looks at (half that up or down), and
 * never more than `LOOK_LEAN` metres, a head's lean: a scene may aim at a point a kilometre along its view while its
 * subject hangs five metres away, and a step scaled to the aim alone would throw that subject out of the picture.
 */
const LOOK_STEP = 0.004;
const LOOK_LEAN = 0.12;
/** The spring's natural frequency, rad/s: critically damped, it is all but there in a second. */
const LOOK_W = 5.5;
/** A pointer that has not moved for this long (ms) lets the view ease back to the centre. */
const LOOK_IDLE = 4000;
/** A finger's drag of this share of the picture's shorter side is the whole turn. */
const LOOK_DRAG = 0.35;
/** Degrees of a phone's tilt from how it has been held that are the whole turn. */
const LOOK_TILT = 12;

class Look {
	/** Where the view is, -1..1: x to the right, y up. */
	x = 0;
	y = 0;
	private vx = 0;
	private vy = 0;

	/**
	 * Moves toward (tx, ty) for `dt` seconds: the exact step of a critically damped spring, so the motion is the same at
	 * any frame rate and never overshoots.
	 */
	step(tx: number, ty: number, dt: number) {
		if (dt <= 0) return;
		const e = Math.exp(-LOOK_W * dt);
		const dx = this.x - tx;
		const ax = (this.vx + LOOK_W * dx) * dt;
		this.x = tx + (dx + ax) * e;
		this.vx = (this.vx - LOOK_W * ax) * e;
		const dy = this.y - ty;
		const ay = (this.vy + LOOK_W * dy) * dt;
		this.y = ty + (dy + ay) * e;
		this.vy = (this.vy - LOOK_W * ay) * e;
	}

	/** `cam` as the reader has turned it: the head turns toward the pointer and leans a little the same way. */
	apply(cam: Camera): Camera {
		if (Math.abs(this.x) < 1e-5 && Math.abs(this.y) < 1e-5) return cam;
		const f: Vec3 = [cam.at[0] - cam.eye[0], cam.at[1] - cam.eye[1], cam.at[2] - cam.eye[2]];
		const fl = Math.hypot(f[0], f[1], f[2]) || 1;
		const d: Vec3 = [f[0] / fl, f[1] / fl, f[2] / fl];
		const side = Math.hypot(d[0], d[2]);
		if (side < 1e-4) return cam;
		const r: Vec3 = [-d[2] / side, 0, d[0] / side];
		const u: Vec3 = [r[1] * d[2] - r[2] * d[1], r[2] * d[0] - r[0] * d[2], r[0] * d[1] - r[1] * d[0]];
		const lean = Math.min(fl * LOOK_STEP, LOOK_LEAN);
		const sx = this.x * lean;
		const sy = this.y * lean * 0.5;
		const yaw = Math.tan(this.x * LOOK_YAW) * fl;
		const pitch = Math.tan(this.y * LOOK_PITCH) * fl;
		const eye: Vec3 = [cam.eye[0] + r[0] * sx + u[0] * sy, cam.eye[1] + r[1] * sx + u[1] * sy, cam.eye[2] + r[2] * sx + u[2] * sy];
		return {
			...cam,
			eye,
			at: [eye[0] + f[0] + r[0] * yaw + u[0] * pitch, eye[1] + f[1] + r[1] * yaw + u[1] * pitch, eye[2] + f[2] + r[2] * yaw + u[2] * pitch],
		};
	}
}


/**
 * Dust a pace from the eye, drifting slowly and lit only by the sun: faint, brighter looking toward it, so the air
 * between the reader and the place is felt in daylight. None at night, under the moon, in the storm's dark or in a
 * fade to black (the dawn's black opening). In a cut the lens narrows under it, so it streams past the eye.
 */
const DUST = Array.from({ length: 10 }, (_, i) => {
	const h = (k: number) => {
		const v = Math.sin(i * 127.1 + k * 311.7) * 43758.5453;
		return v - Math.floor(v);
	};
	return { x: h(1), y: h(2), d: 0.5 + 1.6 * h(3), v: 0.004 + 0.01 * h(4), ph: h(5) * 6.283 };
});
function lensDust(b: Batch, cam: Camera, w: World, t: number, aspect: number) {
	const f = norm([cam.at[0] - cam.eye[0], cam.at[1] - cam.eye[1], cam.at[2] - cam.eye[2]]);
	const r = norm([-f[2], 0, f[0]]);
	const u: Vec3 = [r[1] * f[2] - r[2] * f[1], r[2] * f[0] - r[0] * f[2], r[0] * f[1] - r[1] * f[0]];
	const sun = norm(w.sun);
	const facing = Math.max(0, f[0] * sun[0] + f[1] * sun[1] + f[2] * sun[2]);
	const lit = Math.min(1, w.sunAmt) * smooth(0, 0.1, sun[1]) * (w.moon ? 0 : 1) * (1 - (w.black ?? 0));
	if (lit < 0.01) return;
	const amt = ((0.008 + 0.12 * facing ** 6) * lit) / Math.max(w.exposure, 0.5);
	const th = Math.tan(cam.fov / 2);
	for (const m of DUST) {
		// Across the picture, wrapping: x and y in -1..1 of the frame at the mote's distance.
		const x = ((m.x + t * m.v + 0.02 * Math.sin(t * 0.3 + m.ph)) % 1) * 2 - 1;
		const y = ((m.y - t * m.v * 0.4 + 1000) % 1) * 2 - 1;
		const tw = 0.6 + 0.4 * Math.sin(t * 0.7 + m.ph);
		const p: Vec3 = [0, 0, 0];
		for (let k = 0; k < 3; k++) p[k] = cam.eye[k]! + f[k]! * m.d + r[k]! * x * m.d * th * aspect + u[k]! * y * m.d * th;
		b.glow(p, 0.006 * m.d, [1, 0.92, 0.8], amt * tw);
	}
}
function norm(v: Vec3): Vec3 {
	const l = Math.hypot(v[0], v[1], v[2]) || 1;
	return [v[0] / l, v[1] / l, v[2] / l];
}

type Pointer = NonNullable<SceneCtx['pointer']>;
/** The pointer when it is nowhere (a preview, the frame before the first view). */
const NO_POINTER: Pointer = { ndc: [0, 0], ray: { origin: [0, 0, 0], dir: [0, 0, -1] }, down: false, active: false };

// ---------------------------------------------------------------------------------------------------------------
// The preview: the first chapter's place in a small canvas, alive under the pointer (the home page's poster).

/** What a preview hands the film: see `FilmOpts.from`. */
type Handed = { canvas: HTMLCanvasElement; gpu: Gpu; live: Live; look: Look };

export type FilmPreview = {
	/**
	 * Draws (true) or stops (false); stopped, it asks nothing of the GPU. `drawn` is called once, when the picture of
	 * this run is on the canvas.
	 */
	run(on: boolean, drawn?: () => void): void;
	/** The pointer over the canvas as fractions of it (0..1 from its left and top), or null when it has left. */
	point(at: { x: number; y: number } | null): void;
	/** The graphics device is gone: destroy it and show the still. */
	readonly lost: boolean;
	/** For `openFilm`: the canvas, renderer and view, once; the preview is then over and the film owns them. */
	take(): Handed | null;
	/** Stops and frees the renderer. */
	destroy(): void;
};

/**
 * A preview starts this many seconds before the first chapter's end, where its opening has come up out of the dark and
 * the camera has drawn back to the whole place, and plays on from there. The poster's still is that frame:
 * `scripts/film-render.ts --frame 0,<0.5 + the chapter's seconds - PREVIEW_BACK>`.
 */
const PREVIEW_BACK = 1.5;
/**
 * A preview is drawn as if its canvas were this much larger each way: the renderer works at about one sample per CSS
 * pixel (its clouds at half that), soft in a small picture beside the still it replaces. Its `adapt` still lowers the
 * scale on a slow GPU.
 */
const PREVIEW_SHARP = 1.5;

/**
 * The film's first place drawn into `canvas`, with the look: for a caller that shows it on hover. Resolves once the
 * renderer is up, stopped (call `run(true)`), or to the reason there is none. Makes no sound and writes no words.
 */
export async function preview(canvas: HTMLCanvasElement, script: FilmScript): Promise<FilmPreview | string> {
	const c = script.chapters[0];
	const ctor = c && SCENES[c.scene];
	if (!c || !ctor) return 'The film has no first chapter.';
	if (matchMedia('(prefers-reduced-motion: reduce)').matches) return 'Less motion was asked for.';
	const made = await Gpu.create(canvas, matchMedia('(pointer: coarse)').matches);
	if (typeof made === 'string') return made;
	const gpu = made;
	const batch = new Batch();
	const look = new Look();
	const layer = el('div', 'film-layer');
	const scene = ctor({ layer, nums: c.nums, texts: c.texts, beats: c.beats, cue: () => {}, interact: () => {}, actions: { next: () => {}, replay: () => {}, read: () => {}, copy: async () => false } });
	const live: Live = { index: 0, scene, layer, s: Math.max(0, c.seconds - PREVIEW_BACK), cam: null };
	let over = false; // taken or destroyed
	let on = false;
	let raf = 0;
	let last = 0;
	let frames = 0;
	let onDrawn: (() => void) | undefined;
	const target = { x: 0, y: 0, at: 0, in: false };

	function tick(now: number) {
		if (!on || over) return;
		if (gpu.lost) {
			on = false;
			return;
		}
		raf = requestAnimationFrame(tick);
		const W = canvas.clientWidth;
		const H = canvas.clientHeight;
		if (W < 2 || H < 2) return;
		const ms = last ? now - last : 16;
		const dt = Math.min(0.05, ms / 1000);
		last = now;
		gpu.adapt(ms);
		live.s += dt;
		const ctx: SceneCtx = { s: live.s, dt, w: W, h: H, aspect: W / H, portrait: W / H < 0.9, b: batch, ptr: { x: 0, y: 0, inside: false }, pointer: NO_POINTER, hit: () => null, project: () => [0, 0, false] };
		const steer = target.in && now - target.at < LOOK_IDLE;
		look.step(steer ? target.x : 0, steer ? target.y : 0, dt);
		const cam = look.apply(scene.camera(ctx));
		live.cam = cam;
		batch.reset();
		gpu.draw(W * PREVIEW_SHARP, H * PREVIEW_SHARP, now / 1000, cam, scene.frame(ctx), batch, null, false);
		// The clouds need a few frames of history before the picture is clean.
		if (++frames === 4 && onDrawn) {
			const f = onDrawn;
			onDrawn = undefined;
			f();
		}
	}

	return {
		run(want, drawn) {
			if (over) return;
			if (!want) {
				on = false;
				onDrawn = undefined;
				cancelAnimationFrame(raf);
				return;
			}
			if (on) {
				// Already drawing: the picture is there, or will say so itself.
				if (frames >= 4) drawn?.();
				else onDrawn = drawn;
				return;
			}
			on = true;
			onDrawn = drawn;
			last = 0;
			frames = 0;
			raf = requestAnimationFrame(tick);
		},
		point(at) {
			target.in = at !== null;
			if (!at) return;
			target.x = clamp(at.x * 2 - 1, -1, 1);
			target.y = clamp(1 - at.y * 2, -1, 1);
			target.at = performance.now();
		},
		get lost() {
			return gpu.lost;
		},
		take() {
			if (over || gpu.lost) return null;
			over = true;
			on = false;
			cancelAnimationFrame(raf);
			return { canvas, gpu, live, look };
		},
		destroy() {
			if (over) return;
			over = true;
			on = false;
			cancelAnimationFrame(raf);
			gpu.destroy();
		},
	};
}

let opened: { close(): void } | null = null;

export async function openFilm(opts: FilmOpts): Promise<void> {
	if (opened) return;
	const { chapters } = opts.script;
	const still = matchMedia('(prefers-reduced-motion: reduce)').matches;
	const mobile = matchMedia('(pointer: coarse)').matches;
	const before = document.activeElement instanceof HTMLElement ? document.activeElement : null;
	// A script is stepping the film (`?film-render`): no sound, no events, no history entry, no clock of the page's.
	const render = renderMode();
	if (render) opts = { ...opts, track: () => {}, from: undefined };
	// The sound (client/lib/film-audio.ts), made inside the press that opened the film so it may start.
	const score = render ? null : createScore();
	score?.start();

	// The dialog.
	const root = el('div', 'film');
	root.setAttribute('role', 'dialog');
	root.setAttribute('aria-modal', 'true');
	root.setAttribute('aria-label', 'blaze, the film');
	root.tabIndex = -1;
	// A preview's canvas comes with its renderer and view: the film goes on in the same picture.
	const handed = opts.from?.take() ?? null;
	const canvas = handed?.canvas ?? document.createElement('canvas');
	canvas.className = 'film-canvas';
	root.append(canvas);
	canvas.setAttribute('aria-hidden', 'true');
	const labels = el('div', 'film-labels', root);
	const top = el('div', 'film-top', root);
	const title = el('div', 'film-title', top);
	const num = el('span', 'film-num', title);
	const name = el('span', 'film-name', title);
	const sndBtn = score ? el('button', 'film-btn film-snd', top, '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M4 9.5h3.5L12 5.5v13l-4.5-4H4z"/><path class="film-snd-on" d="M15.5 9a4.2 4.2 0 0 1 0 6M18.2 6.5a8 8 0 0 1 0 11"/><path class="film-snd-off" d="M16 9.5l5 5M21 9.5l-5 5"/></svg>') : null;
	const showMute = () => {
		if (!sndBtn || !score) return;
		sndBtn.classList.toggle('muted', score.muted);
		sndBtn.setAttribute('aria-pressed', String(score.muted));
		sndBtn.setAttribute('aria-label', score.muted ? 'Turn the sound on (m)' : 'Mute (m)');
	};
	const toggleMute = () => {
		score?.setMuted(!score.muted);
		showMute();
	};
	if (sndBtn) {
		sndBtn.type = 'button';
		sndBtn.addEventListener('click', toggleMute);
		showMute();
	}
	const closeBtn = el('button', 'film-x', top, '<span aria-hidden="true">✕</span>');
	closeBtn.type = 'button';
	closeBtn.setAttribute('aria-label', 'Close the film');
	const cap = el('div', 'film-cap', root);
	cap.setAttribute('aria-live', 'polite');
	const hint = el('div', 'film-hint', root);
	const reticle = el('div', 'film-reticle', root);
	reticle.setAttribute('aria-hidden', 'true');
	const msg = el('div', 'film-msg', root);
	msg.hidden = true;
	const cue = el('button', 'film-go', root, '<span class="film-go-t">Continue</span><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M5 12h14M13 6l6 6-6 6"/></svg>');
	const cueT = cue.querySelector<HTMLElement>('.film-go-t')!;
	cue.type = 'button';
	cue.setAttribute('aria-label', 'Next chapter');
	cue.addEventListener('click', () => next());
	const back1 = el('button', 'film-back', root, '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M19 12H5M11 6l-6 6 6 6"/></svg>');
	back1.type = 'button';
	back1.setAttribute('aria-label', 'Previous chapter');
	back1.addEventListener('click', () => back());

	document.body.append(root);
	document.documentElement.classList.add('film-open');
	root.focus();
	let pushed = false;
	if (!render && !location.hash.startsWith('#watch')) {
		history.pushState({ film: 1 }, '', '#watch');
		pushed = true;
	}

	// State.
	let index = 0;
	let ct = 0; // the chapter's clock: its captions
	let paused = false; // the tab is hidden: everything stops
	let settled = false; // the chapter has played its beats and waits for the reader
	let cur: Live | null = null; // the place on screen
	let flight = 1; // 0..1 through the cut into the place on screen; it lands at 1
	let flightLen = FLIGHT;
	// The cut: how the place before's last frame (kept by the renderer) meets this one, and its light on screen.
	let cut: { how: Enter | null; from: [number, number] } | null = null;
	let watched = 0;
	let beatKey = '';
	let raf = 0;
	let alive = true;
	let lastMove = performance.now();
	const ptr = { x: 0, y: 0, inside: false };
	// A chapter's hint shows the first time it is visited, until the reader does what it says; what the reader did with
	// the place this visit (`Env.interact` kinds), and when it last answered (the reticle warms).
	const hinted = new Set<number>();
	let hintNow = false;
	const touched = new Set<string>();
	let answered = -1e9;
	// What steers the look: a mouse where it is, a finger by how far it has dragged, a phone by how it is tilted.
	const look = handed?.look ?? new Look();
	const mouse = { x: 0, y: 0, over: false, at: 0 };
	let drag: { x: number; y: number } | null = null; // a finger's drag, -1..1, while it is down
	let tilt: { x: number; y: number; lr: number; fb: number; at: number } | null = null;
	let looked = false;
	const batch = new Batch();
	let gpu: Gpu | null = null;
	// Stepped by a script, the film has its own clock (seconds) and what waits does so on it, not on the page's timers.
	let filmT = 0;
	const waiting: { at: number; run(): void }[] = [];
	const later = (run: () => void, seconds: number) => {
		if (render) waiting.push({ at: filmT + seconds, run });
		else setTimeout(run, seconds * 1000);
	};

	const env = (layer: HTMLElement, c: FilmChapter): Env => ({
		layer,
		nums: c.nums,
		texts: c.texts,
		beats: c.beats,
		cue: (name, strength, at?: Vec3) => score?.cue(name, strength, at && [at[0] * AUDIO, at[1] * AUDIO, at[2] * AUDIO]),
		interact: (kind) => {
			const i = chapters.indexOf(c);
			if (i !== index || touched.has(kind)) return;
			touched.add(kind);
			hintNow = false;
			answered = performance.now();
			if (!render) opts.track('film_interact', { chapter: i, kind });
		},
		actions: {
			next: () => next(),
			replay: () => go(0),
			read: () => {
				close();
				opts.read();
			},
			copy: async (text) => {
				try {
					await navigator.clipboard.writeText(text);
					opts.track('film.copy');
					return true;
				} catch {
					return false;
				}
			},
		},
	});

	function make(i: number): Live {
		const c = chapters[i]!;
		const ctor = SCENES[c.scene];
		if (!ctor) throw new Error(`film: no scene "${c.scene}" for chapter "${c.id}"`);
		const layer = el('div', 'film-layer', labels);
		layer.style.opacity = '0';
		// The next place's land bakes while this one plays.
		const land = chapters.slice(i + 1).map((n) => LAND_OF[n.scene]).find((t) => t);
		if (land) gpu?.prepare(land);
		return { index: i, scene: ctor(env(layer, c)), layer, s: 0, cam: null };
	}

	/** The new place takes the screen (at once: the cut blends the place before's last frame into it). */
	function swap(live: Live) {
		cur?.layer.remove();
		cur = live;
		hint.classList.remove('on');
		hint.textContent = live.scene.hint ?? '';
		root.classList.toggle('film-owns', !!live.scene.ownsCaption);
		cap.dataset.side = live.scene.words ?? 'low';
	}

	function go(i: number) {
		if (i < 0 || i >= chapters.length || !gpu) return;
		const live = make(i);
		const old = cur;
		const first = !old;
		const backward = !!old && i < index;
		const enter = live.scene.enter ?? null;
		// The cut: the new place's clock runs from -flightLen and it lands at 0. Going back, or with less motion, it is a
		// quick dissolve; the very first chapter has nothing to cut from (stepped by a script, it lands on time).
		flightLen = render ? (first ? RENDER_FIRST : RENDER_LAND) : first ? 0 : still ? FADE : backward ? BACK : (enter?.seconds ?? FLIGHT);
		const at = old?.cam && old.scene.out?.(old.s);
		const from: [number, number] = at && old.cam ? Gpu.screen(old.cam, Math.max(1, canvas.clientWidth), Math.max(1, canvas.clientHeight), at) : [0.5, 0.5];
		cut = old && gpu.hold() ? { how: still || backward ? null : enter, from } : null;
		swap(live);
		live.s = -flightLen;
		flight = flightLen > 0 ? 0 : 1;
		if (cut?.how?.kind === 'match') score?.cue('launch', 0.5);
		index = i;
		ct = 0;
		settled = false;
		touched.clear();
		hintNow = !render && !!live.scene.hint && !hinted.has(i);
		if (hintNow) hinted.add(i);
		beatKey = '-';
		root.classList.remove('film-settled');
		if (flightLen > 0) score?.flight(flightLen);
		score?.chapter(i, chapters.length);
		const c = chapters[i]!;
		cueT.textContent = c.texts.go ?? 'Continue';
		num.textContent = `${String(i + 1).padStart(2, '0')} / ${chapters.length}`;
		name.textContent = c.title;
		root.classList.toggle('film-first', i === 0);
		root.classList.toggle('film-last', i === chapters.length - 1);
		opts.track('film.chapter', { index: i, id: c.id });
		if (i === chapters.length - 1) opts.track('film.end', { seconds: Math.round(watched) });
	}
	// Stepping on during a cut finishes it: the place lands at once.
	const next = () => (flight < 1 && !render && cur ? ((cur.s = Math.max(cur.s, 0)), (flight = 1)) : index < chapters.length - 1 ? go(index + 1) : undefined);
	const back = () => (index === 0 ? go(0) : go(index - 1));

	// The camera's matrices this frame, for labels and picking.
	let vp: Mat4 = new Float32Array(16);
	let inv: Mat4 = new Float32Array(16);
	let W = 1;
	let H = 1;
	const project = (x: number, y: number, z: number): [number, number, boolean] => {
		const m = vp;
		const cx = m[0]! * x + m[4]! * y + m[8]! * z + m[12]!;
		const cy = m[1]! * x + m[5]! * y + m[9]! * z + m[13]!;
		const cw = m[3]! * x + m[7]! * y + m[11]! * z + m[15]!;
		if (cw <= 0.01) return [0, 0, false];
		return [((cx / cw) * 0.5 + 0.5) * W, (0.5 - (cy / cw) * 0.5) * H, true];
	};
	const unproject = (px: number, py: number, z: number): Vec3 => {
		const nx = (px / W) * 2 - 1;
		const ny = 1 - (py / H) * 2;
		const m = inv;
		const x = m[0]! * nx + m[4]! * ny + m[8]! * z + m[12]!;
		const y = m[1]! * nx + m[5]! * ny + m[9]! * z + m[13]!;
		const zz = m[2]! * nx + m[6]! * ny + m[10]! * z + m[14]!;
		const w = m[3]! * nx + m[7]! * ny + m[11]! * z + m[15]!;
		return [x / w, y / w, zz / w];
	};
	const hit = (px: number, py: number, planeY: number): [number, number] | null => {
		const a = unproject(px, py, 0);
		const b = unproject(px, py, 1);
		const dy = b[1] - a[1];
		if (Math.abs(dy) < 1e-9) return null;
		const t = (planeY - a[1]) / dy;
		if (t < 0) return null;
		return [lerp(a[0], b[0], t), lerp(a[2], b[2], t)];
	};

	/** The pointer for scenes (`SceneCtx.pointer`): its place on the picture and its ray from the camera, in the world. */
	const pointerAt = (live: Live, px: number, py: number): Pointer => {
		if (!live.cam) return NO_POINTER;
		const a = unproject(px, py, 0);
		const b = unproject(px, py, 1);
		const d: Vec3 = [b[0] - a[0], b[1] - a[1], b[2] - a[2]];
		const l = Math.hypot(d[0], d[1], d[2]);
		if (!(l > 0)) return NO_POINTER;
		return { ndc: [(px / W) * 2 - 1, 1 - (py / H) * 2], ray: { origin: live.cam.eye, dir: [d[0] / l, d[1] / l, d[2] / l] }, down: down !== null, active: ptr.inside };
	};

	const ctxOf = (live: Live, dt: number, px?: number, py?: number): SceneCtx => ({
		s: live.s,
		dt,
		w: W,
		h: H,
		aspect: W / H,
		portrait: W / H < 0.9,
		b: batch,
		ptr,
		pointer: pointerAt(live, px ?? ptr.x, py ?? ptr.y),
		hit: (y) => hit(px ?? ptr.x, py ?? ptr.y, y),
		project,
	});

	/** Where the reader's pointer asks the view to turn, -1..1 each way, and by what; the centre when nothing asks. */
	const steer = (now: number): [number, number, string] => {
		if (drag) return [drag.x, drag.y, 'touch'];
		if (mouse.over && now - mouse.at < LOOK_IDLE) return [clamp((mouse.x / W) * 2 - 1, -1, 1), clamp(1 - (mouse.y / H) * 2, -1, 1), 'mouse'];
		if (tilt && now - tilt.at < 1000) return [tilt.x, tilt.y, 'tilt'];
		return [0, 0, ''];
	};

	let last = performance.now();
	function tick(now: number) {
		if (!alive) return;
		raf = requestAnimationFrame(tick);
		if (!gpu || !cur) return;
		if (gpu.lost) {
			fail('The graphics device was lost. Reload the page to watch again.');
			return;
		}
		const ms = now - last;
		const dt = paused ? 0 : Math.min(0.05, ms / 1000);
		last = now;
		gpu.adapt(ms);
		step(dt, now, true);
	}

	/**
	 * One frame: the film's clocks move `dt` seconds and, with `draw`, the picture is drawn. `now` is the clock in ms
	 * the picture's own motion runs on (clouds, water): the page's, or the film's when a script steps it. `sub` is the
	 * renderer's: one of several sub-frames averaged into one picture (offline quality only).
	 */
	function step(dt: number, now: number, draw: boolean, sub?: { index: number; count: number }) {
		if (!gpu || !cur) return;
		W = Math.max(1, canvas.clientWidth);
		H = Math.max(1, canvas.clientHeight);

		// Clocks: the cut, under which the place's own clock already runs (it lands at 0), then the captions'.
		if (flight < 1) {
			flight = Math.min(1, flight + dt / flightLen);
			if (flight >= 1 && cut?.how?.kind === 'match') score?.cue('arrive', 0.5);
		}
		const c = chapters[index]!;
		const landed = flight >= 1;
		cur.s += dt;
		if (landed) {
			watched += dt;
			if (!settled) ct += dt;
		}
		const lastBeat = c.beats[c.beats.length - 1];
		if (landed && !settled && ct >= (lastBeat ? Math.min(c.seconds, lastBeat.to) : c.seconds) - 0.2) {
			settled = true;
			root.classList.add('film-settled');
			score?.settle();
		}

		// Camera: the place's own; under a cut it settles out of a wider lens (a push in as it lands). Through a match the
		// lens starts twice as wide: the new place goes on zooming in where the old one's zoom into its light left off,
		// with the whole picture drawn (a zoomed-out frame would show its edges).
		let cam = cur.scene.camera(ctxOf(cur, dt));
		if (flight < 1 && cut && !still) {
			const wide = cut.how?.kind === 'match' ? 1 + 1.1 * (1 - smooth(0, 1, flight)) : 1 + 0.12 * (1 - smooth(0, 1, flight)) ** 2;
			cam = { ...cam, fov: 2 * Math.atan(Math.tan(cam.fov / 2) * wide) };
		}
		if (!still) {
			// The reader's look, on top of the place's camera and of the flight; the sound below hears the turned view.
			const [tx, ty, by] = steer(now);
			look.step(tx, ty, dt);
			cam = look.apply(cam);
			if (!looked && by && Math.hypot(look.x, look.y) > 0.3) {
				looked = true;
				opts.track('film_look', { by, index });
			}
		}
		cur.cam = cam;
		score?.camera([cam.eye[0] * AUDIO, cam.eye[1] * AUDIO, cam.eye[2] * AUDIO], [cam.at[0] * AUDIO, cam.at[1] * AUDIO, cam.at[2] * AUDIO], dt);
		const view = Gpu.view(cam, W, H);
		vp = view.viewProj;
		inv = view.inv;

		// The place.
		batch.reset();
		const world = cur.scene.frame(ctxOf(cur, dt));
		if (!still) lensDust(batch, cam, world, now / 1000, W / H);
		cur.layer.style.opacity = smooth(0.7, 1, flight).toFixed(3);
		const how = cut?.how ?? null;
		const to: [number, number] = how?.kind === 'match' ? Gpu.screen(cam, W, H, how.at(cur.s)) : [0.5, 0.5];
		const blend = flight < 1 && cut ? blendOf(how, flight, cut.from, to) : null;
		if (draw) gpu.draw(W, H, now / 1000, cam, world, batch, blend, still, sub);

		// Captions and the scene's hint.
		const owns = !!cur.scene.ownsCaption;
		const beat = !landed || owns ? undefined : settled ? lastBeat : c.beats.find((b) => ct >= b.from && ct < b.to);
		const key = beat ? `${index}:${beat.from}` : '';
		if (key !== beatKey) {
			beatKey = key;
			for (const old of cap.querySelectorAll('.film-line:not(.out)')) {
				old.classList.add('out');
				later(() => old.remove(), 0.5);
			}
			if (beat) el('div', beat.card ? 'film-line film-card' : 'film-line', cap, captionHtml(beat.text));
		}
		hint.classList.toggle('on', hintNow && landed && ct > 1.6 && ct < 9);
		// The reticle: a fine pointer over a place that answers it.
		const aim = !render && !still && !mobile && mouse.over && ptr.inside && landed && !!cur.scene.hint && now - lastMove < 2600;
		reticle.classList.toggle('on', aim);
		reticle.classList.toggle('hot', aim && performance.now() - answered < 600);
		if (aim) reticle.style.transform = `translate(${ptr.x.toFixed(1)}px, ${ptr.y.toFixed(1)}px)`;
		root.classList.toggle('film-idle', !render && now - lastMove > 2600);
	}

	function fail(text: string) {
		msg.hidden = false;
		msg.innerHTML = `<p>${esc(text)}</p>${opts.video ? '<button type="button" class="fl-btn fl-btn-solid" data-do="video">Watch it as a video</button> ' : ''}<button type="button" class="fl-btn${opts.video ? '' : ' fl-btn-solid'}" data-do="read">Read the page instead</button>`;
		for (const b of msg.querySelectorAll<HTMLButtonElement>('button'))
			b.addEventListener('click', () => {
				close();
				if (b.dataset.do === 'video') opts.video?.();
				else opts.read();
			});
		root.classList.add('film-failed');
		cancelAnimationFrame(raf);
		score?.close();
		opts.track('film.fail', { why: text.slice(0, 60) });
	}

	// Input.
	let down: { x: number; y: number } | null = null;
	const local = (e: PointerEvent) => {
		const r = canvas.getBoundingClientRect();
		return [e.clientX - r.left, e.clientY - r.top] as const;
	};
	const onUi = (t: EventTarget | null) => t instanceof Element && t.closest('.film-top, .film-go, .film-back, .fl-ui, .fl-race, .fl-end, .film-msg') !== null;
	root.addEventListener('pointermove', (e) => {
		lastMove = performance.now();
		const [x, y] = local(e);
		ptr.x = x;
		ptr.y = y;
		ptr.inside = !onUi(e.target);
		if (e.pointerType !== 'touch') {
			// A mouse turns the view toward where it is, over the buttons too.
			mouse.x = x;
			mouse.y = y;
			mouse.over = true;
			mouse.at = lastMove;
		} else if (down && (drag || Math.hypot(x - down.x, y - down.y) > 12)) {
			// A finger drags the view: the picture follows it, as far as the look goes.
			const full = Math.min(W, H) * LOOK_DRAG;
			drag = { x: clamp((down.x - x) / full, -1, 1), y: clamp((y - down.y) / full, -1, 1) };
		}
	});
	root.addEventListener('pointerleave', () => {
		ptr.inside = false;
		mouse.over = false;
	});
	root.addEventListener('pointercancel', () => {
		down = null;
		drag = null;
		ptr.inside = false;
	});
	root.addEventListener('pointerdown', (e) => {
		lastMove = performance.now();
		if (onUi(e.target) || e.button !== 0) return;
		const [x, y] = local(e);
		down = { x, y };
		ptr.x = x;
		ptr.y = y;
		ptr.inside = true;
	});
	root.addEventListener('pointerup', (e) => {
		const d = down;
		const dragged = drag !== null;
		down = null;
		drag = null;
		if (e.pointerType !== 'mouse') ptr.inside = false;
		if (!d || onUi(e.target)) return;
		const [x, y] = local(e);
		// A drag looked around: it is not a tap, wherever it ended.
		if (dragged || Math.hypot(x - d.x, y - d.y) > 12) return;
		if (cur && flight >= 1 && cur.scene.tap?.(ctxOf(cur, 0, x, y), x, y)) {
			opts.track('film.tap', { index });
			return;
		}
		if (x < W * 0.2) back();
		else next();
	});
	const onKey = (e: KeyboardEvent) => {
		if (e.key === 'Escape') {
			if (!document.fullscreenElement) close();
		} else if (e.key === 'ArrowRight' || e.key === 'PageDown' || (e.key === ' ' && !(e.target instanceof HTMLButtonElement)) || (e.key === 'Enter' && !(e.target instanceof HTMLButtonElement || e.target instanceof HTMLAnchorElement))) next();
		else if (e.key === 'ArrowLeft' || e.key === 'PageUp') back();
		else if ((e.key === 'm' || e.key === 'M') && score && !e.metaKey && !e.ctrlKey && !e.altKey) toggleMute();
		else if (e.key === 'f' && root.requestFullscreen) (document.fullscreenElement ? document.exitFullscreen() : root.requestFullscreen()).catch(() => {});
		else if (e.key === 'Tab') {
			const focusables = [...root.querySelectorAll<HTMLElement>('button, a[href]')].filter((b) => b.offsetParent !== null && getComputedStyle(b).visibility !== 'hidden');
			if (!focusables.length) return;
			const first = focusables[0]!;
			const lastF = focusables[focusables.length - 1]!;
			if (e.shiftKey && document.activeElement === first) {
				e.preventDefault();
				lastF.focus();
			} else if (!e.shiftKey && document.activeElement === lastF) {
				e.preventDefault();
				first.focus();
			}
			return;
		} else return;
		e.preventDefault();
		lastMove = performance.now();
	};
	document.addEventListener('keydown', onKey);
	const onPop = () => {
		if (!location.hash.startsWith('#watch')) {
			pushed = false;
			close();
		}
	};
	window.addEventListener('popstate', onPop);
	const onVis = () => {
		paused = document.hidden;
		last = performance.now();
	};
	document.addEventListener('visibilitychange', onVis);
	// A phone's tilt turns the view where the browser reports it unasked. Where it wants a permission prompt (iOS) no
	// event comes and nothing is asked for. The pose the phone has been held in for a few seconds is the centre.
	const onTilt = (e: DeviceOrientationEvent) => {
		if (e.beta === null || e.gamma === null) return;
		const turn = screen.orientation?.angle ?? 0;
		// Portrait: gamma leans left and right, beta forward and back. On its side the two change places.
		const [lr, fb] = turn === 90 ? [e.beta, -e.gamma] : turn === 270 ? [-e.beta, e.gamma] : turn === 180 ? [-e.gamma, -e.beta] : [e.gamma, e.beta];
		const at = performance.now();
		if (!tilt || at - tilt.at > 1000) tilt = { x: 0, y: 0, lr, fb, at };
		const k = 1 - Math.exp(-(at - tilt.at) / 3000);
		tilt.lr += (lr - tilt.lr) * k;
		tilt.fb += (fb - tilt.fb) * k;
		tilt.at = at;
		tilt.x = clamp((lr - tilt.lr) / LOOK_TILT, -1, 1);
		tilt.y = clamp((tilt.fb - fb) / LOOK_TILT, -1, 1);
	};
	if (mobile && !still) window.addEventListener('deviceorientation', onTilt);
	closeBtn.addEventListener('click', () => close());

	function close() {
		if (!alive) return;
		alive = false;
		opened = null;
		cancelAnimationFrame(raf);
		score?.close();
		document.removeEventListener('keydown', onKey);
		document.removeEventListener('visibilitychange', onVis);
		window.removeEventListener('deviceorientation', onTilt);
		window.removeEventListener('popstate', onPop);
		if (document.fullscreenElement === root) document.exitFullscreen().catch(() => {});
		opts.track('film.close', { index, seconds: Math.round(watched) });
		root.classList.add('film-leaving');
		document.documentElement.classList.remove('film-open');
		setTimeout(() => {
			root.remove();
			gpu?.destroy();
		}, 260);
		if (pushed) history.back();
		else if (location.hash.startsWith('#watch')) history.replaceState(history.state, '', location.pathname + location.search);
		before?.focus({ preventScroll: true });
		opts.onClose?.();
	}
	opened = { close };

	opts.track('film.play');
	num.textContent = `01 / ${chapters.length}`;
	name.textContent = chapters[0]!.title;
	requestAnimationFrame(() => root.classList.add('film-in'));
	const made = handed ? handed.gpu : await Gpu.create(canvas, mobile);
	if (!alive) {
		if (typeof made !== 'string') made.destroy();
		return;
	}
	if (typeof made === 'string') {
		fail(made);
		return;
	}
	gpu = made;
	if (handed) {
		// The preview's place is on screen already: the opening cuts out of it into the first chapter.
		labels.append(handed.live.layer);
		cur = handed.live;
	}
	if (render) {
		// A script steps the film (scripts/film-render.ts): nothing moves until `window.__film.seek` says where to be.
		const g = made;
		const mode = render;
		g.setQuality('offline', { scale: mode.scale });
		root.classList.add('film-render', 'film-in');
		root.classList.toggle('film-bare', !mode.ui);
		root.classList.toggle('film-nocap', !mode.captions);
		const plan = renderPlan(chapters);
		let started = false;
		// The page's own animations (caption words popping in, fades) run on the film's clock, from when each began.
		const born = new WeakMap<Animation, number>();
		const pin = () => {
			for (const a of root.getAnimations({ subtree: true })) {
				let b = born.get(a);
				if (b === undefined) {
					b = filmT;
					born.set(a, b);
					a.pause();
				}
				a.currentTime = (filmT - b) * 1000;
			}
		};
		const advance = (d: number, draw: boolean, sub?: { index: number; count: number }) => {
			const next = plan[index + 1];
			if (next && filmT >= next.go - 1e-6) {
				// The cut blends from the place's frame at this moment: draw it first (the frames before may have gone undrawn).
				step(0, filmT * 1000, true);
				go(index + 1);
			}
			filmT += d;
			step(d, filmT * 1000, draw, sub);
			for (let i = waiting.length - 1; i >= 0; i--) if (waiting[i]!.at <= filmT + 1e-6) waiting.splice(i, 1)[0]!.run();
			pin();
		};
		/** Begins again so that chapter `c` can be reached: at the film's start, or with the chapter before it landing. */
		const restart = (c: number) => {
			cur?.layer.remove();
			cur = null;
			cap.replaceChildren();
			waiting.length = 0;
			const from = Math.max(0, c - 1);
			filmT = plan[from]!.land - RENDER_FIRST;
			started = true;
			go(from);
		};
		const film: FilmRender = {
			fps: mode.fps,
			plan,
			async seek(c, seconds) {
				const at = plan[c];
				if (!at || !(seconds >= 0)) throw new Error(`film: seek(${c}, ${seconds}) is outside the film`);
				if (g.lost) throw new Error('film: the graphics device was lost');
				const target = at.go + seconds;
				// Go on from where the film is when that is at or before the frame, in this chapter or the one before.
				if (!started || target < filmT - 1e-6 || index > c || c - index > 1) restart(c);
				const frame = 1 / mode.fps;
				const n = mode.sub;
				// The shutter is open for the last part of the frame: the sub-frames are spread over it.
				const open = n > 1 ? Math.min(mode.shutter * frame, Math.max(0, target - filmT)) : 0;
				while (filmT < target - open - (n > 1 ? 1e-6 : frame + 1e-6)) advance(Math.min(frame, target - open - filmT), false);
				if (n > 1) for (let k = 0; k < n; k++) advance(k === n - 1 ? Math.max(0, target - filmT) : open / n, true, { index: k, count: n });
				else advance(Math.max(0, target - filmT), true);
				await g.done();
				await new Promise<void>((done) => requestAnimationFrame(() => requestAnimationFrame(() => done())));
			},
		};
		(window as unknown as { __film?: FilmRender }).__film = film;
		return;
	}
	// Start the opening on the first drawn frame, not while the device was starting.
	go(Math.max(0, Math.min(chapters.length - 1, opts.start ?? 0)));
	last = performance.now();
	if (opts.control) {
		const g = made;
		opts.control({
			gpu: g,
			async frame(i, seconds, o = {}) {
				if (i !== index || !cur) go(i);
				flight = 1;
				const live = cur!;
				live.layer.style.opacity = '1';
				W = Math.max(1, canvas.clientWidth);
				H = Math.max(1, canvas.clientHeight);
				const n = Math.max(1, Math.floor(o.subframes ?? 1));
				const shutter = o.shutter ?? 0;
				const start = chapters.slice(0, i).reduce((a, c) => a + c.seconds, 0);
				for (let k = 0; k < n; k++) {
					live.s = seconds - shutter * (1 - (k + 0.5) / n);
					const dt = n > 1 ? shutter / n : 1 / 60;
					const cam = live.scene.camera(ctxOf(live, dt));
					live.cam = cam;
					const view = Gpu.view(cam, W, H);
					vp = view.viewProj;
					inv = view.inv;
					batch.reset();
					const world = live.scene.frame(ctxOf(live, dt));
					g.draw(W, H, start + live.s, cam, world, batch, null, false, { index: k, count: n });
				}
				await g.done();
			},
		});
		return;
	}
	raf = requestAnimationFrame(tick);
}

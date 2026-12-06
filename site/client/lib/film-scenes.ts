/**
 * The film's eight places (content/film.flecs names one per chapter): each scene says where the camera is, what the
 * world around it is (its land, sky, weather and grade, a `World` for client/lib/film-gpu.ts) and which luminous
 * objects stand in it this frame, and it lays out the few words that belong in the picture.
 *
 * One art direction across all of them: physically based light and atmosphere, painted with a film grade; land and
 * water carry the light, and every object the story points at is made of light (the comet, the spire, the dome's
 * glass, the devices' panels, the lanterns), in one warm colour, `BLAZE`. The colour script follows the argument:
 * dawn's hope, the fork's dimming dusk, the comet's break of light, the spire's clear noon, the storm's night held off,
 * the aurora's wonder, the valley's warm evening, and space.
 *
 * Units are metres. Each scene stands alone at its own origin. Between them the player cuts by its `enter`: the last
 * frame of the place before is blended into the new one (a zoom through one light into the next, a whip, a bend).
 */
import type { Batch, Blend, Camera, Rgb, Terrain, Vec3, World } from './film-gpu';
import { LOOK, mixGrade } from './film/grade';
import { calmFloor, ride, swell } from './film/waves';

export type SceneCtx = {
	/** Scene seconds (stops while paused) and frame seconds. */
	s: number;
	dt: number;
	w: number;
	h: number;
	aspect: number;
	portrait: boolean;
	b: Batch;
	ptr: { x: number; y: number; inside: boolean };
	/**
	 * The pointer in the world, set by the player every frame (client/lib/film-player.ts): `ndc` is its place on the
	 * picture (x right, y up, -1..1), `ray` goes from the camera through it (metres, `dir` of length 1), `down` is a
	 * held press on the picture, `active` is false when it is away, over a button or (on touch) lifted. In `camera()`
	 * the ray is the last frame's; in `frame()` and `tap()` it is this frame's, steered camera included.
	 */
	pointer?: { ndc: [number, number]; ray: { origin: Vec3; dir: Vec3 }; down: boolean; active: boolean };
	/** Where the pointer's ray meets the plane at height y (x, z). */
	hit(y: number): [number, number] | null;
	/** A world point on screen, in CSS px, and whether it is in front of the camera. */
	project(x: number, y: number, z: number): [number, number, boolean];
};

export type Scene = {
	camera(c: SceneCtx): Camera;
	/** Draws the frame's objects into `c.b` and returns the world they stand in. */
	frame(c: SceneCtx): World;
	/** A tap at CSS (x, y): true when the scene used it (the chapter then holds). */
	tap?(c: SceneCtx, x: number, y: number): boolean;
	hint?: string;
	/** Where the chapter's words sit: in the frame's empty space on that side, or low (the default). */
	words?: 'low' | 'left' | 'right' | 'upper-left' | 'upper-right';
	/** The scene shows the chapter's caption itself (the end card). */
	ownsCaption?: boolean;
	/** The subject the cut to the next chapter leaves on (the light its `enter` matches), at scene time s. */
	out?(s: number): Vec3;
	/** How this place is entered from the one before; a dissolve when unset. */
	enter?: Enter;
};

/**
 * How a chapter is entered. The player keeps the last frame of the place before and blends it into the new one,
 * whose clock runs from -seconds to 0 under the cut (it lands at 0): `match` dives into the light the place before
 * left on (its `out`) and comes out of this one's `at`, so one light becomes the other; `whip` turns the camera fast
 * along `dir` (screen, y down); `bend` swings the picture about the light the place before left on by `angle`
 * radians. `seconds` is the cut's length when the reader steps, 1.2 to 2.2 (a rendered film's is fixed).
 */
export type Enter =
	| { kind: 'match'; at(s: number): Vec3; seconds: number }
	| { kind: 'whip'; dir: [number, number]; seconds: number }
	| { kind: 'bend'; angle: number; seconds: number };

/** The cut into a place `p` (0..1) of the way through; `from` and `to` are its two lights on screen (0..1, y down). */
export function blendOf(how: Enter | null, p: number, from: [number, number], to: [number, number]): Blend {
	if (!how) return { kind: 'dissolve', p };
	if (how.kind === 'match') return { kind: 'match', p, from, to };
	if (how.kind === 'whip') return { kind: 'whip', p, dir: how.dir };
	return { kind: 'bend', p, pivot: from, angle: how.angle };
}

export type Env = {
	layer: HTMLElement;
	nums: Record<string, number>;
	texts: Record<string, string>;
	beats: { text: string; from: number; to: number }[];
	/** `next` goes on to the next chapter, as the reader's continue does. */
	actions: { next(): void; replay(): void; read(): void; copy(text: string): Promise<boolean> };
	/** A sound for a moment in the scene: `strength` 0..1, `at` the source's world position (metres). */
	cue(name: Cue, strength?: number, at?: Vec3): void;
	/**
	 * The reader did something the place answers (sheltered the lantern, fed the beam): `kind` names it. The player
	 * counts each kind once per visit to the chapter (`film_interact`), puts the hint away and lights the reticle.
	 */
	interact(kind: string): void;
};

/**
 * The sounds a scene can ask for (client/lib/film-audio.ts plays them). Story: thunder (rolling, strength above 0.6 is
 * closer), lightning (a crack, then close thunder), launch (the comet's whoosh), arrive (the comet's bloom), ignite (a
 * device or lantern waking). Movement: clack, rumble, servo, spark, thud, swish.
 */
export type Cue =
	| 'impact'
	| 'whoosh'
	| 'tick'
	| 'chime'
	| 'success'
	| 'error'
	| 'rise'
	| 'pulse'
	| 'shimmer'
	| 'clack'
	| 'rumble'
	| 'servo'
	| 'spark'
	| 'thud'
	| 'swish'
	| 'thunder'
	| 'lightning'
	| 'launch'
	| 'arrive'
	| 'ignite'
	| 'key';

/**
 * When each key of `hello, world` is struck, in seconds from the first, slightly uneven like a hand on a keyboard. The
 * score (client/lib/film-audio.ts) renders its own keystrokes from the same offsets, so a scene types with `keysAt`.
 */
const KEYS = [0, 0.09, 0.21, 0.29, 0.4, 0.55, 0.66, 0.79, 0.86, 0.95, 1.07, 1.2] as const;
/** The time of each keystroke when the typing fills the window `from` to `to`. */
function keysAt(from: number, to: number): number[] {
	return KEYS.map((k) => from + (k / KEYS[KEYS.length - 1]) * (to - from));
}
/** How many of `times` have come by `s`. */
function typedBy(times: number[], s: number): number {
	let n = 0;
	while (n < times.length && times[n]! <= s) n++;
	return n;
}
/** Whether a cursor that blinks on the score's ticks (seconds into the chapter) is lit at `s`: on for half a second after each. */
function blinkOn(ticks: readonly number[], s: number): boolean {
	return ticks.some((t) => s >= t && s < t + 0.5);
}

// ---------------------------------------------------------------------------------------------------------------
// Easing

const clamp = (x: number, a = 0, b = 1) => (x < a ? a : x > b ? b : x);
const lerp = (a: number, b: number, t: number) => a + (b - a) * t;
const smooth = (a: number, b: number, x: number) => {
	const t = clamp((x - a) / (b - a));
	return t * t * (3 - 2 * t);
};
const outCubic = (t: number) => 1 - (1 - clamp(t)) ** 3;
const outExpo = (t: number) => (t >= 1 ? 1 : 1 - 2 ** (-10 * clamp(t)));
/** A damped spring's step response from 0 to 1 with overshoot. */
function spring(t: number, w = 9, z = 0.55): number {
	if (t <= 0) return 0;
	const wd = w * Math.sqrt(1 - z * z);
	return 1 - Math.exp(-z * w * t) * (Math.cos(wd * t) + ((z * w) / wd) * Math.sin(wd * t));
}
const lerp3 = (a: Vec3, b: Vec3, t: number): Vec3 => [lerp(a[0], b[0], t), lerp(a[1], b[1], t), lerp(a[2], b[2], t)];
const norm3 = (a: Vec3): Vec3 => {
	const l = Math.hypot(a[0], a[1], a[2]) || 1;
	return [a[0] / l, a[1] / l, a[2] / l];
};
const len3 = (a: Vec3, b: Vec3) => Math.hypot(a[0] - b[0], a[1] - b[1], a[2] - b[2]);
const mixc = (a: Rgb, b: Rgb, t: number): Rgb => [lerp(a[0], b[0], t), lerp(a[1], b[1], t), lerp(a[2], b[2], t)];
const DEG = Math.PI / 180;
/** Toward the sun: `az` degrees clockwise from straight ahead (-z), `el` degrees above the horizon. */
const sunAt = (az: number, el: number): Vec3 => [Math.sin(az * DEG) * Math.cos(el * DEG), Math.sin(el * DEG), -Math.cos(az * DEG) * Math.cos(el * DEG)];

function rng(seed: number) {
	let s = seed >>> 0 || 1;
	return () => {
		s ^= s << 13;
		s ^= s >>> 17;
		s ^= s << 5;
		return (s >>> 0) / 4294967296;
	};
}

/** The colour of the film's one light: the comet, the devices, the lanterns. */
const BLAZE: Rgb = [1, 0.56, 0.22];
const WARM: Rgb = [1, 0.8, 0.58];
const COOL: Rgb = [0.55, 0.68, 1];
/** A device's lit parts, against a moonlit night. */
const DEV: Rgb = [0.06, 0.034, 0.013];
/** The spark's heart: the same fire, hot enough to be nearly white. */
const HOT: Rgb = [1, 0.84, 0.62];

/**
 * The spark: the film's one figure, a small warm living light (the code an AI writes), on screen in every chapter.
 * Its heart is near white, its body blaze; it breathes and flickers like a flame, trails embers along `past` (where it
 * was, newest first) and lights what is near it. `size` scales it (1 is about a metre across, a figure against the
 * land), `amt` its life (1 alive, more when it flares, 0 out).
 */
function spark(b: Batch, p: Vec3, s: number, amt: number, size = 1, past: Vec3[] = []) {
	if (amt <= 0.001) return;
	const breath = 0.86 + 0.08 * Math.sin(s * 2.1) + 0.04 * Math.sin(s * 17.3) + 0.03 * Math.sin(s * 41.7 + 1.3);
	const a = amt * breath;
	// One living light (Batch.orb): a white-hot cusp of a core in a fire-coloured body and halo, restless as a flame.
	b.orb(p, 0.6 * size, BLAZE, 3.2 * a, 1, 0.65, 1);
	let prev = p;
	for (let i = 0; i < past.length; i++) {
		const q = past[i]!;
		const f0 = 1 - i / past.length;
		const f1 = 1 - (i + 1) / past.length;
		// The trail: a hair of light in a faint sheath, thinning as it fades.
		b.seg(prev, q, 0.28 * size * (0.4 + 0.6 * f0), BLAZE, 1.8 * a * f0 * f0, 1.8 * a * f1 * f1, i > 0, i < past.length - 1, true);
		prev = q;
	}
	b.light(p, BLAZE, 60 * a * size * size, 1.2 * size);
}

/** Where `at` was over the last `n` steps of `dt` seconds, newest first: the spark's trail. */
function trail(at: (s: number) => Vec3, s: number, n = 6, dt = 0.045): Vec3[] {
	const out: Vec3[] = [];
	for (let i = 1; i <= n; i++) out.push(at(s - i * dt));
	return out;
}

// ---------------------------------------------------------------------------------------------------------------
// Cameras: keyframed paths (Catmull-Rom, at rest at both ends), framed for portrait screens, alive when resting.

type Key = { t: number; eye: Vec3; at: Vec3; fov: number };
const K = (t: number, eye: Vec3, at: Vec3, fov: number): Key => ({ t, eye, at, fov: fov * DEG });

function crv(p0: number, p1: number, p2: number, p3: number, t: number) {
	const t2 = t * t;
	const t3 = t2 * t;
	return 0.5 * (2 * p1 + (-p0 + p2) * t + (2 * p0 - 5 * p1 + 4 * p2 - p3) * t2 + (-p0 + 3 * p1 - 3 * p2 + p3) * t3);
}

function path(keys: Key[], s: number): { eye: Vec3; at: Vec3; fov: number } {
	const n = keys.length;
	const first = keys[0]!;
	const last = keys[n - 1]!;
	if (n === 1 || s <= first.t) return first;
	if (s >= last.t) return last;
	let i = 0;
	while (i < n - 2 && s >= keys[i + 1]!.t) i++;
	const k1 = keys[i]!;
	const k2 = keys[i + 1]!;
	const k0 = i > 0 ? keys[i - 1]! : k2;
	const k3 = i + 2 < n ? keys[i + 2]! : k1;
	const t = (s - k1.t) / (k2.t - k1.t);
	const v = (f: (k: Key) => number) => crv(f(k0), f(k1), f(k2), f(k3), t);
	return {
		eye: [v((k) => k.eye[0]), v((k) => k.eye[1]), v((k) => k.eye[2])],
		at: [v((k) => k.at[0]), v((k) => k.at[1]), v((k) => k.at[2])],
		fov: v((k) => k.fov),
	};
}

/**
 * The camera for this screen: the vertical field of view widens on narrow screens (keeping most of the width), and
 * when `span` metres across `at` must fit, the eye backs away along its line until they do.
 */
function frame(c: SceneCtx, p: { eye: Vec3; at: Vec3; fov: number }, span = 0, alive = 0.004): Camera {
	let fov = p.fov;
	if (c.aspect < 1.6) fov = Math.min(80 * DEG, 2 * Math.atan(Math.tan(fov / 2) * (1.6 / c.aspect) ** 0.62));
	let eye = p.eye;
	const d = len3(eye, p.at);
	if (span > 0) {
		const half = Math.atan(Math.tan(fov / 2) * c.aspect);
		const need = span / 2 / Math.tan(half);
		if (need > d) eye = lerp3(p.at, eye, need / d);
	}
	// Breath: the held camera drifts a little, as if carried.
	const a = alive * d;
	const s = c.s;
	eye = [eye[0] + Math.sin(s * 0.23) * a, eye[1] + Math.sin(s * 0.31 + 1) * a * 0.5, eye[2] + Math.cos(s * 0.19) * a];
	return { eye, at: p.at, fov };
}

// ---------------------------------------------------------------------------------------------------------------
// Words in the picture: DOM labels pinned to world points or the screen, kept clear of each other and the edges.

type Anchor = 'c' | 'l' | 'r' | 'b' | 't';
type Rect = [number, number, number, number];

class Label {
	readonly el: HTMLElement;
	x = 0;
	y = 0;
	op = 0;
	anchor: Anchor = 'c';
	pin = false;
	private w = 0;
	private h = 0;
	private dirty = true;
	private ox = 0;
	private oy = 0;
	private seen = false;
	private last = '';
	constructor(layer: HTMLElement, cls: string, html = '') {
		this.el = document.createElement('div');
		this.el.className = `fl ${cls}`;
		this.el.innerHTML = html;
		layer.append(this.el);
	}
	at(x: number, y: number, opacity = 1, anchor: Anchor = 'c') {
		this.x = x;
		this.y = y;
		this.op = clamp(opacity);
		this.anchor = anchor;
		return this;
	}
	at3(c: SceneCtx, p: Vec3, opacity = 1, anchor: Anchor = 'b', dy = -10) {
		const [px, py, ok] = c.project(p[0], p[1], p[2]);
		const m = 30;
		const on = ok && px > -m && px < c.w + m && py > -m && py < c.h + m;
		return this.at(px, py + dy, on ? opacity : 0, anchor);
	}
	put(sel: string, t: string) {
		const e = this.el.querySelector<HTMLElement>(sel);
		if (e && e.textContent !== t) {
			e.textContent = t;
			this.dirty = true;
		}
		return this;
	}
	flag(cls: string, on: boolean) {
		if (this.el.classList.contains(cls) !== on) {
			this.el.classList.toggle(cls, on);
			this.dirty = true;
		}
		return this;
	}
	measure() {
		if (this.dirty) {
			this.w = this.el.offsetWidth;
			this.h = this.el.offsetHeight;
			this.dirty = false;
		}
		return [this.w, this.h] as const;
	}
	rect(dx = 0, dy = 0): Rect {
		const a = this.anchor;
		const x0 = this.x + dx - (a === 'l' ? 0 : a === 'r' ? this.w : this.w / 2);
		const y0 = this.y + dy - (a === 't' ? 0 : a === 'b' ? this.h : this.h / 2);
		return [x0, y0, x0 + this.w, y0 + this.h];
	}
	write(dx: number, dy: number) {
		if (!this.seen || this.op <= 0.002) {
			this.ox = dx;
			this.oy = dy;
		} else {
			this.ox = lerp(this.ox, dx, 0.18);
			this.oy = lerp(this.oy, dy, 0.18);
		}
		this.seen = this.op > 0.002;
		const r = this.rect(this.ox, this.oy);
		const key = `${r[0].toFixed(1)}|${r[1].toFixed(1)}|${this.op.toFixed(3)}`;
		if (key === this.last) return;
		this.last = key;
		this.el.style.transform = `translate3d(${r[0].toFixed(1)}px, ${r[1].toFixed(1)}px, 0)`;
		this.el.style.opacity = this.op.toFixed(3);
		this.el.style.visibility = this.op <= 0.002 ? 'hidden' : 'visible';
	}
}

class Ui {
	private list: Label[] = [];
	constructor(readonly layer: HTMLElement) {}
	label(cls: string, html = '') {
		const l = new Label(this.layer, cls, html);
		this.list.push(l);
		return l;
	}
	/** Earlier labels win; a later one that would overlap steps aside vertically and stays inside the safe area. */
	settle(c: SceneCtx) {
		const pad = 14;
		const top = c.portrait ? 64 : 72;
		const bottom = c.h - (c.portrait ? 150 : 130);
		const gap = 8;
		const placed: Rect[] = [];
		for (const l of this.list) {
			if (l.op <= 0.02) {
				l.write(0, 0);
				continue;
			}
			l.measure();
			let dx = 0;
			let dy = 0;
			if (!l.pin) {
				const r = l.rect();
				if (r[0] < pad) dx = pad - r[0];
				else if (r[2] > c.w - pad) dx = c.w - pad - r[2];
				if (r[1] < top) dy = top - r[1];
				else if (r[3] > bottom) dy = bottom - r[3];
				for (let pass = 0; pass < 6; pass++) {
					let moved = false;
					for (const o of placed) {
						const q = l.rect(dx, dy);
						if (q[0] < o[2] + gap && q[2] > o[0] - gap && q[1] < o[3] + gap && q[3] > o[1] - gap) {
							const down = o[3] + gap - q[1];
							const up = q[3] - (o[1] - gap);
							dy += down <= up && q[3] + down <= bottom ? down : -up;
							moved = true;
						}
					}
					if (!moved) break;
				}
			}
			placed.push(l.rect(dx, dy));
			l.write(dx, dy);
		}
	}
}

const esc = (s: string) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');

/** Sound cues: each story cue once as the clock passes its time, re-armed when the clock goes back. */
class Sfx {
	private done = new Set<string>();
	constructor(private env: Env) {}
	at(key: string, s: number, t: number, name: Cue, strength = 1, pos?: Vec3) {
		if (s < t) {
			this.done.delete(key);
			return;
		}
		if (this.done.has(key)) return;
		this.done.add(key);
		if (s - t < 0.5) this.env.cue(name, clamp(strength), pos);
	}
	rearm(prefix: string) {
		for (const k of [...this.done]) if (k.startsWith(prefix)) this.done.delete(k);
	}
}

/** A polyline of points, walked by distance. */
class Line {
	readonly len: number[] = [0];
	constructor(readonly pts: Vec3[]) {
		for (let i = 1; i < pts.length; i++) this.len.push(this.len[i - 1]! + len3(pts[i - 1]!, pts[i]!));
	}
	get total() {
		return this.len[this.len.length - 1]!;
	}
	/** The point at fraction u (0..1) of the length. */
	at(u: number): Vec3 {
		const d = clamp(u) * this.total;
		let i = 0;
		while (i < this.pts.length - 2 && this.len[i + 1]! < d) i++;
		const a = this.len[i]!;
		const b = this.len[i + 1]!;
		return lerp3(this.pts[i]!, this.pts[i + 1]!, b > a ? (d - a) / (b - a) : 0);
	}
}

/** Points along a quadratic-looking arc from a to b, raised by `lift` at its middle. */
function arcPts(a: Vec3, b: Vec3, lift: number, n: number): Vec3[] {
	const out: Vec3[] = [];
	for (let i = 0; i <= n; i++) {
		const u = i / n;
		const p = lerp3(a, b, u);
		out.push([p[0], p[1] + Math.sin(Math.PI * u) * lift, p[2]]);
	}
	return out;
}

/** A ribbon of light along `line` from u0 to u1 in `n` segments, each as bright as `amt(u)`. */
function ribbon(b: Batch, line: Line, u0: number, u1: number, n: number, w: number, col: Rgb, amt: (u: number) => number, thread = false) {
	if (u1 <= u0) return;
	let pp = line.at(u0);
	let pa = amt(u0);
	for (let i = 1; i <= n; i++) {
		const u = lerp(u0, u1, i / n);
		const p = line.at(u);
		const a = amt(u);
		b.seg(pp, p, w, col, pa, a, i > 1, i < n, thread);
		pp = p;
		pa = a;
	}
}

const base = (w: Partial<World> & Pick<World, 'region' | 'sun' | 'exposure'>): World => ({
	terrain: null,
	sunAmt: 1,
	clouds: null,
	water: null,
	...w,
});

// ---------------------------------------------------------------------------------------------------------------
// 1. dawn: black, and a cursor types `hello, world`; beside it, dim, waits the elder light (whoever showed you how).
// The words collapse into the spark (you). On "Someone showed you how." the elder light brightens and the black opens
// into dawn over an endless sea of cloud under towers of cumulonimbus; the two fly out together, the spark looping
// around the elder, until they are two specks under a huge sky with the sun ahead (the cut to the fork matches on it).

/** The elder light's colour: a cooler, steadier gold than the spark's fire. */
const ELDER: Rgb = [1, 0.74, 0.42];

/** The elder light: larger than the spark, steady, slow to breathe. `amt` 1 is its full calm brightness. */
function elder(b: Batch, p: Vec3, s: number, amt: number, size = 1) {
	if (amt <= 0.001) return;
	const a = amt * (0.95 + 0.05 * Math.sin(s * 1.15));
	// One living light (Batch.orb), half again the spark's size, nearly still, its core a paler gold.
	b.orb(p, 0.95 * size, ELDER, 1.6 * a, 0.12, 0.6, 5);
	b.light(p, ELDER, 90 * a * size * size, 1.6 * size);
}

/**
 * How near the reader's pointer is to a world point on the picture: 1 within `inner` of it, 0 beyond `outer` (both as
 * fractions of the picture's short side), 0 when the pointer is away or the point is behind the eye.
 */
function nearPointer(c: SceneCtx, at: Vec3, inner: number, outer: number): number {
	const p = c.pointer;
	if (!p?.active) return 0;
	const [x, y, front] = c.project(...at);
	if (!front) return 0;
	const d = Math.hypot((p.ndc[0] + 1) * 0.5 * c.w - x, (1 - p.ndc[1]) * 0.5 * c.h - y) / Math.min(c.w, c.h);
	return smooth(outer, inner, d);
}

/** Where the spark rests, looking at the camera's right and up (metres): a small creature leaning toward the pointer. */
class Lean {
	x = 0;
	y = 0;
	constructor(private env: Env) {}
	step(c: SceneCtx, reach = 0.5) {
		const p = c.pointer;
		// Drawn well off the centre, the spark has been led: that is the reader playing with it.
		if (p?.active && Math.hypot(p.ndc[0], p.ndc[1]) > 0.35) this.env.interact('follow');
		const k = 1 - Math.exp(-c.dt * 2.6);
		const tx = p?.active ? clamp(p.ndc[0], -1, 1) * reach : 0;
		const ty = p?.active ? clamp(p.ndc[1], -1, 1) * reach * 0.6 : 0;
		this.x += (tx - this.x) * k;
		this.y += (ty - this.y) * k;
	}
}

/** Dawn's typing (1.0 to 2.6 s) and the score's ticks the caret blinks on, in seconds after the chapter lands. */
const KEYS_DAWN = keysAt(1.0, 2.6);
const TICKS_DAWN = [0, 3.0, 4.0, 5.0] as const;

function dawnScene(env: Env): Scene {
	const sfx = new Sfx(env);
	const ui = new Ui(env.layer);
	const hello = env.texts.hello ?? 'hello, world';
	const typed = ui.label('fl-hello', '<span class="hw"><span class="t"></span><span class="k"></span><span class="r"></span></span>');
	const hw = typed.el.querySelector<HTMLElement>('.hw')!;
	const caret = typed.el.querySelector<HTMLElement>('.k')!;
	const lean = new Lean(env);
	const BORN = 3.9;
	const SHOWN = 6.4;
	const GO = 8.6;
	const Y = 2760;
	// Before the flight the two hang in the dark; then the elder flies toward the dawn and the spark plays around it.
	const fly = (s: number) => (s < GO ? 0 : s < GO + 2.4 ? (s - GO) ** 2 / 4.8 : 1.2 + (s - GO - 2.4));
	const E = (s: number): Vec3 => [-0.55 + Math.sin(s * 0.5) * 0.04, Y + 0.45 + Math.sin(s * 1.14) * 0.05, -14 * fly(s)];
	// The spark relative to the elder: born at the words, curious (darts, looks around, comes back), then orbiting.
	const B0: Vec3 = [0.55, -0.45, 0];
	const rel = (s: number): Vec3 => {
		if (s < BORN) return B0;
		const t = s - BORN;
		// A startled hop at birth, then looking around: left, right, a dart toward the elder, back, settle.
		let x = B0[0] + 0.25 * spring(t - 0.9, 10, 0.4) - 0.5 * spring(t - 1.6, 9, 0.45) + 0.25 * spring(t - 2.3, 11, 0.35);
		let y = B0[1] + 0.22 * Math.exp(-(((t - 0.25) / 0.16) ** 2)) + 0.05 * Math.sin(t * 2.6);
		let z = 0;
		// It noticed the elder brighten: it goes to it and back, a little clumsy (overshoots).
		const go = spring(s - SHOWN - 0.2, 7, 0.32) - spring(s - SHOWN - 1.3, 7, 0.4);
		x += (-0.65 - x) * go * 0.7;
		y += (0.3 - y) * go * 0.7;
		// The flight: it circles the elder, wider and quicker when it is happiest.
		const o = smooth(GO - 0.4, GO + 1.0, s);
		if (o > 0) {
			const th = (s - GO) * 3.4 + Math.PI * 0.1;
			const r = 0.9 + 0.25 * Math.sin(s * 1.7);
			const ox = Math.cos(th) * r;
			const oy = Math.sin(th) * r * 0.75 + 0.1 * Math.sin(s * 5.3);
			const oz = Math.sin(th + 1.2) * 0.6;
			x = lerp(x, ox, o);
			y = lerp(y, oy, o);
			z = lerp(z, oz, o);
		}
		return [x, y, z];
	};
	const P = (s: number): Vec3 => {
		const e = E(s);
		const r = rel(s);
		return [e[0] + r[0], e[1] + r[1], e[2] + r[2]];
	};
	let right: Vec3 = [1, 0, 0];
	let up: Vec3 = [0, 1, 0];
	let outNow: Vec3 = [0, 0, 0];
	return {
		hint: 'The spark follows your pointer',
		// From the poster's preview (the same place, later): into the elder hanging in the dark.
		enter: { kind: 'match', at: (s) => E(s), seconds: 1.6 },
		out: () => outNow,
		camera: (c) => {
			const s = c.s;
			const e = E(s);
			const mid: Vec3 = [e[0] + 0.55, e[1] - 0.2, e[2]];
			// Held still while the lights hang in the dark (breathing, one sway in about five and a half seconds),
			// then it follows them out and draws back and up until they are specks under the dawn.
			const k = smooth(GO + 0.3, 12, s);
			const q = k * k * (3 - 2 * k);
			const breath = Math.sin((s * 2 * Math.PI) / 5.6);
			const off: Vec3 = [lerp(0.15, 30, q) + breath * 0.05, lerp(0.35, 34, q) + breath * 0.03, lerp(5.2, 380, q)];
			const eye: Vec3 = [mid[0] + off[0], mid[1] + off[1], mid[2] + off[2]];
			const d0 = norm3([mid[0] - eye[0], mid[1] - eye[1], mid[2] - eye[2]]);
			// A long lens at the end: the far towers stack up behind the two specks, the horizon low in the frame.
			const fov = lerp(36, 30, q) * DEG;
			// The lights sit under the title card (which is set high): aim a little above them.
			const lift = Math.tan(fov / 2) * 0.32;
			const a0 = norm3([d0[0], d0[1] + lift, d0[2]]);
			const sky = sunAt(8, 9);
			const d = norm3(lerp3(a0, sky, q * 0.92));
			const cam = frame(c, { eye, at: [eye[0] + d[0] * 1000, eye[1] + d[1] * 1000, eye[2] + d[2] * 1000], fov }, 0, 0);
			const f = norm3([cam.at[0] - cam.eye[0], cam.at[1] - cam.eye[1], cam.at[2] - cam.eye[2]]);
			right = norm3([-f[2], 0, f[0]]);
			up = [right[1] * f[2] - right[2] * f[1], right[2] * f[0] - right[0] * f[2], right[0] * f[1] - right[1] * f[0]];
			return { ...cam, roll: breath * 0.004 - 0.006 * q };
		},
		frame(c) {
			const { s, b } = c;
			// The cursor types the first program, one key at a time, on the score's keystrokes.
			const n = Math.round((typedBy(KEYS_DAWN, s) / KEYS_DAWN.length) * hello.length);
			for (let i = 0; i < KEYS_DAWN.length; i++) sfx.at(`k${i}`, s, KEYS_DAWN[i]!, 'key', 0.7);
			sfx.at('born', s, BORN, 'ignite', 0.55);
			sfx.at('shown', s, SHOWN, 'rise', 0.6);
			sfx.at('go', s, GO, 'swish', 0.35);
			sfx.at('joy', s, GO + 1.2, 'shimmer', 0.4);
			typed.put('.t', hello.slice(0, n)).put('.r', hello.slice(n));
			const typing = s > 1.0 && s < 2.65;
			// Between keys the caret blinks on the score's tick.
			caret.style.opacity = typing || (s > 2.6 && s < 3.0) || blinkOn(TICKS_DAWN, s) ? '1' : '0';
			// The words glow, then fall in on themselves to one point: the spark.
			const glow = smooth(3.0, 3.5, s);
			const fall = clamp((s - 3.35) / (BORN - 3.35)) ** 2;
			hw.style.transform = `scale(${(1 - fall * 0.985).toFixed(4)}, ${(1 - fall * 0.9).toFixed(4)})`;
			hw.style.textShadow = glow > 0 ? `0 0 ${(4 + 18 * glow).toFixed(1)}px rgba(255,170,90,${(0.9 * glow).toFixed(2)}), 0 0 ${(30 * glow).toFixed(1)}px rgba(255,120,40,${(0.6 * glow).toFixed(2)})` : '';
			hw.style.color = glow > 0 ? `rgb(255, ${Math.round(lerp(237, 214, glow))}, ${Math.round(lerp(226, 170, glow))})` : '';
			const birth = P(Math.min(s, BORN));
			typed.at3(c, birth, s < BORN ? 1 : 0, 'c', 0);
			typed.flag('typing', typing);
			ui.settle(c);
			lean.step(c, s < GO ? 0.35 : 0.8);
			// The eye adapts as the dawn opens; the lights keep their own brightness against it.
			const open = smooth(SHOWN, SHOWN + 3.2, s) ** 1.3;
			const adapt = lerp(0.006, 1, open);
			// In the dark the eye is wide open but the lights are small: they keep their place, not their glare.
			const comp = lerp(0.22, 1, open) / adapt;
			const on = s < BORN ? 0 : spring(s - BORN, 9, 0.38);
			const pop = s < BORN ? 0 : Math.exp(-(s - BORN) * 3);
			// Happy: brighter while it plays around the elder.
			const joy = 1 + 0.35 * smooth(GO, GO + 1, s) * (0.6 + 0.4 * Math.sin(s * 6.8));
			const p0 = P(s);
			const p: Vec3 = [p0[0] + right[0] * lean.x + up[0] * lean.y, p0[1] + right[1] * lean.x + up[1] * lean.y, p0[2] + right[2] * lean.x + up[2] * lean.y];
			spark(b, p, s, on * (1 + 2 * pop) * joy * comp, 0.07 * lerp(0.4, 1, on), s > BORN + 0.3 ? trail(P, s, 4, 0.03) : []);
			const ea = lerp(0.25, 1, spring(s - SHOWN, 6, 0.6));
			elder(b, E(s), s, ea * comp, 0.15);
			const day = smooth(SHOWN, 12, s);
			// Deep night until the elder brightens (even the anvils' tops are dark), then the sun comes up fast.
			const sun = sunAt(8, s < SHOWN ? -14 : lerp(-14, 2.2, outCubic((s - SHOWN) / 4.5)));
			// The cut on: the sun, once the two have flown toward it; the spark before.
			const e = E(s);
			outNow = s < GO ? p : [e[0] + sun[0] * 1e6, e[1] + sun[1] * 1e6, e[2] + sun[2] * 1e6];
			return base({
				region: 'sky',
				sun,
				sunAmt: 1,
				exposure: lerp(9, 6, day) * adapt,
				clouds: { bottom: 1500, top: 2650, coverage: 0.52, density: 1.1, kind: 1, wind: [6, 2] },
				// Towers tens of kilometres off framing the sunrise: a giant left of the sun, another right, a far one between.
				features: [
					[-3100, -44900, 5000, 14000],
					[-36000, -50000, 6500, 11500],
					[19500, -48200, 6000, 11500],
					[19700, -92900, 5000, 9000],
				],
				stars: 0.4 * smooth(SHOWN, SHOWN + 1.5, s) * (1 - smooth(SHOWN + 2, 11, s)),
				fog: 0.000004,
				fogH: 4000,
				// A rose dawn: the shaded deck stays violet-grey, never olive.
				grade: LOOK.dawn,
				tint: [1.05, 0.96, 0.98],
				sat: 1.12,
				contrast: 0.44,
				vignette: 0.6,
				// The shafts come with the sun: in the dark they would only smear the two lights.
				rays: 0.55 * open,
				bloom: 0.09,
				flare: lerp(0.3, 0.8, open),
			});
		},
	};
}

// ---------------------------------------------------------------------------------------------------------------
// The coast: one place seen in four lights (the fork's late afternoon, the storm's night out at sea, the descent's
// golden hour, the end's dusk). A river comes down a canyon of stepped red mesas from the north (-z), forks around a
// rocky headland where the lighthouse stands, and runs into the sea to the south (+z); east of the river the terraced
// mountain climbs along the lantern path to its crest. The scenes share this one `Terrain`, so it is baked once.

const SEA = 60;
/** The headland between the river's two mouths: [x, z, radius, height]. */
const HEADLAND: [number, number, number, number] = [-2850, 1050, 430, 175];
/** The lighthouse: its foot on the headland's crown, its height, and its lamp (the elder light's home). */
const TOWER: Vec3 = [HEADLAND[0], HEADLAND[3] - 7, HEADLAND[1]];
/** A tall slender tower (Batch.tower): 58 m of stone 5.2 m across at its foot, the lamp in the middle of its lantern room. */
const TOWER_H = 58;
const TOWER_R = 5.2;
const LAMP: Vec3 = [TOWER[0], TOWER[1] + TOWER_H * 0.895, TOWER[2]];
/** The lantern path up the terraced mountain (x, z, -, height), switching back and forth to the crest. */
const TERRACES: [number, number, number, number][] = [
	[60, -60, 30, 300],
	[-120, -230, 28, 380],
	[150, -400, 28, 470],
	[-110, -580, 28, 565],
	[170, -750, 28, 665],
	[-60, -930, 28, 775],
	[130, -1100, 30, 885],
	[30, -1300, 60, 1040],
];
/** The river: the trunk down the canyon to the fork, then a wide quick branch west and a narrow deep one east. */
const TRUNK: [number, number, number, number][] = [
	[-1800, -14000, 130, 100],
	[-3600, -10000, 140, 300],
	[-2200, -6800, 150, 380],
	[-3400, -3800, 150, 400],
	[-2600, -1500, 160, 360],
	[-2750, 150, 170, 200],
];
const WEST: [number, number, number, number][] = [
	[-2750, 150, 200, 90],
	[-3450, 700, 240, 30],
	[-3800, 1500, 300, 0],
];
const EAST: [number, number, number, number][] = [
	[-2750, 150, 120, 140],
	[-2150, 650, 90, 120],
	[-2050, 1500, 110, 0],
];
const COAST: Terrain = {
	kind: 'coast',
	extent: 30000,
	// The massif behind the terraced mountain stands some 1100 m over the path's last station.
	maxH: 2200,
	water: SEA,
	pads: TERRACES,
	rivers: [TRUNK, WEST, EAST],
	shore: { z: 900, headland: HEADLAND },
};
/**
 * A lighthouse's beam from `lamp` toward `yaw` (radians clockwise from -z), dipping `dip` metres a metre, `len` metres
 * long and `w` wide; it lights what it passes over.
 */
function beam(b: Batch, lamp: Vec3, yaw: number, len: number, amt: number, w = 26, dip = 0.035, tail = 0) {
	if (amt <= 0.001) return;
	const d: Vec3 = [Math.sin(yaw), -dip, -Math.cos(yaw)];
	const at = (k: number): Vec3 => [lamp[0] + d[0] * len * k, lamp[1] + d[1] * len * k, lamp[2] + d[2] * len * k];
	// A cone of lit haze (Batch.beam): narrow and bright at the lens, opening and thinning to `w` and past it.
	b.beam(lamp, at(1), w * 0.25, w * 2.2, ELDER, 1.3 * amt, Math.max(tail, 0.35));
	b.light(at(0.25), ELDER, 4000 * amt * (w / 26) ** 2, w * 1.2, at(0.75));
}

// ---------------------------------------------------------------------------------------------------------------
// 2. fork: late afternoon. The two lights come down out of the sky into the canyon and follow the river toward the
// sea; at its mouth it forks around the headland (Python one way, Rust the other). The elder light stops there, rises
// to the top of the rock and becomes the lighthouse's lamp. The spark hesitates, looks back, and goes on alone over
// the darkening water while the light drains out of the day.

function forkScene(env: Env): Scene {
	const sfx = new Sfx(env);
	const ui = new Ui(env.layer);
	const lean = new Lean(env);
	const tag = (name: string, note: string) =>
		ui.label('fl-dev', `<span class="fl-dev-n">${esc(name)}</span><span class="fl-dev-s">${esc(note)}</span>`);
	const pyL = tag(env.texts.left ?? 'Python', env.texts.left_note ?? '');
	const rsL = tag(env.texts.right ?? 'Rust', env.texts.right_note ?? '');
	// The pair's way down: out of the sky into the canyon, low over the water to the fork.
	const down = new Line([
		[-2800, 1100, -7600],
		[-3300, 520, -4600],
		[-3150, 260, -3000],
		[-2650, 230, -1500],
		[-2750, 200, 150],
	]);
	const FORK = 4.2;
	const HOME = 6.0;
	const LEAVE = 6.5;
	const along = (s: number) => down.at(outCubic(clamp(s / FORK)) * 0.8 + 0.2 * clamp(s / FORK));
	const fork = down.at(1);
	/** The elder: down the canyon with the spark, then up the rock into the lantern room. */
	const E = (s: number): Vec3 => {
		if (s <= FORK) return along(s);
		const u = smooth(FORK, HOME, s);
		const p = lerp3(fork, LAMP, u);
		return [p[0], p[1] + Math.sin(Math.PI * u) * 40, p[2]];
	};
	const WAIT: Vec3 = [-2770, 190, 560];
	const OUT: Vec3 = [-2350, 115, 6400];
	/** The spark: around the elder on the way down, then it hesitates over the water, looks back, and leaves. */
	const P = (s: number): Vec3 => {
		if (s <= FORK) {
			const e = along(s);
			const w = clamp(s / FORK);
			return [e[0] + Math.sin(s * 2.3) * 16 * (1 - 0.5 * w), e[1] + 6 + Math.sin(s * 3.1) * 7, e[2] + Math.cos(s * 1.9) * 14 + 22];
		}
		if (s <= LEAVE) {
			// It follows a little way, stops, darts back toward the light on the rock, and stops again.
			const a = smooth(FORK, FORK + 0.9, s);
			const back = spring(s - 5.3, 7, 0.45) - spring(s - 5.9, 7, 0.5);
			const p = lerp3(fork, WAIT, a);
			return [p[0] + Math.sin(s * 5.3) * 3, p[1] + Math.sin(s * 4.1) * 2 + 10 * back, p[2] - 90 * back];
		}
		// Away over the sea: slow to start, then on.
		const u = (s - LEAVE) / 2.5;
		const p = lerp3(WAIT, OUT, clamp(u * u * 0.55 + u * 0.45));
		return [p[0] + Math.sin(s * 2.6) * 6, p[1] + Math.sin(s * 3.3) * 3, p[2]];
	};
	const keys = [
		K(0, [-2500, 1700, -10200], [-3000, 600, -4600], 40),
		// Down into the canyon behind the two, then low over the river with a long lens: the walls stand over the
		// lights, the headland and the sea stacked beyond, the terraced mountain rising on the left.
		K(3.0, [-3500, 440, -4400], [-2800, 190, -500], 38),
		K(5.2, [-2980, 300, -2750], [-2780, 150, 1000], 32),
		K(9, [-2930, 280, -2400], [-2700, 150, 1500], 30),
	];
	let right: Vec3 = [-1, 0, 0];
	let sparkNow: Vec3 = [0, 0, 0];
	let sunNow: Vec3 = [0, 0, 0];
	return {
		hint: 'The spark follows your pointer',
		// Down out of the dawn's sun through the cloud to the canyon.
		enter: { kind: 'match', at: () => sunNow, seconds: 1.8 },
		out: () => sparkNow,
		camera(c) {
			const cam = frame(c, path(keys, c.s), 0, 0.0015);
			const f = norm3([cam.at[0] - cam.eye[0], 0, cam.at[2] - cam.eye[2]]);
			right = [-f[2], 0, f[0]];
			return cam;
		},
		frame(c) {
			const { s, b } = c;
			lean.step(c, 1);
			const drain = smooth(LEAVE, 8.8, s);
			const home = smooth(HOME - 0.4, HOME + 0.3, s);
			const e = E(s);
			const L = 26 * (s < LEAVE ? 1 : 1 - drain);
			const lp = (q: Vec3): Vec3 => [q[0] + right[0] * lean.x * L, q[1] + lean.y * L, q[2] + right[2] * lean.x * L];
			const p = lp(P(s));
			// The elder shrinks into the lantern room as it settles; the lamp takes its light.
			elder(b, e, s, lerp(1.2, 0.75, home), lerp(20, 4.5, home));
			b.tower(TOWER, TOWER_H, TOWER_R, 0, ELDER, 1.2 * home);
			// Across the frame and out to sea, never straight at or away from the eye (it would read as a blob).
			beam(b, LAMP, 1.75 + (s - HOME - 0.3) * 0.22, 1400, smooth(HOME + 0.2, HOME + 1.4, s) * (0.4 + 0.6 * drain), 10);
			const glance = spring(s - 5.3, 7, 0.45) - spring(s - 5.9, 7, 0.5);
			spark(b, p, s, (1.3 + 0.6 * Math.max(glance, 0)) * lerp(1, 0.8, drain), 11, trail((t) => lp(P(t)), s, 5, 0.05));
			sparkNow = p;
			const sun = sunAt(181, lerp(8, 0.6, drain));
			sunNow = [e[0] + sun[0] * 1e6, e[1] + sun[1] * 1e6, e[2] + sun[2] * 1e6];
			// The labels stand over the two mouths once the fork comes into view.
			const on = smooth(3.4, 4.4, s) * (1 - smooth(8.2, 8.9, s));
			// Seen from the north, east is on the left: Python over the east branch, Rust over the west.
			pyL.at3(c, [-2060, 250, 1350], on, 'b', -6).flag('sub', s > 3.8);
			rsL.at3(c, [-3750, 250, 1350], on, 'b', -6).flag('sub', s > 4.1);
			sfx.at('fork', s, 3.6, 'swish', 0.4, fork);
			sfx.at('home', s, HOME, 'ignite', 0.6, LAMP);
			sfx.at('look', s, 5.3, 'pulse', 0.3, p);
			sfx.at('leave', s, LEAVE, 'whoosh', 0.35, p);
			ui.settle(c);
			return base({
				region: 'canyon',
				terrain: COAST,
				// Late afternoon over the sea ahead, sinking as the spark leaves; the warmth drains to a cold dusk. Off to the
				// right of the headland, so its glitter on the sea never stands behind the lamp.
				sun,
				sunAmt: lerp(1, 0.45, drain),
				sunTint: [1, lerp(0.9, 0.72, drain), lerp(0.78, 0.6, drain)],
				exposure: lerp(5.2, 6.4, drain),
				clouds: { bottom: 2600, top: 3600, coverage: 0.34, density: 0.8, kind: 0, wind: [3, 1] },
				water: SEA,
				fog: 0.00005,
				fogH: 700,
				grade: mixGrade(LOOK.gold, LOOK.blue, drain),
				tint: mixc([1.05, 0.99, 0.94], [0.92, 0.95, 1.06], drain),
				sat: lerp(1.08, 0.7, drain),
				contrast: 0.36,
				vignette: lerp(0.55, 0.85, drain),
				rays: 0.6,
				bloom: 0.08,
				flare: 0.6,
			});
		},
	};
}

// ---------------------------------------------------------------------------------------------------------------
// 4. comet: the lantern leaps off the ship as a comet into the first daylight and tears up a glacier valley to the far
// peak (on the score's BOOM at 0.4 s); then the proof: one edit, two lights racing the same valley, in real time.

/** The glacier valley: its river's level, the river from the valley's mouth to its head, the peak there, the land. */
const VALLEY_W = 600;
const VALLEY_RIVER: [number, number][] = [
	[300, 6000],
	[250, 3200],
	[0, 1500],
	[-500, -2500],
	[300, -6000],
	[0, -9000],
];
const VALLEY_PEAK: Vec3 = [0, 3300, -11300];
const VALLEY: Terrain = {
	kind: 'glacier',
	extent: 36000,
	maxH: 3900,
	water: VALLEY_W,
	pads: [[VALLEY_PEAK[0], VALLEY_PEAK[2], 240, VALLEY_PEAK[1]]],
	rivers: [VALLEY_RIVER.map(([x, z]): [number, number, number, number] => [x, z, 140, 60])],
};

function cometScene(env: Env): Scene {
	const sfx = new Sfx(env);
	const ui = new Ui(env.layer);
	const W = VALLEY_W;
	const blazeS = (env.nums.blaze_ms ?? 884) / 1000;
	const cargoS = (env.nums.cargo_ms ?? 22810) / 1000;
	const river = VALLEY_RIVER;
	const PEAK = VALLEY_PEAK;
	const terrain = VALLEY;
	const pts: Vec3[] = river.slice(1).map(([x, z]): Vec3 => [x, W + 5, z]);
	pts.push(...arcPts([0, W + 5, -9000], [PEAK[0], PEAK[1] + 30, PEAK[2]], 700, 8).slice(1));
	const line = new Line(pts);
	const keys = [
		K(0, [700, 1250, 6400], [300, 1000, -2000], 44),
		// Low in the valley: a huge sky over the walls, the peak below the title card's line, never under it.
		K(2.4, [650, 1300, 5900], [0, 4300, -11300], 46),
		K(8.5, [550, 1260, 4600], [0, 4450, -11300], 45),
		K(30, [500, 1240, 4000], [0, 4500, -11300], 45),
	];
	// The comet: from just ahead of the eye (where the lantern was) down to the river and up the valley to the peak,
	// arriving once the title card has gone so its bloom never sits under it.
	const LAUNCH = 0.4;
	const ARRIVE = 3.0;
	const k0 = keys[0]!;
	const fwd = norm3([k0.at[0] - k0.eye[0], k0.at[1] - k0.eye[1], k0.at[2] - k0.eye[2]]);
	const head0: Vec3 = [k0.eye[0] + fwd[0] * 160, k0.eye[1] + fwd[1] * 160 - 30, k0.eye[2] + fwd[2] * 160];
	const flight = new Line([head0, [300, W + 70, 4600], ...pts]);
	// The race begins with its line, after the comet has come to rest.
	let start = 6.0;
	const race = ui.label(
		'fl-race',
		`<button type="button" class="fl-race-b" aria-label="Race again">` +
			`<span class="fl-race-row fl-race-blaze"><span class="fl-race-k">blaze</span><span class="fl-race-v">0.00</span><span class="fl-race-u">s</span></span>` +
			`<span class="fl-race-row fl-race-cargo"><span class="fl-race-k">cargo</span><span class="fl-race-v">0.0</span><span class="fl-race-u">s</span></span>` +
			`<span class="fl-race-n">Real time. One edit to ${esc(env.texts.project ?? 'bevy')}, a ${esc(env.texts.what ?? '3D game engine')}.</span></button>`,
	);
	race.pin = true;
	let now = 0;
	race.el.addEventListener('click', (e) => {
		e.stopPropagation();
		start = now + 0.25;
		sfx.rearm('r.');
		env.interact('race');
	});
	race.el.addEventListener('pointerdown', (e) => e.stopPropagation());
	return {
		hint: 'Tap the times to race again',
		// Into the storm's lantern: it is the comet's head, waiting just ahead of the eye.
		enter: { kind: 'match', at: () => head0, seconds: 1.5 },
		camera: (c) => frame(c, path(keys, c.s), 3000, 0.0015),
		frame(c) {
			const { s, b } = c;
			now = s;
			// The comet. It gathers for a breath where the lantern was, then goes: fast off the mark, slowing up the valley.
			const fu = outCubic(clamp((s - LAUNCH) / (ARRIVE - LAUNCH)) ** 0.85);
			const gone = s >= ARRIVE;
			const boom = s >= LAUNCH ? Math.exp(-(s - LAUNCH) * 5) : 0;
			if (!gone) {
				const hd = flight.at(fu);
				const gather = s < LAUNCH ? 0.7 + 0.3 * smooth(0, LAUNCH, s) : 1;
				// The head: one living light (Batch.orb), white-hot at its heart; its streak a hair of light in a wide sheath.
				b.orb(hd, lerp(8, 46, fu) * (1 + 0.6 * boom), BLAZE, 2.6 * gather + 7 * boom, 0.8, 0.9, 3);
				b.light(hd, BLAZE, 2e4 * gather, 50);
			}
			if (s > LAUNCH) ribbon(b, flight, Math.max(0, fu - 0.45), Math.min(fu, 1), 24, 26, BLAZE, (u) => 2.4 * smooth(fu - 0.45, fu, u) * Math.exp(-Math.max(s - ARRIVE, 0) * 1.2), true);
			const sinceA = s - ARRIVE;
			if (gone) {
				const top: Vec3 = [PEAK[0], PEAK[1] + 40, PEAK[2]];
				const bl = Math.exp(-sinceA * 1.4);
				b.glow(top, 60 + 320 * outExpo(sinceA * 0.8), WARM, 2 + 30 * bl);
				b.glow(top, 16, WARM, 6 * (0.85 + 0.15 * Math.sin(s * 3)));
				b.light([PEAK[0], PEAK[1] + 60, PEAK[2]], BLAZE, 3e4 * (0.3 + bl * 2), 120);
			}
			sfx.at('launch', s, LAUNCH, 'launch', 1, head0);
			sfx.at('arrive', s, ARRIVE, 'arrive', 0.8, PEAK);
			const e = s - start;
			// blaze: the whole valley in under a second, a wake of light left on the water.
			const ub = clamp(e / blazeS);
			const arrived = e >= blazeS;
			const sinceB = e - blazeS;
			if (e > 0) {
				const fade = (u: number) => {
					const age = e - u * blazeS;
					return 3.5 * Math.exp(-age * 1.6) * smooth(0, 0.015, u);
				};
				ribbon(b, line, 0, ub, 22, 7, BLAZE, fade);
				const head = line.at(ub);
				if (!arrived) {
					b.glow(head, 22, WARM, 9);
					b.light(head, BLAZE, 1.2e4, 60);
				}
			}
			// Its arrival: a second bloom on the summit.
			if (arrived) {
				const top: Vec3 = [PEAK[0], PEAK[1] + 40, PEAK[2]];
				const bloom = Math.exp(-sinceB * 1.6);
				b.glow(top, 60 + 200 * outExpo(sinceB * 0.8), WARM, 14 * bloom);
				b.light([PEAK[0], PEAK[1] + 60, PEAK[2]], BLAZE, 4e4 * bloom, 120);
			}
			// cargo: the same path, crawling.
			const uc = clamp(e / cargoS);
			if (e > 0) {
				const head = line.at(uc);
				ribbon(b, line, Math.max(0, uc - 0.05), uc, 5, 4, COOL, (u) => 0.5 * smooth(uc - 0.05, uc, u));
				b.glow(head, 14, COOL, uc < 1 ? 2.2 : 1.2);
				if (uc < 1) b.light(head, COOL, 1500, 40);
			}
			sfx.at('r.launch', e, 0, 'launch', 1, line.at(0));
			sfx.at('r.arrive', e, blazeS, 'arrive', 1, PEAK);
			sfx.at('r.cargo', e, cargoS, 'tick', 0.5, PEAK);
			// The readouts.
			race.put('.fl-race-blaze .fl-race-v', clamp(e, 0, blazeS).toFixed(2));
			race.put('.fl-race-cargo .fl-race-v', clamp(e, 0, cargoS).toFixed(1));
			race.flag('done-b', arrived);
			race.flag('done-c', e >= cargoS);
			race.measure();
			// Top centre, under the hint, over a soft burn in the haze so both read.
			const show = smooth(start - 0.4, start + 0.2, s);
			race.at(c.w / 2, c.portrait ? 70 : 92, show, 't');
			ui.settle(c);
			// Dawn breaks as the comet climbs: the sun clears the ridge as it lands. The launch flashes the whole frame
			// (the score's BOOM, the second of four, each bigger: storm, comet, spire, end).
			const brk = smooth(LAUNCH, ARRIVE + 1.2, s);
			return base({
				region: 'glacier',
				shade: [0.5, 0.15, 0.2, 0.62 * show],
				terrain,
				// Off to the right of the peak and the card, low.
				sun: sunAt(17, lerp(-1.5, 7.5, brk)),
				sunAmt: lerp(0.3, 1.15, brk),
				sunTint: [1, lerp(0.7, 0.93, brk), lerp(0.55, 0.84, brk)],
				exposure: lerp(6.5, 6, brk) * (1 + 0.6 * boom),
				clouds: { bottom: 4200, top: 5800, coverage: lerp(0.5, 0.36, brk), density: 0.9, kind: 0, wind: [5, -3] },
				water: W,
				snowline: 1500,
				fog: 0.00002,
				fogH: 1600,
				grade: LOOK.comet,
				tint: mixc([0.96, 0.98, 1.04], [1.04, 1, 0.95], brk),
				sat: lerp(0.9, 1.08, brk),
				contrast: 0.2,
				vignette: 0.55,
				rays: lerp(0.4, 1.6, brk),
				bloom: 0.08,
			});
		},
	};
}

// ---------------------------------------------------------------------------------------------------------------
// 4. spire: thin air over high peaks; a column of light condenses on the summit into a crystal spire.

/** The summit the spire rises from, and its range; the bake sculpts the mountain around it. */
const SUMMIT: Vec3 = [0, 4300, -3000];
const RANGE: Terrain = {
	kind: 'alpine',
	extent: 30000,
	maxH: 4500,
	water: 0,
	pads: [[SUMMIT[0], SUMMIT[2], 70, SUMMIT[1]]],
	rivers: [],
};

function spireScene(env: Env): Scene {
	const sfx = new Sfx(env);
	const TOP = SUMMIT;
	const terrain = RANGE;
	const H = 1500;
	// The reader's pointer at the summit feeds the beam: it swells and the light answers with a pulse.
	let fed = 0;
	let feeding = false;
	const motes = Array.from({ length: 14 }, (_, i) => ({ a: i * 2.39996, r: 260 + ((i * 97) % 220), h: 200 + ((i * 131) % 900), sp: 0.25 + ((i * 37) % 10) / 40 }));
	// From far off, just over the cloud deck, with a long lens: the mountain fills the frame from the deck to the summit
	// and the beam climbs out of the top; a slow push in.
	const keys = [K(0, [1700, 3150, 3400], [0, 4450, -3000], 40), K(10, [1450, 3170, 2700], [0, 4650, -3000], 42), K(30, [1350, 3180, 2400], [0, 4700, -3000], 42)];
	// The spark climbs out of the cloud deck to the summit and becomes the beam.
	const rise = new Line(arcPts([TOP[0] + 700, 2400, TOP[2] + 900], [TOP[0], TOP[1] + 30, TOP[2]], 250, 10));
	const ARRIVE = 0.9;
	// The last of the storm: a bolt at 6.3 s (the score's thunderclap, its third BOOM) shatters on a shell of light
	// around the summit and cannot reach it.
	const STRIKE = 6.3;
	const SHELL = 520;
	const hit = norm3([-0.55, 0.75, 0.35]);
	const shellHit: Vec3 = [TOP[0] + hit[0] * SHELL, TOP[1] + hit[1] * SHELL, TOP[2] + hit[2] * SHELL];
	const bolt: Vec3[] = (() => {
		const r = rng(77);
		const from: Vec3 = [shellHit[0] - 2600, shellHit[1] + 5200, shellHit[2] + 1200];
		const out: Vec3[] = [];
		for (let i = 0; i <= 12; i++) {
			const u = i / 12;
			const p = lerp3(from, shellHit, u);
			const j = i === 0 || i === 12 ? 0 : 260 * Math.sin(Math.PI * u) + 40;
			out.push([p[0] + (r() - 0.5) * j, p[1], p[2] + (r() - 0.5) * j]);
		}
		return out;
	})();
	// Shards of the bolt thrown off the shell, sliding over it and gone.
	const shards = Array.from({ length: 9 }, (_, i) => {
		const r = rng(300 + i);
		return norm3([hit[0] + (r() - 0.5) * 1.2, hit[1] + (r() - 0.5) * 0.9, hit[2] + (r() - 0.5) * 1.2]);
	});
	return {
		// A whip up the comet's streak to the summit, where the spark becomes the beam.
		enter: { kind: 'whip', dir: [0, -1], seconds: 1.3 },
		hint: 'Point at the summit',
		out: () => TOP,
		camera: (c) => {
			const cam = frame(c, path(keys, c.s), 0, 0.0015);
			// The thunderclap shakes the eye, once.
			const k = c.s > STRIKE ? Math.exp(-(c.s - STRIKE) * 6) * 6 : 0;
			return { ...cam, eye: [cam.eye[0] + Math.sin(c.s * 63) * k, cam.eye[1] + Math.sin(c.s * 71 + 1) * k, cam.eye[2]] };
		},
		frame(c) {
			const { s, b } = c;
			if (s < ARRIVE + 0.2) {
				const u = outCubic(clamp(s / ARRIVE));
				spark(b, rise.at(u), s, 1.4 * (1 - smooth(ARRIVE, ARRIVE + 0.2, s)), 14, trail((t) => rise.at(outCubic(clamp(t / ARRIVE))), s, 0.5, 0.04));
			}
			sfx.at('arrive', s, ARRIVE, 'arrive', 0.6, TOP);
			const form = smooth(ARRIVE, 3.4, s);
			const want = s > ARRIVE ? nearPointer(c, [TOP[0], TOP[1] + H * form * 0.5, TOP[2]], 0.08, 0.22) : 0;
			fed += (want - fed) * (1 - Math.exp(-c.dt * (want > fed ? 4 : 1.5)));
			if (want > 0.6 && !feeding) {
				env.cue('pulse', 0.5, TOP);
				env.interact('beam');
			}
			feeding = want > 0.6 ? true : want < 0.3 ? false : feeding;
			// The beam to the sky on "If it can't, that's our bug": the promise made in light.
			const beam = smooth(3.7, 4.9, s);
			// The diffuse column it condenses from.
			const col = 1 - smooth(1.2, 4.2, s);
			b.seg([TOP[0], TOP[1] - 20, TOP[2]], [TOP[0], TOP[1] + H * 1.2, TOP[2]], lerp(260, 60, form), WARM, 0.5 * col * smooth(0, 0.8, s), 0.1 * col);
			b.spire([TOP[0], TOP[1] - 10, TOP[2]], H, 46, Math.max(0.001, form), WARM, (1.4 + 0.6 * beam) * (1 + 0.6 * fed), s);
			// High-level forms drawn in as light.
			for (const m of motes) {
				const t = clamp((s - 0.3) * m.sp * 0.35);
				const r = m.r * (1 - outCubic(t));
				const a = m.a + s * 0.5;
				const p: Vec3 = [TOP[0] + Math.cos(a) * r, TOP[1] + m.h * (1 - t * 0.3), TOP[2] + Math.sin(a) * r];
				b.glow(p, 10, WARM, 2.2 * smooth(0.3, 1.2, s) * (1 - smooth(0.85, 1, t)));
			}
			// The beam: from the tip to the sky.
			if (beam > 0) {
				const tip: Vec3 = [TOP[0], TOP[1] + H * form, TOP[2]];
				// A column (Batch.beam): a white-hot line in a body of rising filaments, shimmering like air over a fire.
				const bw = 16 * (1 + 0.5 * fed);
				b.beam(tip, [tip[0], tip[1] + 60000 * outCubic(beam), tip[2]], bw, bw * 3, WARM, 2 * beam * (1 + fed), 0.3, true, 2);
				b.glow(tip, 40, WARM, 6 * beam * (1 + 0.8 * fed));
			}
			b.light([TOP[0], TOP[1] + 50, TOP[2]], WARM, 2e4 * (0.3 + form + beam + 0.8 * fed), 150, [TOP[0], TOP[1] + H * form, TOP[2]]);
			// The strike: the bolt, the shell lit where it lands with a ring running over it, shards skating off.
			const age = s - STRIKE;
			const flash = age >= 0 ? Math.max(0, Math.exp(-age * 6) * (0.6 + 0.4 * Math.sin(age * 80)) + (age > 0.1 && age < 0.18 ? 0.6 : 0)) : 0;
			if (flash > 0.01) for (let i = 1; i < bolt.length; i++) b.seg(bolt[i - 1]!, bolt[i]!, 9, [0.8, 0.85, 1], 6 * flash, 6 * flash, i > 1, i < bolt.length - 1);
			const shell = age >= 0 ? Math.exp(-age * 0.9) : 0;
			if (age > -0.05) b.dome([TOP[0], TOP[1] - 60, TOP[2]], SHELL, WARM, 0.003 + 0.012 * shell, hit, Math.max(age, 0));
			if (age > 0 && age < 1.6) {
				for (const d of shards) {
					const sl = outCubic(age / 1.6);
					const q = norm3([d[0] * (1 + sl), d[1] - sl * 0.8, d[2] * (1 + sl)]);
					const p: Vec3 = [TOP[0] + q[0] * SHELL * 1.02, TOP[1] - 60 + q[1] * SHELL * 1.02, TOP[2] + q[2] * SHELL * 1.02];
					b.glow(p, 14, [0.8, 0.85, 1], 5 * (1 - sl));
				}
			}
			sfx.at('form', s, ARRIVE, 'rise', 0.7, TOP);
			sfx.at('crisp', s, 3.4, 'shimmer', 0.8, TOP);
			sfx.at('beam', s, 3.7, 'ignite', 1, TOP);
			sfx.at('strike', s, STRIKE, 'lightning', 0.75, shellHit);
			sfx.at('shell', s, STRIKE + 0.04, 'impact', 0.75, shellHit);
			return base({
				region: 'alpine',
				terrain,
				// Late sun from the left: the west faces and aretes take gold, the east faces fall into blue shadow, and a
				// sea of cloud, lit low, fills the valleys around the summit.
				sun: sunAt(-62, 5.5),
				sunAmt: 1,
				// The strike lights the whole frame for an instant, bigger than the comet's launch.
				exposure: 6.5 * (1 + 0.75 * flash),
				flash: [shellHit[0], shellHit[1] + 400, shellHit[2], 0.25 * flash],
				clouds: { bottom: 2150, top: 2950, coverage: 0.58, density: 1, kind: 0, wind: [5, -1] },
				water: null,
				snowline: 2750,
				fog: 0.000012,
				fogH: 2500,
				grade: LOOK.spire,
				tint: [1.05, 0.99, 0.94],
				sat: 1.1,
				contrast: 0.3,
				vignette: 0.45,
				rays: 0.3,
				bloom: 0.08,
			});
		},
	};
}

// ---------------------------------------------------------------------------------------------------------------
// 3. storm: night out at sea off the coast. Waves like hills, lightning under a wall of cloud, and the spark is the
// lantern at the masthead of a tiny ship. It trembles, gutters and goes out (black and silent); then the far
// lighthouse's beam sweeps across the sea, passes over the ship and relights it, and stays on it while a dome of calm
// rises around it that the lightning cannot enter. On "It was you." the lantern burns brighter than it ever has.

type Strike = { t: number; at: Vec3; to: Vec3; dome: boolean; seed: number };

function stormScene(env: Env): Scene {
	const sfx = new Sfx(env);
	// The dome is vast beside the ship (about 11 m long): a shell the size of a stadium on a sea of hills.
	const R = 95;
	/** The swell's amplitude (metres): hills as tall as the mast from trough to crest. */
	const WAVES = 8;
	const OUT = 6.4;
	const BACK = 7.2;
	const FOUND = 7.85;
	const DOME = 8.1;
	const YOU = 10.5;
	const strikes: Strike[] = [];
	const rnd = rng(11);
	const orbit = (s: number) => 0.55 + s * 0.03;
	const far = (t: number) => {
		const a = rnd() * Math.PI * 1.4 - Math.PI * 0.95;
		const d = 260 + rnd() * 900;
		const x = Math.sin(a) * d;
		const z = -Math.cos(a) * d - 120;
		strikes.push({ t, at: [x + (rnd() - 0.5) * 300, 720, z + (rnd() - 0.5) * 300], to: [x, 0, z], dome: false, seed: (rnd() * 1e9) | 0 });
	};
	const dome = (t: number, ax: number, az: number) => {
		const l = Math.hypot(ax, 1, az);
		const h: Vec3 = [(ax / l) * R, (1 / l) * R, (az / l) * R];
		strikes.push({ t, at: [h[0] * 6 + 40, 720, h[2] * 6 - 60], to: h, dome: true, seed: (rnd() * 1e9) | 0 });
	};
	// A strike in shot at time t: `ahead` metres beyond the ship along the camera's line of sight, `aside` to its right.
	const seen = (t: number, ahead: number, aside: number) => {
		const a = orbit(t);
		const x = -Math.sin(a) * ahead + Math.cos(a) * aside;
		const z = -Math.cos(a) * ahead - Math.sin(a) * aside;
		strikes.push({ t, at: [x + 120, 900, z - 80], to: [x, 0, z], dome: false, seed: (rnd() * 1e9) | 0 });
	};
	// The flood: strike after strike while the first lines are read, closer as the lantern gutters; none once it is
	// out until the dome stands; then they break on the dome.
	for (const t of [0.6, 1.5, 2.2, 3.1, 3.7, 4.6, 5.3, 5.9]) far(t);
	seen(0.9, 1100, -180);
	seen(2.7, 900, 260);
	seen(4.2, 700, -120);
	seen(5.6, 520, 160);
	dome(8.9, -0.35, 0.2);
	dome(9.7, 0.45, -0.15);
	dome(11.4, -0.2, -0.4);
	for (let t = 12.6; t < 200; t += 2.2 + rnd() * 2.6) {
		if (rnd() < 0.35) dome(t, rnd() - 0.5, rnd() - 0.5);
		else far(t);
	}
	strikes.sort((a, b) => a.t - b.t);
	const bolt = (st: Strike): Vec3[] => {
		const r = rng(st.seed);
		const pts: Vec3[] = [];
		const n = 11;
		for (let i = 0; i <= n; i++) {
			const u = i / n;
			const p = lerp3(st.at, st.to, u);
			const j = i === 0 || i === n ? 0 : 45 * Math.sin(Math.PI * u) + 10;
			pts.push([p[0] + (r() - 0.5) * j, p[1], p[2] + (r() - 0.5) * j]);
		}
		return pts;
	};
	// The lighthouse on its rock, far off across the water (the coast's headland seen from the sea), a little right
	// of the ship when its beam comes round.
	const aL = orbit(7.5) - 0.24;
	const D = 6000;
	const LH: Vec3 = [-Math.sin(aL) * D, 4, -Math.cos(aL) * D];
	const lamp: Vec3 = [LH[0], LH[1] + TOWER_H * 0.895, LH[2]];
	const toShip = Math.PI - aL;
	let last: Strike | null = null;
	let pts: Vec3[] = [];
	// How much the reader's pointer has sheltered the dying lantern: it burns a little steadier and brighter, and still
	// goes out on the score's silence at OUT.
	let held = 0;
	let lantern: Vec3 = [0, 12, 0];
	return {
		hint: 'Shelter the lantern',
		// The spark going out over the sea is the ship's lantern; the comet leaves from it.
		enter: { kind: 'match', at: () => lantern, seconds: 1.8 },
		out: () => lantern,
		camera: (c) => {
			const a = orbit(c.s);
			const bob = Math.sin(c.s * 0.9) * 2.2 + Math.sin(c.s * 1.37 + 1) * 0.9;
			// Low over the swell and far back on a long lens: the cloud wall stacks up behind, the ship a speck.
			const d = c.portrait ? 430 : 360;
			// Tilted up so the horizon sits in the lower third and the cloud wall fills the rest; the ship rides that line.
			// The eye rides the swell too: never nearer than a mast's height to the hill passing under it.
			const ex = Math.sin(a) * d;
			const ez = Math.cos(a) * d;
			const ey = Math.max(15 + bob, swell(ex, ez, c.s, WAVES) + 7);
			const cam = frame(c, { eye: [ex, ey, ez], at: [0, 66 + bob * 0.3, 0], fov: 32 * DEG }, 0, 0);
			return { ...cam, roll: Math.sin(c.s * 0.7) * 0.025 * (1 - smooth(DOME, DOME + 2, c.s) * 0.7) };
		},
		frame(c) {
			const { s, b } = c;
			const calm = smooth(DOME, DOME + 1.8, s);
			// The ship rides the swell the shader draws (client/lib/film/waves.ts), hard until the calm comes: it heaves
			// with the hill under it and leans with its slope. The calm spreads from the ship as the dome rises.
			const yaw = 0.9 + Math.sin(s * 0.1) * 0.05;
			const rough = 1 - calm * 0.85;
			const calmR = R * calm;
			const sea = ride(0, 0, s, WAVES * calmFloor(calmR));
			const cy = Math.cos(yaw);
			const sy = Math.sin(yaw);
			const pitch = Math.sin(s * 0.7) * 0.06 * rough - Math.atan(sea.sx * cy - sea.sz * sy) * 0.8;
			const roll = Math.sin(s * 0.53 + 1) * 0.09 * rough - Math.atan(sea.sx * sy + sea.sz * cy) * 0.8;
			const y0 = 0.4 + sea.y;
			// A point of the ship, `d` metres toward the bow and `y` up its mast, in the world.
			const along = (d: number, y: number): Vec3 => {
				const z1 = Math.sin(roll) * y;
				const y1 = Math.cos(roll) * y;
				const x2 = Math.cos(pitch) * d + Math.sin(pitch) * y1;
				return [cy * x2 + sy * z1, y0 - Math.sin(pitch) * d + Math.cos(pitch) * y1, -sy * x2 + cy * z1];
			};
			// Lightning: the latest strike that has begun.
			let cur: Strike | null = null;
			let hitDir: Vec3 = [0, 1, 0];
			let hitAge = 99;
			for (const st of strikes) {
				if (st.t > s) break;
				if (s - st.t < 0.9) cur = st;
				if (st.dome) {
					const l = Math.hypot(...st.to);
					hitDir = [st.to[0] / l, st.to[1] / l, st.to[2] / l];
					hitAge = s - st.t;
				}
			}
			// The pointer near the ship shelters the lantern.
			const shelter = nearPointer(c, along(1.6, 12.6), 0.1, 0.26);
			held = s < 3.6 ? 0 : Math.min(1, held + c.dt * shelter * 0.8);
			if (shelter > 0.5 && s >= 3.6 && s < OUT) env.interact('shelter');
			const out = OUT;
			// The lantern: trembling in the wind, flinching at each strike, guttering, out; found, and at last blazing.
			const flinch = cur && !cur.dome ? Math.exp(-(s - cur.t) * 6) : 0;
			const gut = smooth(4, out - 0.1, s);
			const r1 = Math.sin(s * 23.1) * Math.sin(s * 9.7 + 1.3);
			const dips = gut * (1 - shelter * 0.7) * clamp(0.5 + 0.9 * r1 + 0.6 * Math.sin(s * 41.3));
			let life = s < out ? (1 - 0.75 * gut * (1 - 0.4 * held)) * (1 - 0.85 * dips) * (1 - 0.4 * flinch) : 0;
			life += clamp(spring(s - FOUND, 9, 0.45), 0, 1.4) * (1 + 2.6 * smooth(YOU, YOU + 0.7, s) + 0.3 * smooth(9, 10, s));
			const tremble = (1 - calm) * (0.12 + 0.25 * flinch);
			const lp = along(1.6, 12.6);
			const p: Vec3 = [lp[0] + Math.sin(s * 31) * tremble, lp[1] + Math.sin(s * 27 + 1) * tremble, lp[2] + Math.cos(s * 29) * tremble];
			b.ship([0, y0, 0], yaw, pitch, roll, 1, BLAZE, 0.08 * Math.min(life, 1.5));
			spark(b, p, s, life, 2.4);
			lantern = p;
			// The black: the lantern out, nothing seen or heard until the beam.
			const black = smooth(out, out + 0.06, s) * (1 - smooth(BACK, BACK + 0.45, s));
			// The far lighthouse: its lamp always there, faint; from BACK its beam sweeps across the sea onto the ship.
			b.tower(LH, TOWER_H, TOWER_R, 26, ELDER, 1.4);
			elder(b, lamp, s, 1.1, 7);
			const sweep = s < FOUND ? -0.42 * (1 - (s - BACK) / (FOUND - BACK)) : 0.05 * Math.exp(-(s - FOUND) * 2.2) * Math.sin((s - FOUND) * 5);
			const on = smooth(BACK, BACK + 0.25, s);
			beam(b, lamp, toShip + sweep, D - 15, on * 0.3, 11, (lamp[1] - 12) / D, 0.12);
			if (s > FOUND - 0.1) b.light([0, 30, 0], ELDER, 9000 * on * smooth(FOUND - 0.1, FOUND + 0.3, s), 40);
			// The dome rises out of the sea around the ship once the beam holds it.
			const rise = outCubic((s - DOME) / 1.6);
			if (rise > 0) b.dome([0, 0, 0], R * Math.max(rise, 0.02), [1, 0.8, 0.55], (0.006 + 0.006 * smooth(DOME + 1, DOME + 2, s)) * smooth(DOME, DOME + 0.4, s), hitDir, hitAge);
			let flash = 0;
			if (cur) {
				if (cur !== last) {
					last = cur;
					pts = bolt(cur);
				}
				const age = s - cur.t;
				flash = Math.max(0, Math.exp(-age * 7) * (0.6 + 0.4 * Math.sin(age * 90)) + (age > 0.12 && age < 0.2 ? 0.7 : 0));
				// Wider with distance, so a far bolt still reads as a stroke a few pixels wide.
				const w = 1.3 + len3(cur.to, [0, 0, 0]) / 500;
				for (let i = 1; i < pts.length; i++) b.seg(pts[i - 1]!, pts[i]!, w, [0.8, 0.85, 1], 6 * flash, 6 * flash, i > 1, i < pts.length - 1);
				const mid = pts[Math.floor(pts.length / 2)]!;
				sfx.at(`l${cur.t}`, s, cur.t, 'lightning', cur.dome ? 1 : clamp(1 - len3(cur.to, [0, 0, 0]) / 1400, 0.3, 0.9), mid);
				if (cur.dome) sfx.at(`d${cur.t}`, s, cur.t + 0.05, 'impact', 0.6, cur.to);
			}
			sfx.at('out', s, out, 'thud', 0.25, p);
			sfx.at('beam', s, BACK, 'rise', 0.5, lamp);
			sfx.at('found', s, FOUND, 'ignite', 0.8, p);
			sfx.at('dome', s, DOME + 0.2, 'shimmer', 0.6);
			sfx.at('you', s, YOU, 'success', 0.9, p);
			const f = cur ? lerp3(cur.at, cur.to, 0.15) : ([0, 600, 0] as Vec3);
			return base({
				region: 'ocean',
				sun: sunAt(-140, 22),
				moon: true,
				sunAmt: 0.025,
				exposure: 22,
				clouds: { bottom: 700, top: 3800, coverage: 0.8, density: 1.1, kind: 2, wind: [16, -7] },
				// The deck opens ahead of the eye (the hole) onto a wall of three cumulonimbus some 20 km off, shoulder to
				// shoulder and side-lit by the moon; their heads stand above the frame.
				features: [
					[-8040, -8940, 14000, -1],
					[-14070, -15650, 7000, 13000],
					[-5870, -18130, 6500, 11500],
					[-18300, -8160, 6500, 12000],
				],
				water: 0,
				waves: WAVES,
				waveTime: s,
				calm: [0, 0, calmR],
				rain: 1,
				flash: [f[0], f[1], f[2], 0.4 * flash],
				fog: 0.0004,
				fogH: 300,
				grade: LOOK.storm,
				tint: [0.92, 0.97, 1.06],
				sat: 0.85,
				contrast: 0.26,
				vignette: 0.75,
				rays: 0,
				bloom: 0.1,
				black,
			});
		},
	};
}

// ---------------------------------------------------------------------------------------------------------------
// 6. peaks: an archipelago under the aurora; one thread of light wakes a device on each island.

type Dev = { name: string; kind: number; at: Vec3; r: number; size: number; wake: number; next: boolean; top: number };

const DEVICES: Dev[] = [
		// Monoliths, each the height of a tower block (the server stands some 400 m), in an arc around the eye low on the
		// water (EYE): they rise out of the dark against the aurora, and the thread that wakes them is a speck beside them.
		// `size` is metres per unit of the device's own form and `top` its height in those units (Batch.device): the
		// server tower 370 m to its crown, the desktop's screen 400 m wide, the GPU 380 m long, the board 340 m wide.
		{ name: 'Server', kind: 0, at: [-600, 30, -170], r: 300, size: 90, wake: 3.6, next: false, top: 4.1 },
		{ name: 'Desktop', kind: 1, at: [-395, 40, -510], r: 330, size: 135, wake: 4.7, next: false, top: 2.2 },
		{ name: 'GPU', kind: 2, at: [0, 34, -420], r: 310, size: 137, wake: 5.8, next: true, top: 1.4 },
		{ name: 'Firmware', kind: 3, at: [385, 38, -490], r: 330, size: 135, wake: 6.9, next: true, top: 2.1 },
		{ name: 'Neural chip', kind: 4, at: [600, 32, -170], r: 320, size: 145, wake: 7.9, next: true, top: 2.2 },
	];
/** The archipelago: a flat-topped stack under each device. */
const ARCHIPELAGO: Terrain = { kind: 'islands', extent: 30000, maxH: 1800, water: 0, pads: DEVICES.map((d): [number, number, number, number] => [d.at[0], d.at[2], d.r, d.at[1]]), rivers: [] };

function peaksScene(env: Env): Scene {
	const sfx = new Sfx(env);
	const ui = new Ui(env.layer);
	const devs = DEVICES;
	const terrain = ARCHIPELAGO;
	const labels = devs.map((d) => ui.label('fl-dev', `<span class="fl-dev-n">${esc(d.name)}</span><span class="fl-dev-s">${d.next ? 'next' : 'today'}</span>`));
	// One device wakes per word of "Server. Desktop. GPU. Firmware. Neural chip." (3.5 to 8.0 s), each 'ignite' a new
	// voice in the score; on "The rest is *next*." the last three keep a light still forming.
	const NEXT = 8.9;
	// The thread: from the sky behind the camera to each device in turn.
	const stops: Vec3[] = [[-1700, 900, 700], ...devs.map((d): Vec3 => [d.at[0], d.at[1] + d.top * d.size + 25, d.at[2]])];
	const legs = devs.map((d, i) => ({ line: new Line(arcPts(stops[i]!, stops[i + 1]!, i === 0 ? 80 : 200, 14)), t0: i === 0 ? 1.4 : devs[i - 1]!.wake, t1: d.wake }));
	// Low on the water at the arc's centre with a wide lens, the horizon low: a heavy pan along the arc, looking up at
	// each as it wakes; then a long crane up and back until the five stand together on the dark sea.
	const EYE: Vec3 = [0, 14, 300];
	const look = (az: number, el: number, eye: Vec3 = EYE): Vec3 => [eye[0] + Math.sin(az * DEG) * 1000, eye[1] + Math.tan(el * DEG) * 1000, eye[2] - Math.cos(az * DEG) * 1000];
	// Under the title card they stand far off, dark, below the words; the eye pushes in as the thread falls.
	const keys = [
		K(0, [0, 30, 1150], look(-6, 13, [0, 30, 1150]), 50),
		K(3.0, [-10, 18, 650], look(-22, 14, [-10, 18, 650]), 54),
		K(4.4, [-20, 14, 420], look(-30, 15, [-20, 14, 420]), 58),
		K(5.8, [0, 14, 380], look(0, 15, [0, 14, 380]), 58),
		K(7.9, [20, 16, 360], look(34, 15, [20, 16, 360]), 58),
		K(10, [0, 240, 1500], [0, 150, -300], 46),
		K(14, [0, 270, 1650], [0, 160, -300], 46),
		K(40, [0, 300, 1800], [0, 170, -300], 46),
	];
	const tall = [K(0, [0, 90, 1100], [0, 220, -300], 54), K(14, [0, 200, 1500], [0, 180, -300], 50), K(40, [0, 260, 1760], [0, 190, -300], 50)];
	const desk = devs[1]!;
	// A woken device the reader points at answers: its light swells and it chimes, once each time the pointer comes.
	const near = devs.map(() => 0);
	const lit = devs.map(() => false);
	return {
		hint: 'Point at a device',
		// The beam bends about the summit into the aurora's ribbon.
		enter: { kind: 'bend', angle: 0.55, seconds: 1.8 },
		// Through the desktop's screen, home.
		out: () => [desk.at[0], desk.at[1] + desk.size * 0.5, desk.at[2]],
		// A phone holds all five islands in shot from the start, pushing in slowly; a wide screen tours them.
		camera: (c) => (c.portrait ? frame(c, path(tall, c.s), 1700, 0.0015) : frame(c, path(keys, c.s), lerp(0, 1600, smooth(8.3, 10, c.s)), 0.0015)),
		frame(c) {
			const { s, b } = c;
			const next = smooth(NEXT, NEXT + 1.2, s);
			devs.forEach((d, i) => {
				const w = smooth(d.wake, d.wake + 0.9, s);
				const yaw = Math.atan2(EYE[0] - d.at[0], 900 - d.at[2]);
				b.device(d.kind, d.at, yaw, d.size, w, d.next && s >= NEXT, DEV, near[i]!);
				const top: Vec3 = [d.at[0], d.at[1] + d.top * d.size * 0.6, d.at[2] + d.size * 0.8];
				const want = w > 0.5 ? nearPointer(c, [d.at[0], d.at[1] + d.top * d.size * 0.5, d.at[2]], 0.06, 0.16) : 0;
				const was = near[i]!;
				const n = was + (want - was) * (1 - Math.exp(-c.dt * (want > was ? 6 : 2)));
				near[i] = n;
				if (want > 0.6 && !lit[i]) {
					env.cue('chime', 0.45, d.at);
					env.interact('device');
				}
				lit[i] = want > 0.6 ? true : want < 0.2 ? false : lit[i]!;
				if (w > 0) b.light(top, BLAZE, 800 * w * (d.next ? 1 - 0.5 * next : 1) * (1 + 1.5 * n), 75);
				if (n > 0.01) b.glow(stops[i + 1]!, 30, WARM, 0.5 * n);
				// Where the thread touches it: a flash, then a quiet glow.
				const since = s - d.wake;
				if (since > 0) b.glow(stops[i + 1]!, 18 + 70 * outExpo(since), WARM, 0.3 * Math.exp(-since * 3));
				labels[i]!.at3(c, [d.at[0], d.at[1] + d.top * d.size + 60, d.at[2]], smooth(d.wake, d.wake + 0.6, s) * (d.next ? 1 - 0.35 * next : 1)).flag('sub', s >= NEXT);
				sfx.at(`w${i}`, s, d.wake, 'ignite', 0.9, d.at);
			});
			// The thread: its head travelling each leg, a faint line left behind between the islands.
			for (const leg of legs) {
				if (s < leg.t0) continue;
				const u = clamp((s - leg.t0) / (leg.t1 - leg.t0));
				const moving = u < 1;
				ribbon(b, leg.line, Math.max(0, u - 0.35), u, 6, 4, BLAZE, (q) => (moving ? 0.5 * smooth(u - 0.35, u, q) : 0) + 0.03);
				if (moving) b.orb(leg.line.at(u), 7, WARM, 0.9, 0.6, 0.7, 2);
			}
			const lead = legs.find((l) => s >= l.t0 && s < l.t1);
			if (lead) b.light(lead.line.at((s - lead.t0) / (lead.t1 - lead.t0)), BLAZE, 300, 50);
			sfx.at('thread', s, 1.4, 'launch', 0.5, stops[0]);
			sfx.at('next', s, NEXT, 'shimmer', 0.5);
			ui.settle(c);
			return base({
				region: 'islands',
				terrain,
				sun: sunAt(-150, 14),
				moon: true,
				sunAmt: 0.03,
				exposure: 13,
				// A clear night: the aurora and the stars, a few thin clouds.
				clouds: { bottom: 2500, top: 3600, coverage: 0.07, density: 0.5, kind: 0, wind: [3, -1] },
				water: 0,
				waves: 0,
				aurora: 1,
				stars: 0.03,
				fog: 0.00008,
				fogH: 400,
				grade: LOOK.peaks,
				tint: [0.97, 1, 1.04],
				sat: 1.1,
				contrast: 0.2,
				vignette: 0.6,
				rays: 0,
				bloom: 0.1,
			});
		},
	};
}

// ---------------------------------------------------------------------------------------------------------------
// 7. descent: home. Golden hour at the river mouth: the two lights meet again at the lighthouse, circle each other, and
// climb the terraces together, lighting the lanterns.

function descentScene(env: Env): Scene {
	const sfx = new Sfx(env);
	const lean = new Lean(env);
	// Golden hour at the same river mouth: the lighthouse on its headland, the terraced mountain behind. The spark
	// comes home from the sea; the elder leaves the lamp to meet it; they circle each other, and go up the terraces
	// together, lighting the lanterns.
	const lanterns = TERRACES.map(([x, z, , h]): Vec3 => [x, h + 4, z]);
	const lit = [6.7, 7.05, 7.4, 7.75, 8.1, 8.45, 8.8, 9.2];
	// Over the sea side of the headland, in front of the tower, so the pair reads apart from the lamp.
	const MEET: Vec3 = [LAMP[0] - 60, LAMP[1] + 45, LAMP[2] + 170];
	const MET = 1.7;
	const GO = 4.8;
	const UP = 6.6;
	// The spark comes in low over the water from the right of the frame.
	const sea: Vec3 = [-2350, 110, 1650];
	const flight = new Line(arcPts(MEET, [lanterns[0]![0] - 40, lanterns[0]![1] + 10, lanterns[0]![2] + 60], 260, 12));
	const climb = new Line([flight.at(1), ...lanterns]);
	const climbAt = (s: number): Vec3 => {
		// From lantern to lantern on the beat each one lights: a quick hop, a breath beside it.
		let i = 0;
		while (i < lit.length - 1 && s >= lit[i + 1]! - 0.3) i++;
		const t0 = i === 0 ? UP : lit[i - 1]!;
		const t1 = lit[i]!;
		const a = climb.pts[i]!;
		const b = climb.pts[i + 1]!;
		const u = outCubic(clamp((s - t0) / Math.max(t1 - t0 - 0.05, 0.1)));
		const p = lerp3(a, b, u);
		return [p[0], p[1] + Math.sin(Math.PI * u) * 25 + 8, p[2]];
	};
	/** Where the pair's centre is at s: meeting, circling at the meet, flying to the mountain, climbing. */
	const centre = (s: number): Vec3 => {
		if (s < GO) return MEET;
		if (s < UP) return flight.at(smooth(GO, UP, s));
		return climbAt(s);
	};
	// The reunion, on the score: at MET (its pulse) the spark stops short, a few lengths off, unsure; at TOUCH (the
	// shimmer) it rushes in, the two flare, and it circles the elder, quick at first and slowing until they leave.
	// The elder barely moves: it waits, steady.
	const TOUCH = MET + 0.6;
	const toSea = norm3([sea[0] - MEET[0], sea[1] - MEET[1], sea[2] - MEET[2]]);
	const SHORT: Vec3 = [MEET[0] + toSea[0] * 46, MEET[1] + toSea[1] * 46 + 4, MEET[2] + toSea[2] * 46];
	const a0 = Math.atan2(toSea[2], toSea[0]);
	const turn = (s: number) => {
		const t = Math.max(s - TOUCH, 0);
		return a0 + 1.3 * t + 1.6 * (1 - Math.exp(-t * 1.8));
	};
	const S = (s: number): Vec3 => {
		if (s < MET) {
			// In from the sea, overshooting its stop a little and settling back.
			const u = clamp(spring(s - 0.1, 5.5, 0.55), 0, 1.15);
			return lerp3(sea, SHORT, u);
		}
		const c = centre(s);
		const r = s < GO ? 20 : lerp(20, 8, smooth(GO, UP, s));
		const a = turn(s);
		const orb: Vec3 = [c[0] + Math.cos(a) * r, c[1] + Math.sin(a * 0.5) * 3, c[2] + Math.sin(a) * r];
		// Hesitating: it hangs where it stopped, edging forward and back.
		const edge = 5 * Math.sin((s - MET) * 9) * Math.exp(-(s - MET) * 2);
		const wait: Vec3 = [SHORT[0] - toSea[0] * edge, SHORT[1] + Math.sin((s - MET) * 5) * 1.5, SHORT[2] - toSea[2] * edge];
		return lerp3(wait, orb, clamp(spring(s - TOUCH + 0.12, 9, 0.5), 0, 1.15));
	};
	const E = (s: number): Vec3 => {
		if (s < MET) {
			const u = smooth(0.6, MET, s);
			return lerp3(LAMP, MEET, u);
		}
		const c = centre(Math.max(s - 0.12, 0));
		const r = s < GO ? 4 * smooth(TOUCH, TOUCH + 0.6, s) : lerp(4, 8, smooth(GO, UP, s));
		const a = turn(s) + Math.PI;
		return [c[0] + Math.cos(a) * r, c[1] - Math.sin(a * 0.5) * 1.5, c[2] + Math.sin(a) * r];
	};
	const keys = [
		// From over the sea, a little above the headland's crown: the tower on its rock, the mountain behind.
		K(0, [-3700, 330, 1900], [LAMP[0], LAMP[1] + 30, LAMP[2]], 38),
		// Held through the reunion, a slow push in on a longer lens: the two lights against the tower and the mountain.
		K(2.2, [-3520, 310, 1740], [MEET[0] + 10, MEET[1] + 20, MEET[2] - 10], 32),
		K(4.4, [-3380, 300, 1640], [MEET[0] + 20, MEET[1] + 24, MEET[2] - 30], 28),
		K(6.2, [-3000, 420, 1300], [-200, 420, -300], 46),
		K(9.5, [-2100, 700, 900], [40, 760, -900], 44),
		K(30, [-1900, 760, 800], [40, 820, -1000], 44),
	];
	let right: Vec3 = [1, 0, 0];
	return {
		hint: 'The lights follow your pointer',
		// Out of the desktop's screen: the spark, coming home over the sea.
		enter: { kind: 'match', at: (s) => S(s), seconds: 1.8 },
		// Up from the top lantern, to dusk on the hilltop.
		out: (s) => centre(s),
		camera(c) {
			const cam = frame(c, path(keys, c.s), 0, 0.0012);
			const f = norm3([cam.at[0] - cam.eye[0], 0, cam.at[2] - cam.eye[2]]);
			right = [-f[2], 0, f[0]];
			return cam;
		},
		frame(c) {
			const { s, b } = c;
			lean.step(c, 0.8);
			const L = s < GO ? 10 : 30;
			const lp = (q: Vec3): Vec3 => [q[0] + right[0] * lean.x * L, q[1] + lean.y * L, q[2] + right[2] * lean.x * L];
			// The lamp gives its light back to the elder as it leaves, and keeps a little for the house.
			const out = smooth(0.6, MET, s);
			b.tower(TOWER, TOWER_H, TOWER_R, 0, ELDER, 1.3 - 0.8 * out);
			const far = smooth(GO, UP + 1, s);
			// Reunion: the two lights brighten as they meet and pulse together while they circle.
			const joy = smooth(TOUCH - 0.15, TOUCH + 0.3, s) * (1 - smooth(GO, GO + 1, s));
			const flare = s > TOUCH ? 0.8 * Math.exp(-(s - TOUCH) * 3) : 0;
			const pulse = 1 + flare + 0.2 * joy * Math.max(0, Math.sin((s - TOUCH) * 3));
			const size = lerp(1, 3.2, far);
			elder(b, lp(E(s)), s, (0.9 + 0.3 * joy) * pulse, lerp(lerp(5, 11, out), 26, far));
			spark(b, lp(S(s)), s, (1.2 + 0.4 * joy) * pulse, 8 * size, trail((t) => lp(S(t)), s, 0.6, 0.03));
			lanterns.forEach((p, i) => {
				const t = lit[i]!;
				const on = spring(s - t, 10, 0.5);
				if (on <= 0) return;
				const flick = 0.92 + 0.08 * Math.sin(s * 7 + i * 3) * Math.sin(s * 3.1 + i);
				b.glow(p, 4, WARM, 3 * clamp(on, 0, 1.4) * flick);
				b.glow([p[0], p[1] - 3, p[2]], 12, BLAZE, 0.9 * clamp(on) * flick);
				b.light(p, BLAZE, 260 * clamp(on) * flick, 12);
				// They light in pairs of flashes: one from each light.
				sfx.at(`l${i}`, s, t, 'ignite', i === lanterns.length - 1 ? 0.9 : 0.5, p);
			});
			sfx.at('home', s, 0.2, 'swish', 0.35, sea);
			sfx.at('meet', s, MET, 'pulse', 0.7, MEET);
			sfx.at('joy', s, MET + 0.6, 'shimmer', 0.5, MEET);
			sfx.at('go', s, GO, 'whoosh', 0.4, MEET);
			return base({
				region: 'canyon',
				terrain: COAST,
				// Golden hour from behind the eye's left shoulder: the terraces and the tower take the gold.
				sun: sunAt(238, 7),
				sunAmt: 1.05,
				sunTint: [1, 0.86, 0.66],
				exposure: 5.4,
				clouds: { bottom: 3200, top: 4200, coverage: 0.26, density: 0.6, kind: 0, wind: [4, -2] },
				water: SEA,
				fog: 0.00005,
				fogH: 600,
				grade: LOOK.descent,
				tint: [1.04, 0.99, 0.93],
				sat: 1.12,
				contrast: 0.36,
				vignette: 0.55,
				rays: 0.4,
				bloom: 0.09,
				flare: 0.5,
			});
		},
	};
}

// ---------------------------------------------------------------------------------------------------------------
// 8. end: up past sunset to the edge of space; the title and the command.

/** A beat's text with `*words*` marked hot, as HTML (for a scene that shows its own caption). */
function captionWords(text: string): string {
	return text
		.split(/(\*[^*]+\*)/)
		.filter(Boolean)
		.map((p) => (p.startsWith('*') && p.endsWith('*') ? `<em>${esc(p.slice(1, -1))}</em>` : esc(p)))
		.join('');
}

/** The end's typing (0.3 to 1.5 s) and the score's ticks its cursors blink on, in seconds after the chapter lands. */
const KEYS_END = keysAt(0.3, 1.5);
const TICKS_END = [0, 12.5, 13.5, 14.5, 17.0] as const;

function endScene(env: Env): Scene {
	const sfx = new Sfx(env);
	const ui = new Ui(env.layer);
	const cmd = 'curl -fsSL https://ix.dev/blaze | sh';
	const hello = env.texts.hello ?? 'hello, world';
	const beat = env.beats[env.beats.length - 1];
	const line = beat ? captionWords(beat.text) : '';
	const tagline = env.texts.tagline ?? '';
	// Dusk on the hilltop above the terraces: a new cursor types the first program, and a new small spark is born;
	// yours is now the steady light beside it; the old elder keeps the lamp far below.
	const typed = ui.label('fl-hello', '<span class="hw"><span class="t"></span><span class="k"></span><span class="r"></span></span>');
	const hw = typed.el.querySelector<HTMLElement>('.hw')!;
	const caret = typed.el.querySelector<HTMLElement>('.k')!;
	const card = ui.label(
		'fl-end',
		`<div class="fl-end-t">blaze</div>` +
			(line ? `<p class="fl-end-l">${line}</p>` : '') +
			(tagline ? `<p class="fl-end-g">${esc(tagline)}</p>` : '') +
			`<div class="fl-end-cmd"><span class="fl-end-pr" aria-hidden="true">$</span><code>${esc(cmd)}</code><span class="fl-end-k" aria-hidden="true"></span><button type="button" class="fl-act fl-copy" data-act="copy">Copy</button></div>` +
			`<div class="fl-end-acts"><button type="button" class="fl-act" data-act="replay">Watch again</button><button type="button" class="fl-act" data-act="read">Read the page</button><a class="fl-act" href="https://github.com/indexable-inc/blaze" target="_blank" rel="noopener noreferrer">GitHub</a></div>`,
	);
	const endCaret = card.el.querySelector<HTMLElement>('.fl-end-k')!;
	card.pin = true;
	card.el.addEventListener('click', async (e) => {
		const btn = (e.target as HTMLElement).closest<HTMLElement>('[data-act]');
		if (!btn) return;
		e.stopPropagation();
		const act = btn.dataset.act;
		if (act === 'replay') env.actions.replay();
		else if (act === 'read') env.actions.read();
		else if (act === 'copy' && (await env.actions.copy(cmd))) {
			env.cue('tick', 0.6);
			btn.textContent = 'Copied';
			setTimeout(() => (btn.textContent = 'Copy'), 1600);
		}
	});
	card.el.addEventListener('pointerdown', (e) => e.stopPropagation());
	const lean = new Lean(env);
	const BORN = 1.9;
	const PULL = 4.5;
	// "Go make the next one.": both themes land with the score's biggest BOOM, and the eye is far above the world.
	const NEXT = 5.0;
	const MORE = 6.2;
	const top = TERRACES[TERRACES.length - 1]!;
	// The lights hang above the top terrace, high enough to see the coast and the lamp over the hill's shoulder.
	const HILL: Vec3 = [top[0], top[3] + 60, top[1]];
	// Toward the coast and the headland, far below.
	const toSea = norm3([HEADLAND[0] - HILL[0], 0, HEADLAND[1] - HILL[2]]);
	const side: Vec3 = [-toSea[2], 0, toSea[0]];
	const at = (a: number, s: number, u: number): Vec3 => [HILL[0] + toSea[0] * a + side[0] * s, HILL[1] + u, HILL[2] + toSea[2] * a + side[2] * s];
	const born = at(0, 0.55, 0.4);
	const yours = (s: number): Vec3 => at(Math.sin(s * 0.6) * 0.06, -0.6 + Math.sin(s * 0.47) * 0.05, 0.85 + Math.sin(s * 1.1) * 0.05);
	const baby = (s: number): Vec3 => {
		const t = Math.max(s - BORN, 0);
		// Startled at birth, a hop; then it looks at the bigger light, and goes to it, clumsy.
		const hop = 0.25 * Math.exp(-(((t - 0.25) / 0.16) ** 2));
		const go = spring(t - 1.2, 7, 0.35) * 0.45;
		return [born[0] + (yours(s)[0] - born[0]) * go, born[1] + hop + 0.04 * Math.sin(t * 2.6) + (yours(s)[1] - born[1]) * go * 0.6, born[2] + (yours(s)[2] - born[2]) * go];
	};
	// Pairs of lights waking across the night side of the world, from the hill outward.
	const pairs = (() => {
		const r = rng(2026);
		return Array.from({ length: 46 }, (_, i) => {
			const d = 18000 + (i / 46) ** 1.4 * 320000 + r() * 8000;
			return { x: (r() - 0.5) * d * 1.1, d, t: NEXT + 0.5 + i * 0.13 + r() * 0.1, a: r() * Math.PI * 2 };
		});
	})();
	let now = 0;
	let eyeNow: Vec3 = [0, 0, 0];
	let right: Vec3 = [1, 0, 0];
	return {
		hint: 'The spark follows your pointer',
		// The pair at the top lantern at golden hour become yours on the hilltop at dusk.
		enter: { kind: 'match', at: (s) => yours(s), seconds: 2.2 },
		get ownsCaption() {
			return now >= NEXT - 0.1;
		},
		camera: (c) => {
			const s = c.s;
			if (s < NEXT) {
				// Close on the two lights, the coast and the lighthouse far below beyond them; from PULL the eye draws back
				// and up, faster and faster.
				const k = smooth(PULL, NEXT, s) ** 2;
				const back = lerp(2.6, 2600, k);
				const lift = lerp(0.9, 1800, k);
				const eye: Vec3 = [HILL[0] - toSea[0] * back + side[0] * 0.25, HILL[1] + lift, HILL[2] - toSea[2] * back + side[2] * 0.25];
				const tgt = at(lerp(0, 600, k), 0, lerp(0.15, -200, k));
				const breath = Math.sin((s * 2 * Math.PI) / 5.6) * 0.03;
				eyeNow = [eye[0], eye[1] + breath, eye[2]];
				const f = norm3([tgt[0] - eye[0], 0, tgt[2] - eye[2]]);
				right = [-f[2], 0, f[0]];
				return { eye: eyeNow, at: tgt, fov: (c.portrait ? 52 : 40) * DEG, roll: 0 };
			}
			// The world from above, on the night side: the pull-back goes on to the planet's curve.
			const k = outCubic(clamp((s - NEXT) / 7)) * 0.85 + 0.15 * smooth(NEXT, NEXT + 7, s);
			const y = lerp(5200, 41000, k);
			const dip = Math.acos(6360 / (6360 + y / 1000));
			const look = lerp(-0.6, -dip + 0.05, outCubic(clamp((s - NEXT) / 4)));
			const z = -(s - NEXT) * 120;
			const fov = (c.portrait ? 62 : 50) * DEG;
			eyeNow = [0, y, z];
			return { eye: eyeNow, at: [0, y + Math.tan(look) * 100000, z - 100000], fov, roll: 0 };
		},
		frame(c) {
			const { s, b } = c;
			now = s;
			const space = s >= NEXT;
			// The typing, on the score's keystrokes; the caret blinks on its ticks.
			const n = Math.round((typedBy(KEYS_END, s) / KEYS_END.length) * hello.length);
			for (let i = 0; i < KEYS_END.length; i++) sfx.at(`k${i}`, s, KEYS_END[i]!, 'key', 0.7);
			typed.put('.t', hello.slice(0, n)).put('.r', hello.slice(n));
			const typing = s > 0.3 && s < 1.55;
			caret.style.opacity = typing || (s > 1.5 && s < 1.6) || blinkOn(TICKS_END, s) ? '1' : '0';
			const glow = smooth(1.45, 1.6, s);
			const fall = clamp((s - 1.55) / (BORN - 1.55)) ** 2;
			hw.style.transform = `scale(${(1 - fall * 0.985).toFixed(4)}, ${(1 - fall * 0.9).toFixed(4)})`;
			hw.style.textShadow = glow > 0 ? `0 0 ${(4 + 18 * glow).toFixed(1)}px rgba(255,170,90,${(0.9 * glow).toFixed(2)}), 0 0 ${(30 * glow).toFixed(1)}px rgba(255,120,40,${(0.6 * glow).toFixed(2)})` : '';
			hw.style.color = glow > 0 ? `rgb(255, ${Math.round(lerp(237, 214, glow))}, ${Math.round(lerp(226, 170, glow))})` : '';
			typed.at3(c, born, s < BORN && !space ? 1 : 0, 'c', 0);
			typed.flag('typing', typing);
			lean.step(c, 0.35);
			const lp = (q: Vec3): Vec3 => [q[0] + right[0] * lean.x * 0.4, q[1] + lean.y * 0.4, q[2] + right[2] * lean.x * 0.4];
			// The BOOM: the whole frame swells, the biggest of the four.
			const boom = s >= NEXT ? Math.exp(-(s - NEXT) * 3) : 0;
			if (!space) {
				// Your spark, now the steady one; the new one born from the words; the old elder in the lamp below.
				// At this range the lights are as small as the dawn's (a few metres off): their place, not their glare.
				// It answers the new one when it comes close: a warm swell, once, then steady again.
				const greet = Math.exp(-(((s - BORN - 1.7) / 0.4) ** 2));
				elder(b, yours(s), s, 1 + 0.35 * greet, 0.15);
				if (s >= BORN) spark(b, lp(baby(s)), s, clamp(spring(s - BORN, 10, 0.4), 0, 1.3), 0.07, trail((t) => lp(baby(t)), s, 2, 0.03));
				b.tower(TOWER, TOWER_H, TOWER_R, 0, ELDER, 1.2);
				elder(b, LAMP, s, 1, 9);
				sfx.at('born', s, BORN, 'ignite', 0.55, born);
				sfx.at('pull', s, PULL, 'rise', 0.6);
			} else {
				// On the night side, lights wake in pairs, outward from where the hill was.
				const ground = (x: number, z: number): Vec3 => {
					const dx = x - eyeNow[0];
					const dz = z - eyeNow[2];
					return [x, -6360000 + Math.sqrt(Math.max(6360000 ** 2 - dx * dx - dz * dz, 0)) + 50, z];
				};
				for (const p of pairs) {
					const on = clamp(spring(s - p.t, 9, 0.5), 0, 1.3);
					if (on <= 0) continue;
					const sep = p.d * 0.004;
					const z = -p.d;
					const r = p.d * 0.0016;
					const twin = clamp(spring(s - p.t - 0.18, 9, 0.5), 0, 1.3);
					b.glow(ground(p.x - Math.cos(p.a) * sep, z - Math.sin(p.a) * sep), r, WARM, 2.2 * on);
					if (twin > 0) b.glow(ground(p.x + Math.cos(p.a) * sep, z + Math.sin(p.a) * sep), r * 0.7, ELDER, 1.6 * twin);
				}
			}
			// The card: the title and the line on the BOOM, then the tagline, the install line and its cursor.
			card.flag('on', space);
			card.flag('more', s >= MORE);
			card.at(c.w / 2, c.portrait ? c.h * 0.36 : c.h * 0.42, space ? 1 : 0, 'c');
			// The cursor after the install line: steady until the score's last ticks, which it blinks on, then on its own.
			endCaret.style.opacity = (s < 12.5 && s >= MORE) || blinkOn(TICKS_END, s) || (s > 18 && s % 1 < 0.5) ? '1' : '0';
			sfx.at('title', s, NEXT, 'impact', 1);
			ui.settle(c);
			if (!space) {
				const dusk = smooth(0, PULL, s);
				// Under the cut in, a time-lapse: the golden hour of the place before sinks to dusk in a breath.
				const lapse = 1 - smooth(-1.4, 0, s);
				return base({
					region: 'canyon',
					terrain: COAST,
					// Dusk: the sun just down behind the sea, the sky still lit, the lamp below already the brightest thing.
					sun: sunAt(238, s < 0 ? lerp(-0.8, 7, lapse) : lerp(-0.8, -3, dusk)),
					sunAmt: lerp(0.4, 1, lapse),
					sunTint: [1, lerp(0.7, 0.85, lapse), lerp(0.55, 0.7, lapse)],
					exposure: lerp(lerp(2.4, 3.2, dusk), 5.4, lapse),
					clouds: { bottom: 3200, top: 4200, coverage: 0.2, density: 0.6, kind: 0, wind: [4, -2] },
					water: SEA,
					fog: 0.00005,
					fogH: 600,
					stars: 0.01 * dusk,
					grade: mixGrade(LOOK.blue, LOOK.descent, lapse),
					tint: [1.02, 0.96, 1.02],
					sat: 1.05,
					contrast: 0.24,
					vignette: 0.6,
					rays: 0,
					bloom: 0.1,
					flare: 0.5,
				});
			}
			const up = smooth(NEXT, NEXT + 7, s);
			return base({
				region: 'space',
				// The sun well under the far edge: only the high air is still lit, a thin blue line with a trace of ember.
				sun: sunAt(0, -12),
				sunAmt: 1,
				exposure: lerp(16, 30, up) * (1 + 1.2 * boom),
				clouds: { bottom: 1100, top: 2300, coverage: 0.55, density: 1, kind: 0, wind: [6, -2] },
				stars: lerp(0.004, 0.05, up),
				grade: LOOK.end,
				tint: [1, 0.99, 1.02],
				sat: 1.12,
				contrast: 0.2,
				vignette: 0.6,
				rays: 0,
				bloom: 0.09 + 0.1 * boom,
			});
		},
	};
}

/** The film's lands (scripts/film-land.ts draws one by its index here). */
export const LANDS: Terrain[] = [COAST, VALLEY, RANGE, ARCHIPELAGO];
/** The land of each scene that has one, for the player to have it baked before its chapter (`Gpu.prepare`). */
export const LAND_OF: Record<string, Terrain | undefined> = { fork: COAST, comet: VALLEY, spire: RANGE, peaks: ARCHIPELAGO, descent: COAST, end: COAST };

export const SCENES: Record<string, (env: Env) => Scene> = {
	dawn: dawnScene,
	fork: forkScene,
	comet: cometScene,
	spire: spireScene,
	storm: stormScene,
	peaks: peaksScene,
	descent: descentScene,
	end: endScene,
};

/**
 * What the scene's sound hears: the bridge from the picture's numbers to sound.ts.
 *
 * `Listener.hear(frame, input, view, stepT)` is called once per rendered frame with the frame mount.ts just drew. It
 * gives back a `SoundFrame` (sound.ts) and the instants (`Cue`s) that happened since the last call. Everything it
 * reads is the picture's own, so the same numbers that move the picture move the sound:
 * - the bones the story posed (the characters' parts are where their bone puts them, rig.ts; the world's things and the
 *   birds are moved by their bone from where they were built): where the robot and the fox are and how fast their parts move, each robot sole
 *   (a foot that was swinging and stops is a footfall, on stone or grass by `slabAt`), the fox's head (where its voice
 *   comes from), the reels' angle, the needles, the kettle's lid, the birds leaving and coming back to their perch;
 * - the `lit` slots: the fire, the machine's lamps one by one, the stove, the tail flame, the post lamp, the sparks
 *   from the stack; and the spark's card on the cable;
 * - the shader's gust field (a twin of `gustWide` in shaders.wgsl.ts) sampled over the grass and the tree's crown,
 *   and its lamp panel's blink (a twin of material 12);
 * - where each source is, in the world, heard from the head the view the frame was drawn with stands for (space.ts:
 *   on the view's axis, ears on the camera's right), and how much of it the solid things hide from that head.
 * - the simulation's key landings (story.ts `cues`, behave.ts emits them): each told ahead of the instant the hand
 *   lands (which hand; none for a line's Enter), so each key is played at its own instant, a frame step's sampling
 *   (1/12 s) never smears the rhythm; placed at the landing hand.
 * - the simulation's fox (behave.ts `Fox`): each paw set down (on a slab, in grass or in a puddle, by where it lands
 *   and the puddles' fill) and each of its moments with a voice (`FoxAct`: a yawn, a sniff, a breath asleep...). These
 *   happen between two steps of the pose; each is played one step's length after its instant on the simulation's
 *   clock, so they keep their own spacing (a trot's four paws, a yawn's parts) and none is ever ahead of the picture.
 * - the firebox's burner lit by the story (behave.ts `Igniter`): told as the gas opens, with its igniter's ticks and
 *   its catch on the lighting's own clock, played from the door the same way.
 *
 * `heroEar(figure)` is the page's side: the speaker keys (every `button.print-sound` on the page), the first click or
 * tap on the scene that starts the sound, the choice remembered for the visit (sessionStorage `bz.sound`), the tab
 * hidden, the reader's presence (how much of the scene is on the screen, from the scroll: leaving it is a crossfade),
 * and a `hero-sound` event on the figure for client/home.ts to count. The AudioContext is made only inside a gesture.
 */
import { getSharedAudioWorld } from '../audio-world';
import { RIG } from './actors';
import { type Frame, type View } from './engine';
import { cameraAxes } from './frames';
import { type M4, type V3, clamp, dot, smooth, sub, xform } from './math';
import { ABONE, RB } from './rig';
import { CLEAR, DAY, hour } from './sky';
import type { Beat, SimEvent } from './behave';
import type { ActCue, HeroSound, KeyCue, SoundFrame, SoundKind } from './sound';
import { type Head, type Spot, headOf, occlusion, spotOf } from './space';
import { type Input, cues as simCues } from './story';
import { inWater } from './water';
import { BONE, FLOOR, KETTLE_SPOUT, KEYS, PLACES, PUDDLES, ROBOT, SCREEN, SOLIDS, STOVE, TREE, WORKS, grows, slabAt } from './world';

/**
 * The thorn scene's beats that are heard (played as these cues); the others are silent: the paw shaken,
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

export type Cue = { kind: SoundKind; at: Spot; strength: number; to?: Spot; key?: KeyCue; act?: ActCue };
/** What stands between a source and the head: the solid things a metre high or more (the machine, cabinets, trees). */
export const BLOCKERS = SOLIDS.filter((s) => s.h >= 1);
/** The head a view stands for (space.ts), round the robot's place. */
export const headFor = (view: View): Head => headOf(view.centre, cameraAxes(view.yaw, view.pitch), view.halfH, ROBOT);
/** The simulation's instants between two of its seconds (story.ts `cues`; a script passes its own). */
export type Instants = (from: number, to: number) => readonly SimEvent[];
export type ViewNow = View & { internal: [number, number] };

const wrap = (t: number) => ((t % DAY) + DAY) % DAY;
const fract = (x: number) => x - Math.floor(x);
const f32 = Math.fround;

// ---- twins of the shader's noise, gust field and lamp panel (shaders.wgsl.ts), in 32-bit floats like the GPU ----
function hash21(px: number, py: number): number {
	let qx = f32(fract(f32(px * 123.34)));
	let qy = f32(fract(f32(py * 456.21)));
	const d = f32(f32(qx * f32(qx + 45.32)) + f32(qy * f32(qy + 45.32)));
	qx = f32(qx + d);
	qy = f32(qy + d);
	return fract(f32(qx * qy));
}
function vnoise(px: number, py: number): number {
	const ix = Math.floor(px);
	const iy = Math.floor(py);
	const fx = px - ix;
	const fy = py - iy;
	const ux = fx * fx * (3 - 2 * fx);
	const uy = fy * fy * (3 - 2 * fy);
	const a = hash21(ix, iy) + (hash21(ix + 1, iy) - hash21(ix, iy)) * ux;
	const b = hash21(ix, iy + 1) + (hash21(ix + 1, iy + 1) - hash21(ix, iy + 1)) * ux;
	return a + (b - a) * uy;
}
const sstep = (a: number, b: number, x: number) => {
	const t = clamp((x - a) / (b - a));
	return t * t * (3 - 2 * t);
};
/**
 * The gust at ground point (x, z) at second `t`, `lag` seconds late, its front rising over `edge` of the way between
 * fronts, the wind going `dir` ([x, z], unit): shaders.wgsl.ts `gustWide`. The grass is `gustWide(p, 0, 0.07)`, the
 * canopy `gustWide(p, 0.7, 0.22)`.
 */
export function gustWide(x: number, z: number, t0: number, lag: number, edge: number, dir: readonly [number, number]): number {
	const t = t0 - lag;
	const along = x * dir[0] + z * dir[1];
	const across = x * -dir[1] + z * dir[0];
	const s = (along - t * 2.7) / 19 + 0.09 * Math.sin(across * 0.31 + t * 0.2) + 0.5;
	const u = fract(s);
	const front = sstep(1, 1 - edge, u) * Math.exp(-Math.max(1 - edge - u, 0) * 5.5) * (0.6 + 0.4 * vnoise(across * 0.35, Math.floor(s)));
	const n = vnoise(along * 0.3 - t * 0.75, across * 0.16 + t * 0.05);
	return clamp(front * 1.1 + 0.45 * sstep(0.5, 0.85, n));
}
/** The lamp panel on the second cabinet (world.ts `cabinets`, `param: (5 << 4) | 6`): 8 columns, 6 rows. */
const PANEL_CELLS = Array.from({ length: 48 }, (_, i) => hash21((i % 8) + 3.1, Math.floor(i / 8) + 3.1));
const panelOn = (h: number, t: number) => fract(h * 7 + Math.floor(t * (0.5 + h)) * 0.37) >= 0.45;

// ---- reading bones ----
const lift = (m: M4 | undefined, p: V3) => (m ? xform(m, p) : p);
/** How much two poses of a bone differ: the sum of the changes of its matrix's entries. */
function moved(a: M4 | undefined, b: M4 | undefined): number {
	if (!a || !b) return 0;
	let s = 0;
	for (let i = 0; i < 16; i++) s += Math.abs(a[i] - b[i]);
	return s;
}
/** The angle a bone turns about z (the reels, the needles), or about y (the cup spinner vane). */
const zAngle = (m: M4 | undefined) => (m ? Math.atan2(m[1], m[0]) : 0);
const yAngle = (m: M4 | undefined) => (m ? Math.atan2(m[2], m[0]) : 0);
const wrapAngle = (a: number) => Math.atan2(Math.sin(a), Math.cos(a));
const ROOF_POS: V3 = [WORKS.roof.x, FLOOR + WORKS.roof.len, WORKS.roof.z];
const SPINNER_POS: V3 = [WORKS.spinner.x, FLOOR + WORKS.spinner.len, WORKS.spinner.z];

/** The panel cabinet's lamps: beside the tape unit (world.ts `CABS[1]`). */
const PANEL: V3 = [PLACES.reels[1][0] + 1.0, 1.55, PLACES.reels[1][2]];
const REELS: V3 = [(PLACES.reels[0][0] + PLACES.reels[1][0]) / 2, PLACES.reels[0][1], PLACES.reels[0][2]];
/** Where the tree's crown stands, a few points across it. */
const CROWN: [number, number][] = [
	[TREE[0], TREE[2]],
	[TREE[0] - 2.2, TREE[2] + 0.8],
	[TREE[0] + 1.6, TREE[2] - 0.6],
	[TREE[0] - 0.8, TREE[2] - 1.8],
];
/** The grass the gust is listened for in: a grid over the clearing. */
const FIELD: [number, number][] = [];
for (let x = -7; x <= 4.6; x += 1.16) for (const z of [-0.6, 1.4, 3.4, 5]) FIELD.push([x, z]);

/** Where a bone's own point `p` is in the world, or nowhere when the frame has no such bone. */
const pointOf = (b: M4[], bone: number, p: V3 = [0, 0, 0]): V3 | null => (b[bone] ? xform(b[bone], p) : null);
const SOLES = [ABONE.robotFootL, ABONE.robotFootR];
const HANDS = [ABONE.robotForeL, ABONE.robotForeR];

/** A point that lands: moving, then still. Fires once each time it comes to rest after moving fast enough. */
class Lander {
	private pos: V3 | null = null;
	private vy = 0;
	private moving = false;
	constructor(
		private readonly go: number,
		private readonly rest: number,
	) {}
	/** The point at this step and the step's length; the impact speed (m/s) when it just landed, else 0. */
	step(p: V3 | null, dt: number): number {
		if (!p || !this.pos || dt <= 0) {
			this.pos = p;
			this.moving = false;
			return 0;
		}
		const d = sub(p, this.pos);
		const speed = Math.hypot(d[0], d[1], d[2]) / dt;
		const vy = d[1] / dt;
		this.pos = p;
		let hit = 0;
		if (speed > this.go) this.moving = true;
		else if (this.moving && speed < this.rest) {
			this.moving = false;
			hit = Math.max(-this.vy, 0) + 0.3 * this.go;
		}
		this.vy = vy;
		return hit;
	}
	reset() {
		this.pos = null;
		this.moving = false;
	}
}

type Snap = {
	t: number;
	lit: number[];
	needles: number[];
	needleV: number[];
	reel: number;
	vane: number;
	lid: number;
	birds: (V3 | null)[];
	spark: boolean;
	bones: M4[];
};

export class Listener {
	private prev: Snap | null = null;
	private reels = 0;
	private spinnerSpeed = 0;
	private lastTime = Number.NaN;
	private lastPointer: V3 = [0, -50, 0];
	private brush = 0;
	private panel: boolean[] = [];
	private robotMove = 0;
	private foxMove = 0;
	private readonly soles = SOLES.map(() => new Lander(0.25, 0.04));
	/**
	 * The simulation's key instants already passed on (they are told ahead, and asked for again each step). Never
	 * cleared by `reset`: a landing already scheduled would play twice; a rebuilt simulation's events are new objects.
	 */
	private readonly heard = new WeakSet<SimEvent>();
	/** The splice's fizz already passed on (its `at`). */
	private fizzHeard = Number.NaN;

	/** `instants`: where the key landings come from (the page's simulation by default). */
	constructor(private readonly instants: Instants = simCues) {}

	/** Forget the past: the next call sets the baseline and reports no instants. */
	reset() {
		this.prev = null;
		this.lastTime = Number.NaN;
		this.panel = [];
		for (const l of this.soles) l.reset();
	}

	/** The head the last frame was heard from (none before the first). */
	head: Head | null = null;

	/** Where world point `p` is to the last frame's head, and how much of it is hidden. */
	spot(p: V3): Spot | null {
		return this.head ? spotOf(this.head, p, occlusion(this.head, p, BLOCKERS)) : null;
	}

	hear(f: Frame, input: Input, view: ViewNow, stepT: number): { frame: SoundFrame; cues: Cue[] } {
		// The weather mount.ts put on the frame (sky.ts `weatherAt`); fair when a frame has none (the stills).
		const weather = f.weather ?? CLEAR;
		const { right, fwd } = cameraAxes(view.yaw, view.pitch);
		const halfW = (view.halfH * view.internal[0]) / view.internal[1];
		const flat = Math.hypot(fwd[0], fwd[2]) || 1;
		const fh: V3 = [fwd[0] / flat, 0, fwd[2] / flat];
		// The picture's x (-1..1 its edges) and depth (metres past the robot along the view), for sampling the gust field.
		const screen = (p: V3) => ({ x: dot(sub(p, view.centre), right) / halfW, depth: dot(sub(p, ROBOT), fh) });
		const head = headFor(view);
		this.head = head;
		const at = (p: V3): Spot => spotOf(head, p, occlusion(head, p, BLOCKERS));
		const cues: Cue[] = [];
		const cue = (kind: SoundKind, p: V3, strength: number, to?: V3) => cues.push({ kind, at: at(p), strength, to: to ? at(to) : undefined });

		const time = f.time;
		const dtSmooth = Number.isFinite(this.lastTime) ? clamp(time - this.lastTime, 0, 0.2) : 0;
		this.lastTime = time;
		const b = f.bones;
		const L = f.lit;

		// ---- the picture's numbers this frame ----
		const robot = pointOf(b, BONE.robotBody) ?? ROBOT;
		const fox = pointOf(b, BONE.foxBody) ?? ROBOT;
		const tail = pointOf(b, BONE.foxTailTip) ?? fox;
		// The birds' bones move each bird from its perch (actors.ts `RIG.birds`), as the world's bones move things about a pivot.
		const birds = [BONE.birdA, BONE.birdB].map((k, i) => {
			const perch = RIG.birds[i]?.at;
			return perch ? pointOf(b, k, perch) : null;
		});
		let spark: V3 | null = null;
		for (let i = 0; i + 11 < f.cards.length; i += 12) {
			if (f.cards[i + 4] === 4) {
				spark = [f.cards[i], f.cards[i + 1], f.cards[i + 2]];
				break;
			}
		}
		const perched = birds.map((p, i) => {
			const home = RIG.birds[i]?.at;
			return p && home && Math.hypot(...sub(p, home)) < 0.02 ? 1 : 0;
		});

		// ---- the instants, once per step of the pose ----
		const prev = this.prev;
		if (!prev || stepT !== prev.t) {
			const snap: Snap = {
				t: stepT,
				lit: L.slice(),
				needles: [BONE.needleA, BONE.needleB, BONE.needleC].map((k) => zAngle(b[k])),
				needleV: [0, 0, 0],
				reel: zAngle(b[BONE.reelA]),
				vane: yAngle(b[BONE.spinVane]),
				lid: b[BONE.lid] ? b[BONE.lid][13] : 0,
				birds,
				spark: spark !== null,
				bones: b.slice(),
			};
			const gap = prev ? stepT - prev.t : 0;
			if (prev && gap > 0 && gap < 0.5) {
				snap.needleV = snap.needles.map((a, i) => (a - prev.needles[i]) / gap);
				this.reels = wrapAngle(snap.reel - prev.reel) / gap;
				const vb = b[BONE.spinVane];
				const vaneFitted = Boolean(vb && vb[13] > FLOOR + 0.4 && Math.hypot(vb[12] - WORKS.spinner.x, vb[14] - WORKS.spinner.z) < 0.25);
				this.spinnerSpeed = vaneFitted ? clamp(Math.abs(wrapAngle(snap.vane - prev.vane)) / (gap * 2.5)) : 0;
				const pb = prev.bones;
				const rm = moved(pb[BONE.robotBody], b[BONE.robotBody]) + moved(pb[BONE.robotHead], b[BONE.robotHead]) + 0.5 * (moved(pb[ABONE.robotForeL], b[ABONE.robotForeL]) + moved(pb[ABONE.robotForeR], b[ABONE.robotForeR]));
				this.robotMove = clamp((rm / gap) * 0.12);
				const fm = moved(pb[BONE.foxBody], b[BONE.foxBody]) + moved(pb[BONE.foxHead], b[BONE.foxHead]);
				this.foxMove = clamp((fm / gap) * 0.15);
				this.steps(prev, snap, gap, cue);
			} else this.reset();
			this.prev = snap;
			// The simulation's instants. The keys: told ahead (a hand's beat as it starts to rise; the Enter as the hand
			// goes up), so each is played at its own instant, from the hand that lands it. The fox's paws and moments:
			// told as they happen, between the last step and this one, so each is played a step's length after its
			// instant (`lag`): their spacing kept, never ahead of the picture.
			const lag = prev && gap > 0 && gap < 0.5 ? gap : 0;
			for (const e of this.instants(stepT - 0.2, stepT + 1)) {
				// (A scene's moments, `scene`, are heard only where `THORN_HEARD` gives one a sound: the other scenes' have
				// no voice here yet, by `Beat`. A night visitor's eyes, `visitor`, are silent: what is heard of it is the fox.)
				if (e.kind === 'step' || e.kind === 'splash' || e.kind === 'visitor') continue;
				if (e.kind === 'scene' && !((e.scene === 'thorn' && THORN_HEARD[e.beat]) || (e.scene === 'comfort' && e.beat === 'comfort_touch'))) continue;
				if (this.heard.has(e)) continue;
				this.heard.add(e);
				if (e.time < stepT - 0.1 - (e.kind === 'key' ? 0 : lag)) continue;
				if (e.kind === 'key') {
					const hand = e.hand ?? 1;
					const s = at(pointOf(b, HANDS[hand], [0, -RB.fore, 0]) ?? KEYS);
					cues.push({ kind: 'key', at: s, strength: e.strength, key: { hand: e.hand, delay: Math.max(0, e.time - stepT) } });
					continue;
				}
				const delay = e.time - stepT + lag;
				if (e.kind === 'igniter') {
					// The firebox's burner lit: from the door, on the lighting's own clock.
					const s = at(PLACES.door);
					cues.push({ kind: 'igniter', at: s, strength: e.strength, act: { delay, dur: e.dur, ticks: e.ticks } });
					continue;
				}
				if (e.kind === 'squirrel') {
					// The squirrel (squirrel.ts `SqSound`): from where it is, on its own clock.
					cues.push({ kind: `sq-${e.what}`, at: at([e.x, e.y + 0.1, e.z]), strength: e.strength, act: { delay, dur: e.dur } });
					continue;
				}
				if (e.kind === 'scene') {
					if (e.scene === 'comfort' && e.beat === 'comfort_touch') {
						cues.push({ kind: 'robot-chime', at: at(robot), strength: 0.9, act: { delay, dur: 0.6 } });
						continue;
					}
					// The thorn scene: the fox's voice from its head, its licks and tugs from its muzzle at the paw, the robot's
					// from where it kneels (the thorn's tink from where it lands), each on the beat's clock.
					const kind = THORN_HEARD[e.beat];
					if (!kind) continue;
					const voiced = kind === 'thorn-yelp' || kind === 'thorn-whimper';
					const s = at((voiced ? pointOf(b, BONE.foxHead) : null) ?? [e.x, FLOOR + (e.who === 'fox' ? 0.15 : 0.25), e.z]);
					cues.push({ kind, at: s, strength: e.strength, act: { delay, dur: e.dur } });
					continue;
				}
				if (e.kind !== 'fox') {
					const kind = inWater(e.x, e.z, weather.pool) ? 'paw-splash' : slabAt(e.x, e.z) ? 'paw-stone' : 'paw-grass';
					const s = at([e.x, FLOOR, e.z]);
					cues.push({ kind, at: s, strength: e.strength, act: { delay, dur: 0 } });
					continue;
				}
				// A voice comes from the head.
				const s = at(pointOf(b, BONE.foxHead) ?? [e.x, FLOOR + 0.4, e.z]);
				cues.push({ kind: e.act, at: s, strength: e.strength, act: { delay, dur: e.dur } });
			}
		}

		// The splice fizzing in the wet (sky.ts `Weather.fizz`): from the joint, each crack at its own instant.
		const fz = weather.fizz;
		if (fz && fz.at !== this.fizzHeard && weather.sinceFizz < 0.4) {
			this.fizzHeard = fz.at;
			cues.push({ kind: 'fizz', at: at(PLACES.splice), strength: fz.k, act: { delay: -weather.sinceFizz, dur: 0, ticks: fz.pops } });
		}

		// ---- the lamp panel blinks on the smooth clock ----
		const panelLit = 0.35 + 0.65 * clamp(L[15] ?? 0.3);
		PANEL_CELLS.forEach((h, i) => {
			const lit = panelOn(h, time);
			if (this.panel[i] === false && lit && h < 0.1) cue('relay', PANEL, panelLit);
			this.panel[i] = lit;
		});

		// ---- the wind: the gust field over the grass, the tree's crown, the pointer brushing through ----
		let sum = 0;
		let sumX = 0;
		let near = 0;
		let nearW = 0;
		const thirds: [number, number, number] = [0, 0, 0];
		const counts = [0, 0, 0];
		const mids = [0, 0, 0, 0, 0, 0];
		for (const [x, z] of FIELD) {
			const g = gustWide(x, z, time, 0, 0.07, weather.windDir);
			const s = screen([x, 0, z]);
			if (Math.abs(s.x) > 1.25) continue;
			sum += g;
			sumX += g * s.x;
			const k = s.x < -0.33 ? 0 : s.x > 0.33 ? 2 : 1;
			thirds[k] += g;
			counts[k]++;
			mids[2 * k] += x;
			mids[2 * k + 1] += z;
			const w = Math.exp(-Math.max(0, s.depth + 1) * 0.5);
			near += g * w;
			nearW += w;
		}
		const n = counts[0] + counts[1] + counts[2] || 1;
		let canopy = 0;
		for (const [x, z] of CROWN) canopy += gustWide(x, z, time, 0.7, 0.22, weather.windDir) / CROWN.length;
		const ptr = input.pointer;
		if (dtSmooth > 0 && ptr[1] > -10 && this.lastPointer[1] > -10) {
			const speed = Math.hypot(ptr[0] - this.lastPointer[0], ptr[2] - this.lastPointer[2]) / dtSmooth;
			const want = clamp(speed / 3) * clamp(input.push * 2) * (grows(ptr[0], ptr[2]) ? 1 : 0.3);
			this.brush += (want - this.brush) * (1 - Math.exp(-dtSmooth / 0.08));
		} else this.brush *= 0.9;
		this.lastPointer = ptr;

		// ---- the hour ----
		const d = wrap(stepT);
		const { night } = hour(d);
		const dn = d > 36 ? d - DAY : d;

		const rb = b[BONE.roofSheet];
		const roofStands = Boolean(rb && rb[13] > FLOOR + 0.5 && Math.hypot(rb[12] - WORKS.roof.x, rb[14] - WORKS.roof.z) < 0.25);

		const sf: SoundFrame = {
			time,
			hour: d / DAY,
			night,
			dawn: smooth(53, 57, d) * (1 - smooth(64, 70, d)),
			noon: Math.exp(-(((dn - 8) / 7) ** 2)),
			dusk: smooth(18, 25, d) * (1 - smooth(36, 42, d)),
			wind: input.wind,
			gust: sum / n,
			gustX: sum > 1e-3 ? sumX / sum : 0,
			gusts: [thirds[0] / (counts[0] || 1), thirds[1] / (counts[1] || 1), thirds[2] / (counts[2] || 1)],
			near: nearW > 0 ? near / nearW : 0,
			canopy,
			canopyAt: at([TREE[0] - 0.5, 6, TREE[2] + 0.5]),
			// Each third's middle, a metre up (the air over the grass; nothing hides a wind).
			winds: [0, 1, 2].map((k) => spotOf(head, counts[k] ? [mids[2 * k] / counts[k], FLOOR + 1, mids[2 * k + 1] / counts[k]] : ROBOT)) as [Spot, Spot, Spot],
			brush: this.brush,
			brushAt: at(ptr[1] > -10 ? ptr : ROBOT),
			fires: [
				{ ...at(PLACES.door), level: L[0] ?? 0 },
				{ ...at([STOVE[0], STOVE[1] + 0.3, STOVE[2]]), level: L[10] ?? 0 },
				{ ...at(tail), level: L[11] ?? 0 },
			],
			embers: L[1] ?? 0,
			spark: { ...at(spark ?? SCREEN), level: spark ? 1 : 0 },
			power: clamp(L[0] ?? 0),
			reels: this.reels,
			lamp: L[8] ?? 0,
			robot: { ...at(robot), move: this.robotMove },
			fox: { ...at(fox), move: this.foxMove },
			birds: [
				{ ...at(birds[0] ?? TREE), here: perched[0] },
				{ ...at(birds[1] ?? TREE), here: perched[1] },
			],
			at: {
				screen: at(SCREEN),
				reels: at(REELS),
				panel: at(PANEL),
				post: at(PLACES.post),
				kettle: at(KETTLE_SPOUT),
				door: at(PLACES.door),
				machine: at(PLACES.grate),
				puddle: at([PUDDLES[0].x, 0, PUDDLES[0].z]),
				pond: at([PUDDLES[1].x, 0, PUDDLES[1].z]),
			},
			weather,
			head,
			strike: weather.strike ?? null,
			works: {
				roof: roofStands,
				roofAt: at(ROOF_POS),
				spinner: this.spinnerSpeed,
				spinnerAt: at(SPINNER_POS),
			},
		};
		return { frame: sf, cues };
	}

	/** The instants between step `a` and step `b` (`gap` seconds apart). */
	private steps(a: Snap, b: Snap, gap: number, cue: (kind: SoundKind, p: V3, strength: number, to?: V3) => void) {
		const up = (i: number, level: number) => (a.lit[i] ?? 0) < level && (b.lit[i] ?? 0) >= level;
		const down = (i: number, level: number) => (a.lit[i] ?? 0) > level && (b.lit[i] ?? 0) <= level;
		const B = b.bones;

		// The fire story, as the light shows it: the spark leaves, the firebox catches, the lamps come on up the
		// machine one by one (and go off), the first sparks leave the stack.
		if (b.spark && !a.spark) cue('spark', SCREEN, 1);
		if (up(0, 0.15)) cue('ignite', PLACES.door, 1);
		for (let i = 0; i < 6; i++) {
			if (up(2 + i, 0.5)) cue('lamp', PLACES.lamps[i], 1 - i * 0.06);
			if (down(2 + i, 0.3)) cue('lamp', PLACES.lamps[i], 0.3);
		}
		if (up(14, 0.2)) cue('puff', PLACES.stackTop, 1);

		// The needles: a tick each time one turns back (the swing after the catch, the kick of a tapped glass).
		b.needles.forEach((_, i) => {
			const v0 = a.needleV[i];
			const v1 = b.needleV[i];
			if (Math.sign(v0) !== Math.sign(v1) && Math.abs(v0 - v1) > 0.6) {
				cue((b.lit[0] ?? 0) < 0.05 ? 'tap' : 'gauge', PLACES.needles[i], clamp(Math.abs(v0 - v1) / 6, 0.2, 1));
			}
		});

		// The kettle's lid drops back.
		if (a.lid > 0.004 && b.lid <= 0.0015) cue('lid', KETTLE_SPOUT, clamp(a.lid / 0.02, 0.3, 1));

		// The birds: off the perch, and back. The flutter pans toward where the bird is flying.
		b.birds.forEach((pos, i) => {
			const perch = RIG.birds[i]?.at;
			const was = a.birds[i];
			if (!perch || !pos || !was) return;
			const off0 = Math.hypot(...sub(was, perch));
			const off1 = Math.hypot(...sub(pos, perch));
			// A flight is a bird half a metre off its perch: a hop, a fluff or a shuffle on the wire (the birds do
			// that a lot in rain) is not one.
			if (off0 < 0.5 && off1 >= 0.5) {
				const dir = sub(pos, perch);
				const k = 10 / (Math.hypot(...dir) || 1);
				cue('takeoff', perch, 1, [perch[0] + dir[0] * k, perch[1] + dir[1] * k, perch[2] + dir[2] * k]);
			}
			if (off0 >= 1.5 && off1 < 1.5) cue('land', perch, 1, pos);
		});

		// The robot's soles: a foot that swung and stopped is down, on a slab or in the grass.
		SOLES.forEach((bone, i) => {
			const p = pointOf(B, bone);
			const hit = this.soles[i].step(p, gap);
			if (hit > 0 && p) cue(slabAt(p[0], p[2]) ? 'step-stone' : 'step-grass', p, clamp(0.35 + hit / 1.2, 0.35, 1));
		});
	}
}

// ---------------------------------------------------------------------------------------------------------------
// The page's side.

export type Ear = {
	/** After each drawn frame: the frame, the input it was posed with, the view it was drawn with, and its step's time. */
	hear(f: Frame, input: Input, view: ViewNow, stepT: number): void;
	/** The visitor pressed something in the scene. */
	press(who: 'terminal' | 'fox' | 'robot' | 'firebox', where: V3): void;
	stop(): void;
};

const KEY = 'bz.sound';
const remembered = (): 'on' | 'off' | null => {
	try {
		const v = localStorage.getItem(KEY) ?? sessionStorage.getItem(KEY);
		return v === 'on' || v === 'off' ? v : null;
	} catch {
		return null;
	}
};
const remember = (v: 'on' | 'off') => {
	try {
		localStorage.setItem(KEY, v);
		sessionStorage.setItem(KEY, v);
	} catch {
		// storage refused: the choice lasts this page only
	}
};

export function heroEar(figure: HTMLElement): Ear {
	// The speaker keys: anywhere on the page (the rail's end), none or several; their state is `aria-pressed` alone
	// (the page's CSS draws the glyph), so nothing here writes a label.
	const buttons = [...document.querySelectorAll<HTMLButtonElement>('button.print-sound')];
	const listener = new Listener();
	let sound: HeroSound | null = null;
	let loading: Promise<void> | null = null;
	let stopped = false;
	let wanted = remembered() === 'on';
	let pending: Cue[] = [];

	const show = () => {
		for (const b of buttons) b.setAttribute('aria-pressed', wanted ? 'true' : 'false');
	};
	/**
	 * Where the reader is: how much of the scene is on the screen (0..1, eased, continuous with the scroll), and
	 * whether it is within a screen's third of it (the sound's clock wakes ahead of the fade-in).
	 */
	const place = () => {
		if (!sound) return;
		const r = figure.getBoundingClientRect();
		const vh = window.innerHeight || 1;
		const seen = clamp((Math.min(r.bottom, vh) - Math.max(r.top, 0)) / Math.max(1, Math.min(r.height, vh)));
		const near = r.bottom > -vh / 3 && r.top < vh * (4 / 3);
		sound.presence(seen * seen * (3 - 2 * seen), near);
	};
	const sync = () => {
		if (!sound) return;
		sound.setMuted(!wanted);
		sound.setHidden(document.visibilityState !== 'visible');
		place();
	};
	/** Starts the sound inside a gesture: the context is made here, the first time. */
	const start = (via: 'button' | 'scene' | 'page') => {
		wanted = true;
		remember('on');
		show();
		if (!sound && !loading) {
			const soundUrl = figure.dataset.heroSound;
			if (!soundUrl) throw new Error('ear.ts: the hero figure has no data-hero-sound (gen/home.ts: the URL of /js/hero-sound.js)');
			// The igniter's recorded snaps and catch (sound.ts `IGNITER_BANK`), fetched now: the lighting is seconds away.
			const bank = figure.dataset.igniter;
			if (!bank) throw new Error('ear.ts: the hero figure has no data-igniter (gen/home.ts: the URL of static/sound/igniter.wav)');
			const igniter = fetch(bank).then((r) => {
				if (!r.ok) throw new Error(`ear.ts: ${bank}: HTTP ${r.status}`);
				return r.arrayBuffer();
			});
			// The thorn scene's recorded yelp and whimper (sound.ts `THORN_BANK`), likewise.
			const thornAt = figure.dataset.thorn;
			if (!thornAt) throw new Error('ear.ts: the hero figure has no data-thorn (gen/home.ts: the URL of static/sound/thorn.wav)');
			const thorn = fetch(thornAt).then((r) => {
				if (!r.ok) throw new Error(`ear.ts: ${thornAt}: HTTP ${r.status}`);
				return r.arrayBuffer();
			});
			// The squirrel's recorded calls and nut (sound.ts `SQUIRREL_BANK`), likewise.
			const squirrelAt = figure.dataset.squirrel;
			if (!squirrelAt) throw new Error('ear.ts: the hero figure has no data-squirrel (gen/home.ts: the URL of static/sound/squirrel.wav)');
			const squirrel = fetch(squirrelAt).then((r) => {
				if (!r.ok) throw new Error(`ear.ts: ${squirrelAt}: HTTP ${r.status}`);
				return r.arrayBuffer();
			});
			// Unlock the shared AudioContext synchronously inside the user gesture before loading the lazy sound chunk.
			const shared = getSharedAudioWorld().ensureGraph() ?? undefined;
			loading = (import(/* @vite-ignore */ soundUrl) as Promise<{ createHeroSound: typeof import('./sound').createHeroSound }>)
				.then(({ createHeroSound }) => {
					if (stopped) return;
					sound = createHeroSound({ shared, igniter, thorn, squirrel });
					listener.reset();
					// `?hero-sound-debug` lets a script ask what is sounding (`heroSound.debug()`).
					if (new URLSearchParams(location.search).has('hero-sound-debug')) Object.assign(globalThis, { heroSound: sound });
					sync();
					void sound.start();
				})
				.finally(() => {
					loading = null;
				});
		}
		sync();
		figure.dispatchEvent(new CustomEvent('hero-sound', { detail: { on: true, via } }));
	};
	const stopSound = () => {
		wanted = false;
		remember('off');
		show();
		sync();
		figure.dispatchEvent(new CustomEvent('hero-sound', { detail: { on: false, via: 'button' } }));
	};
	show();

	const onButton = (e: MouseEvent) => {
		e.stopPropagation();
		if (wanted && (sound || loading)) stopSound();
		else start('button');
	};
	// The first click or tap on the scene starts it, unless the visitor turned it off this visit.
	const onScene = (e: MouseEvent) => {
		const t = e.target;
		if (t instanceof Node && (buttons.some((b) => b.contains(t)) || (t instanceof Element && t.closest('button.piano-toggle')))) return;
		if (!sound && !loading && remembered() !== 'off') start('scene');
	};
	// Turned on earlier this visit: the browser still wants a gesture, so the first one anywhere starts it.
	const onPage = () => {
		if (wanted && !sound && !loading) start('page');
	};
	for (const b of buttons) b.addEventListener('click', onButton);
	figure.addEventListener('click', onScene);
	if (wanted) {
		document.addEventListener('pointerdown', onPage, { once: true, capture: true });
		document.addEventListener('keydown', onPage, { once: true, capture: true });
	}
	// The reader's place follows the scroll itself (and a resize), not a threshold.
	const onScroll = () => place();
	window.addEventListener('scroll', onScroll, { passive: true });
	window.addEventListener('resize', onScroll, { passive: true });
	const onVis = () => sync();
	document.addEventListener('visibilitychange', onVis);
	// The page's menu (client/home.ts): a choice taken (`hero-select`, with its glide's seconds) and the cursor moved
	// (`hero-tick`). Heard only with the sound on and its clock awake; they never start it.
	const onSelect = (e: Event) => {
		if (!wanted || !sound?.awake) return;
		const d: unknown = e instanceof CustomEvent ? e.detail : null;
		const glide = typeof d === 'object' && d !== null && 'glide' in d && typeof d.glide === 'number' ? d.glide : 0;
		sound.ui('select', glide);
	};
	const onTick = () => {
		if (wanted && sound?.awake) sound.ui('tick');
	};
	figure.addEventListener('hero-select', onSelect);
	figure.addEventListener('hero-tick', onTick);

	return {
		hear(f, input, view, stepT) {
			// While the sound's clock sleeps the ear forgets, so the return starts from now (no burst of old instants).
			if (!sound || !sound.awake) {
				listener.reset();
				pending = [];
				return;
			}
			const { frame, cues } = listener.hear(f, input, view, stepT);
			sound.frame(frame);
			for (const c of pending.concat(cues)) sound.event(c.kind, c.at, c.strength, c.to, c.key, c.act);
			pending = [];
		},
		press(who, where) {
			const at = listener.spot(where);
			if (!sound || !sound.awake || !at) return;
			const kind: SoundKind = who === 'fox' ? 'poke-fox' : who === 'robot' ? 'poke-robot' : 'press';
			pending.push({ kind, at, strength: 1 });
		},
		stop() {
			stopped = true;
			for (const b of buttons) b.removeEventListener('click', onButton);
			figure.removeEventListener('click', onScene);
			document.removeEventListener('pointerdown', onPage, { capture: true });
			document.removeEventListener('keydown', onPage, { capture: true });
			document.removeEventListener('visibilitychange', onVis);
			figure.removeEventListener('hero-select', onSelect);
			figure.removeEventListener('hero-tick', onTick);
			window.removeEventListener('scroll', onScroll);
			window.removeEventListener('resize', onScroll);
			sound?.close();
			sound = null;
		},
	};
}

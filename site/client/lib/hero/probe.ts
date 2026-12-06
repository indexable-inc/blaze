/**
 * The checks' side of `Engine.probe`: asks the shader the page draws with, under the uniforms the page sets, where
 * things are, so a check asserts what is drawn and not a copy of it. Bundled for headless Chrome by the checks
 * (scripts/hero-rain-check.ts, scripts/hero-air-check.ts); the page never loads it.
 */
import { ROPE, type RopePlant, colliderDist, nearest } from './ivy';
import { solidDist3 } from './body';
import { Engine, type Frame } from './engine';
import { cameraAxes } from './frames';
import { airSolids, groundHeight } from './flow';
import { frameView } from './mount';
import { buildModel } from './scene';
import { type Spell, type Weather, envAt, weatherAt } from './sky';
import { PLACES } from './world';

const made = new Map<number, Engine>();
/**
 * One engine for the page's whole frame, on a canvas nobody sees, for each cards' layout shift (scene.ts
 * `buildModel`; 0 is the page's). `patch` (a planted bug) changes the probes' copy of the scene's shader only.
 */
async function engine(shift = 0): Promise<Engine> {
	const had = made.get(shift);
	if (had) return had;
	const canvas = document.createElement('canvas');
	canvas.width = 64;
	canvas.height = 64;
	const e = await Engine.create(canvas, buildModel(false, shift));
	if (typeof e === 'string') throw new Error(e);
	made.set(shift, e);
	return e;
}

/** What a probe's frame needs of the story: nothing moves but the clock (no walkers; `lit`: every fire and lamp at that level). */
const still = (t: number, lit = 0): Frame => ({ time: t, bones: [], lights: [], lit: Array(16).fill(lit), scroll: 0, typed: 0, wind: 1, pointer: [0, -50, 0], push: 0, cards: new Float32Array(0) });

/** A run of weather: a visit's (`seed`, its showers coming and going) or, with `held`, each weather held from its second on (a hard switch, as `?hero-weather` makes). */
export type Sky = { seed: number; held?: [number, Spell['force']][] };
export function skyAt(sky: Sky, t: number): Weather {
	let force: Spell['force'] | undefined;
	for (const [from, f] of sky.held ?? []) if (t >= from) force = f;
	return weatherAt(t, { seed: sky.seed, origin: 0, force });
}

// The rain's probe. One invocation a column: x one of COLS columns spread over the picture, y the slab. Climbing
// the column from under the floor to 12 m up in 1 cm steps with the test compose draws a streak by (fallAt: the
// drop's place and how far above its head), it finds each drop's head where the place's number changes, and pins
// it to a tenth of a millimetre between the two steps. Out: per column SLOTS - 4 heads (the drop's number, the
// head's height above the floor, whether it falls, its column's gap), then what lands at the floor (landing's clock):
// for the four last drops to land there, the number and how long since it landed.
const COLS = 12;
const SLOTS = 32;
const RAIN_KERNEL = /* wgsl */ `
@compute @workgroup_size(${COLS}, 8) fn probe(@builtin(global_invocation_id) id: vec3u) {
  let k = i32(id.y);
  let fk = f32(k);
  let mpp = g.camRight.w;
  let uc = dot(g.camPos.xz, g.camRight.xz);
  let cw = dropsOf(k, uc, rainBlow(uc)).cw;
  let col = floor((uc + fk * 3.17) / cw) + f32(id.x) * 23.0 - ${(COLS / 2) * 23}.0;
  let u = col * cw + 0.5 * mpp - fk * 3.17;
  let d = dropsOf(k, u, rainBlow(u));
  let base = (id.y * ${COLS}u + id.x) * ${SLOTS}u;
  var slot = 0u;
  var last = fallAt(k, col, -0.5, d).n;
  for (var i = 1; i < 1250; i++) {
    let yy = -0.5 + f32(i) * 0.01;
    let fa = fallAt(k, col, yy, d);
    if (fa.n != last && slot < ${SLOTS - 4}u) {
      var lo = yy - 0.01;
      var hi = yy;
      for (var b = 0; b < 16; b++) {
        let mid = 0.5 * (lo + hi);
        if (fallAt(k, col, mid, d).n == fa.n) { hi = mid; } else { lo = mid; }
      }
      out[base + slot] = vec4f(fa.n, hi, select(0.0, 1.0, dropFalls(k, col, fa.n, d)), fa.gap);
      slot++;
    }
    last = fa.n;
  }
  for (; slot < ${SLOTS - 4}u; slot++) { out[base + slot] = vec4f(0.0, 0.0, -1.0, 0.0); }
  let fl = fallAt(k, col, 0.0, d);
  for (var j = 0; j < 4; j++) {
    let n = fl.n - f32(j);
    out[base + ${SLOTS - 4}u + u32(j)] = vec4f(n, (fl.ph + f32(j) * fl.gap) / d.speed, select(0.0, 1.0, dropFalls(k, col, n, d)), 0.0);
  }
}
`;

/** `trace`: also list, each frame, the falling drops' heads of one column (slab, column), to look at. */
export type RainRun = { sky: Sky; from: number; seconds: number; fps: number; plant?: boolean; trace?: [number, number] };
export type RainBreach = { t: number; slab: number; column: number; drop: number; dy: number; gap: number };
export type RainResult = {
	frames: number;
	/** Drop heads compared from one frame to the next (both falling), and those seen. */
	compared: number;
	/** A falling drop's head higher than a frame before (more than `EPS`). */
	up: number;
	firstUp?: RainBreach;
	worstUp?: RainBreach;
	/** A drop that moved more than half its column's gap in a frame: the eye pairs it with the one above, and sees it rise. */
	aliased: number;
	firstAliased?: RainBreach;
	/** A landed drop whose time since landing went back (its splash and rings run backward). */
	back: number;
	firstBack?: { t: number; slab: number; column: number; drop: number; da: number };
	/** A falling drop, well inside the climb, gone from one frame to the next: the rain jumped (its spacing changed at once). */
	lost: number;
	firstLost?: RainBreach;
	/** With `trace`: each frame's second and its column's falling drops (number, head height above the floor). */
	trace?: [number, [number, number][]][];
	/** The largest step and the smallest gap seen, metres. */
	maxStep: number;
	minGap: number;
};
/** Head jitter allowed, metres: the clock's float precision at the seconds probed (the fall is `speed * t`). */
const EPS = 0.002;

/** Runs the rain's probe over `seconds` of `sky` from `from`, at `fps`, and finds every upward step. */
export async function rainProbe(run: RainRun): Promise<RainResult> {
	const e = await engine();
	const view = frameView('wide', 1200, 675);
	const n = Math.round(run.seconds * run.fps) + 1;
	const per = COLS * 8 * SLOTS;
	const r: RainResult = { frames: n, compared: 0, up: 0, aliased: 0, back: 0, lost: 0, maxStep: 0, minGap: 1e9, ...(run.trace ? { trace: [] } : {}) };
	let prev: Float32Array | null = null;
	let prevT = 0;
	const CHUNK = 300;
	for (let c0 = 0; c0 < n; c0 += CHUNK) {
		const frames = [];
		const times: number[] = [];
		for (let i = c0; i < Math.min(n, c0 + CHUNK); i++) {
			const t = run.from + i / run.fps;
			times.push(t);
			frames.push({ view, f: still(t), env: envAt(t, skyAt(run.sky, t)), internal: view.internal });
		}
		const got = await e.probe(frames, RAIN_KERNEL, [1, 1, 1], per, run.plant ? plantRain : undefined);
		for (let fi = 0; fi < times.length; fi++) {
			const cur = got.subarray(fi * per * 4, (fi + 1) * per * 4);
			if (prev) compareRain(prev, cur, times[fi], times[fi] - prevT, r);
			if (run.trace) {
				const base = (run.trace[0] * COLS + run.trace[1]) * SLOTS * 4;
				const heads: [number, number][] = [];
				for (let s = 0; s < SLOTS - 4; s++) if (cur[base + s * 4 + 2] > 0.5) heads.push([cur[base + s * 4], cur[base + s * 4 + 1]]);
				r.trace!.push([times[fi], heads]);
			}
			prev = cur.slice();
			prevT = times[fi];
		}
	}
	return r;
}

function compareRain(a: Float32Array, b: Float32Array, t: number, dt: number, r: RainResult) {
	for (let slab = 0; slab < 8; slab++) {
		for (let column = 0; column < COLS; column++) {
			const base = (slab * COLS + column) * SLOTS * 4;
			const before = new Map<number, [number, number, number]>();
			const after = new Set<number>();
			for (let s = 0; s < SLOTS - 4; s++) {
				const o = base + s * 4;
				if (a[o + 2] >= 0) before.set(a[o], [a[o + 1], a[o + 2], a[o + 3]]);
				if (b[o + 2] >= 0) after.add(b[o]);
			}
			for (const [drop, [y, falls, gap]] of before) {
				if (falls < 0.5 || y < 1 || y > 10 || after.has(drop)) continue;
				r.lost++;
				r.firstLost ??= { t, slab, column, drop, dy: Number.NaN, gap };
			}
			for (let s = 0; s < SLOTS - 4; s++) {
				const o = base + s * 4;
				if (b[o + 2] < 0) continue;
				const was = before.get(b[o]);
				if (!was || (was[1] < 0.5 && b[o + 2] < 0.5)) continue;
				// (Only drops with their whole fall in view: a head at the top of the climb may be a new place.)
				if (b[o + 1] > 11 || was[0] > 11 || b[o + 1] < -0.4) continue;
				r.compared++;
				const dy = b[o + 1] - was[0];
				const gap = b[o + 3];
				r.minGap = Math.min(r.minGap, gap);
				r.maxStep = Math.max(r.maxStep, Math.abs(dy));
				const breach = { t, slab, column, drop: b[o], dy, gap };
				if (dy > EPS) {
					r.up++;
					r.firstUp ??= breach;
					if (!r.worstUp || dy > r.worstUp.dy) r.worstUp = breach;
				}
				if (Math.abs(dy) > 0.5 * gap) {
					r.aliased++;
					r.firstAliased ??= breach;
				}
			}
			// What lands: the same drop's time since landing grows by the frame's time.
			for (let j = 0; j < 4; j++) {
				const o = base + (SLOTS - 4 + j) * 4;
				for (let i = 0; i < 4; i++) {
					const q = base + (SLOTS - 4 + i) * 4;
					if (a[q] !== b[o] || (a[q + 2] < 0.5 && b[o + 2] < 0.5)) continue;
					const da = b[o + 1] - a[q + 1];
					if (da < -EPS) {
						r.back++;
						r.firstBack ??= { t, slab, column, drop: b[o], da };
					}
				}
			}
		}
	}
	void dt;
}

/**
 * The planted bug for `--plant`: the rain as it was, each drop's size, speed and spacing following how hard it rains.
 * The fall's place is `speed * t / gap`, so while the rain comes on or eases every drop moves by the clock times the
 * change: up, at the start of a shower. The check must fail with it.
 */
function plantRain(scene: string): string {
	const a = '  let heavy = 0.3 + 0.7 * r;';
	if (!scene.includes(a)) throw new Error('plant: the drops are not as the check knows them (probe.ts plantRain)');
	return scene.replace(a, '  let heavy = mix(0.3, 1.0, clamp(g.wx.x, 0.0, 1.0)) * (0.5 + 0.5 * r);');
}

// ---- the air: nothing the wind carries is drawn inside a solid ----

/** The cards the air moves (engine kinds): motes and sparks 1, steam and smoke 2, embers 3, butterflies 5, torn leaves and seeds 6, petals 9, wind lines 10, dust 11. */
export const CARRIED_KINDS = [1, 2, 3, 5, 6, 9, 10, 11] as const;
const LINE_POINTS = 9;
const PER = 2 + LINE_POINTS;
/**
 * One invocation a thing: a card (its `carried` place and size; a wind line, its run's points and whether cardF
 * draws each) or a falling leaf (`plant`'s place for its stem). Input: the cards, then the leaves, three vec4s each.
 */
const airKernel = (cards: number, leaves: number) => /* wgsl */ `
@compute @workgroup_size(64) fn probe(@builtin(global_invocation_id) id: vec3u) {
  let i = id.x;
  if (i >= ${cards + leaves}u) { return; }
  let i0 = cards[i * 3u];
  let i1 = cards[i * 3u + 1u];
  let i2 = cards[i * 3u + 2u];
  let base = i * ${PER}u;
  if (i < ${cards}u) {
    let c = carried(i0, i1, i2);
    out[base] = vec4f(c.pos, c.size);
    out[base + 1u] = vec4f(i1.x, c.thin, 0.0, 0.0);
    for (var k = 0u; k < ${LINE_POINTS}u; k++) {
      let wp = c.pos + c.seg * (-1.0 + f32(k) * ${2 / (LINE_POINTS - 1)}) * c.size;
      out[base + 2u + k] = vec4f(wp, select(0.0, 1.0, c.thin < 0.99 && !insideAir(wp, 0.0)));
    }
  } else {
    let p = plant(vec4f(0.0), i0, i1, i2, 1.0);
    // (Only while it is drawn: under a centimetre, before it lets go, crumbled or hidden deep in a solid, it is not.)
    out[base] = vec4f(p.pos, select(0.0, 1.0, p.seen * i0.w >= 0.01));
    out[base + 1u] = vec4f(-1.0, 1.0, 0.0, 0.0);
  }
}
`;

/** plantDoor: the planted bug for the door test, the sparks the firebox once threw out through its door's top (no opening is there). */
export type AirRun = { name?: string; sky: Sky; from: number; seconds: number; fps: number; plant?: boolean; plantDoor?: boolean };
export type AirHit = { t: number; what: string; index: number; at: [number, number, number]; solid: string; depth: number };
export type AirResult = {
	frames: number;
	/** Things seen (drawn, with a size) and tested, by what they are. */
	tested: Record<string, number>;
	/** Of them, inside a solid by more than `SLACK`. */
	inside: number;
	byWhat: Record<string, number>;
	/** The first of each, and against each solid: where to look (hero-shot `--at`, `--times`). */
	firstOf: Record<string, AirHit>;
	first?: AirHit;
	worst?: AirHit;
	/** The nearest any came to a surface outside (metres): how much room is left. */
	closest: number;
	/** The fire's own cards (its light slot, 0) seen and tested against the firebox door's glass, and of them how many were drawn over it, in front: none may be. */
	fireTested: number;
	overDoor: number;
	firstOverDoor?: AirHit;
};
/** How far into a solid a thing may be before it counts, metres. */
export const SLACK = 0.005;
const nameOf = (kind: number) => (kind < 0 ? 'falling leaf' : ({ 1: 'mote', 2: 'smoke', 3: 'ember', 5: 'butterfly', 6: 'torn leaf', 9: 'petal', 10: 'wind line', 11: 'dust' } as Record<number, string>)[kind] ?? `kind ${kind}`);

/** Asks where everything the wind carries is, at `fps` over `seconds` of `sky` from `from`, every fire lit, and tests each against the air's solids exactly. */
export async function airProbe(run: AirRun): Promise<AirResult> {
	const e = await engine();
	const model = e.modelOf();
	const cards: number[] = [];
	for (let i = 0; i < model.cards.length; i += 12) if ((CARRIED_KINDS as readonly number[]).includes(Math.round(model.cards[i + 4]))) cards.push(...model.cards.subarray(i, i + 12));
	if (run.plantDoor) {
		const d = PLACES.door;
		for (let i = 0; i < 12; i++) cards.push(d[0] + 0.3 * Math.sin(i * 2.4), d[1] + 0.25, d[2] + 0.05, 0.04, 3, (i * 0.618) % 1, 0, 0, 0.93, 0.48, 0.17, 1);
	}
	const leaves: number[] = [];
	// (The falling leaves alone: kind 2, plus up to 0.4 for how open each is. A strand's leaves (3) and stems (4) hang from
	// the ropes, which keep out of the solids themselves: hero-wind-check's ivy held tests them.)
	for (let i = 0; i < model.plantInst.length; i += 12) if (Math.abs(model.plantInst[i + 7] - 2.2) < 0.3) leaves.push(...model.plantInst.subarray(i, i + 12));
	const nc = cards.length / 12;
	const nl = leaves.length / 12;
	const input = new Float32Array([...cards, ...leaves]);
	const per = Math.ceil(((nc + nl) * PER) / 16) * 16;
	const view = frameView('wide', 1200, 675);
	const solids = airSolids();
	const n = Math.round(run.seconds * run.fps) + 1;
	const r: AirResult = { frames: n, tested: {}, inside: 0, byWhat: {}, firstOf: {}, closest: 1e9, fireTested: 0, overDoor: 0 };
	// Nothing of the fire (a card on its light, slot 0) is drawn over the firebox door's glass: in front of its plane
	// and, followed along the eye's look onto that plane, inside its round. (The view only pans: its look is fixed.)
	const [gx, gy, gr, gz] = PLACES.doorGlass;
	const { fwd } = cameraAxes(view.yaw, view.pitch);
	const overDoor = (t: number, what: string, index: number, p: [number, number, number]) => {
		r.fireTested++;
		if (p[2] <= gz) return;
		const k = (gz - p[2]) / fwd[2];
		if (Math.hypot(p[0] + fwd[0] * k - gx, p[1] + fwd[1] * k - gy) >= gr) return;
		r.overDoor++;
		r.firstOverDoor ??= { t, what, index, at: p, solid: 'the firebox door glass', depth: p[2] - gz };
	};
	const test = (t: number, what: string, index: number, p: [number, number, number]) => {
		r.tested[what] = (r.tested[what] ?? 0) + 1;
		let d = 1e9;
		let by = '';
		for (const s of solids) {
			const q = solidDist3(s, p);
			if (q < d) {
				d = q;
				by = s.name;
			}
		}
		if (d >= -SLACK) {
			r.closest = Math.min(r.closest, d);
			return;
		}
		r.inside++;
		r.byWhat[what] = (r.byWhat[what] ?? 0) + 1;
		const hit = { t, what, index, at: p, solid: by, depth: -d };
		r.first ??= hit;
		r.firstOf[`${what} / ${by}`] ??= hit;
		if (!r.worst || hit.depth > r.worst.depth) r.worst = hit;
	};
	const CHUNK = 120;
	for (let c0 = 0; c0 < n; c0 += CHUNK) {
		const times: number[] = [];
		const frames = [];
		for (let i = c0; i < Math.min(n, c0 + CHUNK); i++) {
			const t = run.from + i / run.fps;
			times.push(t);
			frames.push({ view, f: still(t, 1), env: envAt(t, skyAt(run.sky, t)), internal: view.internal });
		}
		const got = await e.probe(frames, airKernel(nc, nl), [Math.ceil((nc + nl) / 64), 1, 1], per, run.plant ? plantAir : undefined, input);
		for (let fi = 0; fi < times.length; fi++) {
			const o = fi * per * 4;
			for (let i = 0; i < nc + nl; i++) {
				const b = o + i * PER * 4;
				const kind = got[b + 4];
				const what = nameOf(Math.round(kind));
				if (got[b + 3] <= 0.002) continue;
				if (kind > 9.5 && kind < 10.5) {
					for (let k = 0; k < LINE_POINTS; k++) {
						const q = b + (2 + k) * 4;
						if (got[q + 3] > 0.5) test(times[fi], what, i, [got[q], got[q + 1], got[q + 2]]);
					}
				} else {
					const p: [number, number, number] = [got[b], got[b + 1], got[b + 2]];
					test(times[fi], what, i, p);
					if (i < nc && cards[i * 12 + 6] === 0) overDoor(times[fi], what, i, p);
				}
			}
		}
	}
	return r;
}

/**
 * The planted bug for `--plant`: the wind as it was, blind to the world: what it carries goes straight downwind
 * (through whatever stands there) and nothing keeps it out or leaves out the part of a wind line inside a solid. The
 * check must fail with it.
 */
function plantAir(scene: string): string {
	const heads = ['fn carrySince(p0: vec3f, dist: f32, tm: f32, held: bool) -> vec3f {', 'fn keepOutAt(p0: vec3f, hy: f32) -> vec4f {', 'fn insideAir(p: vec3f, gap: f32) -> bool {'];
	const blind = ['if (true) { return p0 + vec3f(g.wind.x, 0.0, g.wind.y) * dist; }', 'if (true) { return vec4f(p0, 1.0); }', 'if (true) { return false; }'];
	let s = scene;
	heads.forEach((h, i) => {
		if (s.split(h).length !== 2) throw new Error(`plant: the air is not as the check knows it (probe.ts plantAir: ${h})`);
		s = s.replace(h, `${h}\n  ${blind[i]}`);
	});
	return s;
}

// ---- the wind: how smoothly each thing it moves moves ----

/**
 * What the wind moves, by class: the tips of grass blades, flower stems and heads, fern fronds, the trees' leaves and
 * the ivy's, the leaves falling from the great tree, every kind of card the air carries, and points along the hung
 * wire. One invocation a thing: where the page's own shader puts it (`plant`, `carried`, `hung`) and, through the
 * view, where on the picture, in its art pixels.
 */
export const WIND_CLASSES = ['grass', 'stem', 'flower', 'fern', 'crown', 'ivy', 'strand', 'stalk', 'falling', 'mote', 'smoke', 'ember', 'butterfly', 'torn leaf', 'seed', 'petal', 'wind line', 'dust', 'wire'] as const;
export type WindClass = (typeof WIND_CLASSES)[number];
const windKernel = (n: number) => /* wgsl */ `
@compute @workgroup_size(64) fn probe(@builtin(global_invocation_id) id: vec3u) {
  let i = id.x;
  if (i >= ${n}u) { return; }
  let i0 = cards[i * 4u];
  let i1 = cards[i * 4u + 1u];
  let i2 = cards[i * 4u + 2u];
  let m = cards[i * 4u + 3u];
  var p = vec3f(0.0);
  var size = 1.0;
  var rest = vec4f(0.0);
  var gap = 0.0;
  if (m.x < 0.5) {
    let pl = plant(vec4f(m.yzw, 1.0), i0, i1, i2, 1.0);
    // (A leaf on a twig, a creeping stem or a strand: how far the foot of its stalk is drawn from where it is held.)
    let foot = plant(vec4f(0.0), i0, i1, i2, 1.0).pos;
    if (i1.w > 0.5 && i1.w < 1.5) { gap = distance(foot, i0.xyz); }
    if (i1.w > 2.5 && i1.w < 3.5) {
      let k = u32(i2.w);
      gap = distance(foot, mix(ivyNodes[k].xyz, ivyNodes[k + 1u].xyz, fract(i2.w)));
    }
    p = pl.pos;
    // (How big it is drawn, in metres, as a card's size is: a falling leaf is drawn from when it lets go until it has
    // crumbled, and hidden in a solid. Under a centimetre, a third of an art pixel, nothing of it is seen.)
    size = pl.seen * i0.w;
    if (size < 0.01) { size = 0.0; }
    rest = pl.rest;
  } else if (m.x < 1.5) {
    let c = carried(i0, i1, i2);
    p = c.pos;
    size = c.size;
  } else {
    var v: SIn;
    v.pos = i0.xyz;
    v.aux = vec4u(0u, 14u, u32(m.z), 0u);
    v.uv = vec2f(m.y, 0.0);
    p = i0.xyz + hung(v);
  }
  let c = clipOf(p);
  out[i * 3u] = vec4f(c.xy / c.w, size, gap);
  out[i * 3u + 1u] = vec4f(p, rest.w);
  out[i * 3u + 2u] = rest;
}
`;
/** How smoothly one class moved: per thing, then the median, the 95th percentile and the worst over its things. */
export type WindStat = {
	things: number;
	/** Seconds seen, all things together. */
	seen: number;
	/** Art pixels a second: how fast they go (the median thing's mean). */
	speed: number;
	/** Shake: the RMS of what is left after a 0.25 s moving mean is taken away (art pixels): motion faster than 4 a second. */
	shake: [number, number, number];
	/** Turns a second: the thing going back the way it came (`TURN_PX`, `TURN_S`, `TURN_COS`). */
	turns: [number, number, number];
	/** Pops: a frame whose second difference is more than `POP_PX` art pixels (a jump, or a sudden start or stop). All things, and per second seen. */
	pops: number;
	popRate: number;
	firstPop?: { t: number; index: number; d2: number; at: [number, number, number] };
};
/** `tries`: edits to the probe's copy of the scene's shader ([find, replace], each found once): to take a suspected cause out and watch its effect. */
/** raw: every thing's place on the picture at every frame too (x, y art px, interleaved): to compare frame rates. */
export type WindRun = { name?: string; sky: Sky; from: number; seconds: number; fps: number; per?: number; plant?: string; classes?: WindClass[]; tries?: [string, string][]; trace?: WindClass; raw?: boolean; shift?: number };
/** lying: frames of fallen leaves lying (settled, drawn); hover: the most any was over the ground (`groundHeight`, metres) and where. */
export type WindResult = { frames: number; fps: number; artPx: number; stats: Partial<Record<WindClass, WindStat>>; lying: number; hover?: number; hoverAt?: [number, number, number]; tracks?: Record<string, number[][]>; raw?: number[][]; ivy?: IvyStat };
/**
 * The ivy held, over a run: `petiole` the farthest any leaf's stalk foot was drawn from what holds it (metres, and
 * which and where); `deepest` the least distance from a hanging strand's stem (its points and the middles between)
 * to a solid it can reach, negative inside (metres, and where); `missed` solids a strand can reach that it is not
 * kept out of; `drift` the most a strand's length was off, as a fraction; `starts` how often the strands started
 * again hanging still during the run's frames (a clock jump: none should).
 */
export type IvyStat = { petiole: number; petioleAt?: [string, number, number, number]; deepest: number; deepestAt?: [number, number, number]; missed: number; drift: number; starts: number; strands: number };
/**
 * A turn: a step of `TURN_PX` art pixels of travel heading more than 120 degrees (`TURN_COS`) off one of the steps of
 * the last `TURN_S` seconds; the steps before it are then forgotten, so one reversal counts once. A bend slower than
 * that is a curve, not a turn. (A turn was the thing going back `TURN_PX` on screen x or y, each on its own: a wind
 * line running near level along x, its y wandering 1 px over a second (144.05 to 145.07) as it rose over a drum, was
 * counted 3.3 turns a second with no pop and a shake of 0.39. On one axis it went back; on the picture it never did.)
 */
export const TURN_PX = 0.5;
export const TURN_S = 0.25;
export const TURN_COS = -0.5;
export const POP_PX = 0.75;

/** The things of each class, up to `per` of each (spread through the class), as kernel input: three vec4s and what to ask. */
function windThings(model: ReturnType<Engine['modelOf']>, want: readonly WindClass[], per: number): { input: Float32Array; cls: WindClass[] } {
	const rows: number[] = [];
	const cls: WindClass[] = [];
	const take = (c: WindClass, list: number[][]) => {
		if (!want.includes(c)) return;
		const step = Math.max(1, list.length / per);
		for (let k = 0; k < list.length && cls.filter((x) => x === c).length < per; k += step) {
			rows.push(...list[Math.floor(k)]);
			cls.push(c);
		}
	};
	const tip: Record<string, [number, number, number]> = { grass: [0, 1, 0], stem: [0, 1, 0], flower: [0.12, 1.03, 0], fern: [0, 1, 0.55], crown: [0, 1, 0], ivy: [0, 1, 0], strand: [0, 1, 0], stalk: [0, 1, 0], falling: [0, 1, 0] };
	for (const d of model.plantDraws) {
		const name = d.name ?? '';
		const inst = (j: number) => Array.from(model.plantInst.subarray((d.inst + j) * 12, (d.inst + j + 1) * 12));
		const all = Array.from({ length: d.n }, (_, j) => inst(j));
		if (name === 'falling') {
			take('falling', all.map((r) => [...r, 0, 0, 1, 0]));
		} else if (name in tip) take(name as WindClass, all.map((r) => [...r, 0, ...tip[name]]));
	}
	const byKind: Record<number, WindClass> = { 1: 'mote', 2: 'smoke', 3: 'ember', 5: 'butterfly', 9: 'petal', 10: 'wind line', 11: 'dust' };
	const cards: Partial<Record<WindClass, number[][]>> = {};
	for (let i = 0; i < model.cards.length; i += 12) {
		const kind = Math.round(model.cards[i + 4]);
		const c: WindClass | undefined = kind === 6 ? (model.cards[i + 11] < 1 ? 'seed' : 'torn leaf') : byKind[kind];
		if (c) (cards[c] ??= []).push([...model.cards.subarray(i, i + 12), 1, 0, 0, 0]);
	}
	for (const [c, list] of Object.entries(cards)) take(c as WindClass, list);
	// The hung wire (world.ts): from the post's arm to the catwalk, sagging; points along it, its length in decimetres.
	const post = PLACES.post;
	const w0 = [post[0] - 0.66, 3.42, post[2] + 0.05];
	const w1 = [-2.28, 3.45, -0.92];
	const at = (t: number) => [w0[0] + (w1[0] - w0[0]) * t, w0[1] + (w1[1] - w0[1]) * t - 0.55 * Math.sin(t * Math.PI), w0[2] + (w1[2] - w0[2]) * t];
	let len = 0;
	for (let k = 1; k <= 16; k++) len += Math.hypot(...at(k / 16).map((v, j) => v - at((k - 1) / 16)[j]));
	take('wire', [0.25, 0.4, 0.5, 0.6, 0.75].map((t) => [...at(t), 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, len * t, Math.round(len * 10), 0]));
	return { input: new Float32Array(rows), cls };
}

/** Asks where each thing the wind moves is, at `fps` over `seconds` of `sky` from `from`, and how smoothly it went. */
export async function windProbe(run: WindRun): Promise<WindResult> {
	const e = await engine(run.shift ?? 0);
	const want = run.classes ?? WIND_CLASSES;
	// The page's own picture: the wide frame at its own size, 3 device pixels to the art pixel.
	const view = frameView('wide', 2400, 1350);
	// (First the candidates, many of each class, asked once: only what is in the picture is kept, `per` of each.)
	const model = e.modelOf();
	const cand = windThings(model, want, 6000);
	// The ivy's strands, as the engine moves them for each frame it is asked (ivy.ts Ropes): how deep into a solid
	// any of their stem goes, how far off their length they are. And whether each is kept out of all it can reach.
	const ivy: IvyStat = { petiole: 0, deepest: Infinity, missed: 0, drift: 0, starts: 0, strands: model.strands.length };
	model.strands.forEach((s) => {
		for (let c = 0; c < model.ivySolids.length; c++) if (!s.hit.includes(c) && colliderDist(model.ivySolids[c], ...s.top) < s.len + ROPE.room) ivy.missed++;
	});
	let measuring = false;
	let starts0 = 0;
	e.ivyPlant = (IVY_PLANTS as readonly string[]).includes(run.plant ?? '') ? (run.plant as RopePlant) : null;
	e.onRopes = (r) => {
		if (!measuring) return;
		const o = r.out;
		for (let j = 0; j < r.strands.length; j++) {
			const s = r.strands[j];
			let len = 0;
			for (let i = 1; i < r.count[j]; i++) {
				const a = (r.first[j] + i - 1) * 4, b = a + 4;
				len += Math.hypot(o[b] - o[a], o[b + 1] - o[a + 1], o[b + 2] - o[a + 2]);
				for (const u of [0.5, 1]) {
					const x = o[a] + (o[b] - o[a]) * u, y = o[a + 1] + (o[b + 1] - o[a + 1]) * u, z = o[a + 2] + (o[b + 2] - o[a + 2]) * u;
					const d = nearest(r.solids, s.hit, x, y, z);
					if (d < ivy.deepest) {
						ivy.deepest = d;
						ivy.deepestAt = [x, y, z].map((v) => Math.round(v * 1000) / 1000) as [number, number, number];
					}
				}
			}
			ivy.drift = Math.max(ivy.drift, Math.abs(len - s.len) / s.len);
		}
	};
	const pc = Math.ceil((cand.cls.length * 3) / 16) * 16;
	const once = await e.probe([{ view, f: still(run.from, 1), env: envAt(run.from, skyAt(run.sky, run.from)), internal: view.internal }], windKernel(cand.cls.length), [Math.ceil(cand.cls.length / 64), 1, 1], pc, undefined, cand.input);
	const keep: number[] = [];
	const counts: Partial<Record<WindClass, number>> = {};
	const inView = (k: number) => Math.abs(once[k * 12]) < 0.95 && Math.abs(once[k * 12 + 1]) < 0.95;
	const pool: Partial<Record<WindClass, number[]>> = {};
	for (let k = 0; k < cand.cls.length; k++) if (inView(k) || cand.cls[k] === 'falling' || (cand.input[k * 16 + 12] > 0.5 && cand.input[k * 16 + 12] < 1.5)) (pool[cand.cls[k]] ??= []).push(k);
	for (const [c, list] of Object.entries(pool)) {
		const step = Math.max(1, list.length / (run.per ?? 150));
		for (let j = 0; j < list.length && (counts[c as WindClass] ?? 0) < (run.per ?? 150); j += step) {
			keep.push(list[Math.floor(j)]);
			counts[c as WindClass] = (counts[c as WindClass] ?? 0) + 1;
		}
	}
	const input = new Float32Array(keep.length * 16);
	keep.forEach((k, j) => input.set(cand.input.subarray(k * 16, k * 16 + 16), j * 16));
	const cls = keep.map((k) => cand.cls[k]);
	const nt = cls.length;
	const per = Math.ceil((nt * 3) / 16) * 16;
	const n = Math.round(run.seconds * run.fps) + 1;
	const xs = Array.from({ length: nt }, () => new Float32Array(n));
	const raw: number[][] = Array.from({ length: nt }, () => []);
	const ys = Array.from({ length: nt }, () => new Float32Array(n));
	const vis = Array.from({ length: nt }, () => new Uint8Array(n));
	const wp = Array.from({ length: nt }, () => new Float32Array(n * 3));
	const rests = Array.from({ length: nt }, () => new Float32Array(n));
	// (A fallen leaf lying: how far its middle is over the ground under it, the most of each, metres. The ground under
	// it is the highest within 6 cm, about its half-length: one lying across the gap between two slabs is on them.)
	const under = (x: number, z: number) => Math.max(groundHeight(x, z), groundHeight(x + 0.06, z), groundHeight(x - 0.06, z), groundHeight(x, z + 0.06), groundHeight(x, z - 0.06));
	let hover = -Infinity;
	let hoverAt: [number, number, number] | undefined;
	let lying = 0;
	const CHUNK = 120;
	measuring = true;
	starts0 = -1;
	for (let c0 = 0; c0 < n; c0 += CHUNK) {
		const frames = [];
		for (let i = c0; i < Math.min(n, c0 + CHUNK); i++) {
			const t = run.from + i / run.fps;
			frames.push({ view, f: still(t, 1), env: envAt(t, skyAt(run.sky, t)), internal: view.internal });
		}
		const got = await e.probe(frames, windKernel(nt), [Math.ceil(nt / 64), 1, 1], per, patchOf(run), input);
		if (starts0 < 0) starts0 = e.ropeStarts - 1;
		ivy.starts = e.ropeStarts - starts0 - 1;
		for (let fi = 0; fi < frames.length; fi++) {
			const i = c0 + fi;
			for (let k = 0; k < nt; k++) {
				const b = (fi * per + k * 3) * 4;
				xs[k][i] = (got[b] * view.internal[0]) / 2;
				ys[k][i] = (-got[b + 1] * view.internal[1]) / 2;
				vis[k][i] = got[b + 2] > 0.002 && Math.abs(got[b]) < 1 && Math.abs(got[b + 1]) < 1 ? 1 : 0;
				wp[k].set([got[b + 4], got[b + 5], got[b + 6]], i * 3);
				rests[k][i] = got[b + 7];
				if (got[b + 3] > ivy.petiole) {
					ivy.petiole = got[b + 3];
					ivy.petioleAt = [cls[k], ...[got[b + 4], got[b + 5], got[b + 6]].map((v) => Math.round(v * 1000) / 1000)] as [string, number, number, number];
				}
				if (got[b + 11] > 0.99 && got[b + 2] > 0) {
					const h = got[b + 9] - under(got[b + 8], got[b + 10]);
					lying++;
					if (h > hover) {
						hover = h;
						hoverAt = [got[b + 8], got[b + 9], got[b + 10]].map((v) => Math.round(v * 1000) / 1000) as [number, number, number];
					}
				}
				if (run.raw) raw[k].push(Math.round(xs[k][i] * 1000) / 1000, Math.round(ys[k][i] * 1000) / 1000);
			}
		}
	}
	const half = Math.max(1, Math.round(0.125 * run.fps));
	const stats: Partial<Record<WindClass, WindStat>> = {};
	const q = (v: number[], p: number) => {
		const s = v.slice().sort((a, b) => a - b);
		return s.length ? Math.round(s[Math.min(s.length - 1, Math.floor(p * s.length))] * 1000) / 1000 : 0;
	};
	const acc: Partial<Record<WindClass, { shake: number[]; turns: number[]; speed: number[]; seen: number; pops: number; firstPop?: WindStat['firstPop'] }>> = {};
	for (let k = 0; k < nt; k++) {
		const a = (acc[cls[k]] ??= { shake: [], turns: [], speed: [], seen: 0, pops: 0 });
		// Runs of frames in which it is seen (a thing that is reborn elsewhere starts a new run).
		let i = 0;
		let seen = 0, turns = 0, path = 0, sq = 0, cnt = 0;
		while (i < n) {
			if (!vis[k][i]) {
				i++;
				continue;
			}
			let j = i;
			while (j + 1 < n && vis[k][j + 1]) j++;
			// [i, j]: leave out its first and last frame (it grows or shrinks there).
			const lo = i + 1, hi = j - 1;
			if (hi - lo >= 2) {
				seen += (hi - lo) / run.fps;
				{
					// (Each step from where the last ended; the steps of the last TURN_S seconds as frame and heading.)
					let fx = xs[k][lo], fy = ys[k][lo];
					const steps: [number, number, number][] = [];
					for (let f = lo + 1; f <= hi; f++) {
						const dx = xs[k][f] - fx, dy = ys[k][f] - fy, d = Math.hypot(dx, dy);
						if (d < TURN_PX) continue;
						const ux = dx / d, uy = dy / d;
						while (steps.length && steps[0][0] < f - TURN_S * run.fps) steps.shift();
						if (steps.some(([, sx, sy]) => sx * ux + sy * uy < TURN_COS)) {
							turns++;
							steps.length = 0;
						}
						steps.push([f, ux, uy]);
						fx = xs[k][f];
						fy = ys[k][f];
					}
				}
				for (let f = lo + 1; f <= hi; f++) path += Math.hypot(xs[k][f] - xs[k][f - 1], ys[k][f] - ys[k][f - 1]);
				for (let f = lo + 1; f < hi; f++) {
					const d2 = Math.hypot(xs[k][f + 1] - 2 * xs[k][f] + xs[k][f - 1], ys[k][f + 1] - 2 * ys[k][f] + ys[k][f - 1]);
					if (d2 > POP_PX) {
						a.pops++;
						a.firstPop ??= { t: run.from + f / run.fps, index: k, d2: Math.round(d2 * 100) / 100, at: [wp[k][f * 3], wp[k][f * 3 + 1], wp[k][f * 3 + 2]].map((v) => Math.round(v * 1000) / 1000) as [number, number, number] };
					}
				}
				for (let f = lo + half; f <= hi - half; f++) {
					let mx = 0, my = 0;
					for (let g = f - half; g <= f + half; g++) {
						mx += xs[k][g];
						my += ys[k][g];
					}
					mx /= 2 * half + 1;
					my /= 2 * half + 1;
					sq += (xs[k][f] - mx) ** 2 + (ys[k][f] - my) ** 2;
					cnt++;
				}
			}
			i = j + 1;
		}
		if (seen < 0.2) continue;
		a.seen += seen;
		a.turns.push(turns / seen);
		a.speed.push(path / seen);
		a.shake.push(cnt ? Math.sqrt(sq / cnt) : 0);
	}
	for (const [c, a] of Object.entries(acc)) {
		if (!a.turns.length) continue;
		stats[c as WindClass] = { things: a.turns.length, seen: Math.round(a.seen), speed: q(a.speed, 0.5), shake: [q(a.shake, 0.5), q(a.shake, 0.95), q(a.shake, 1)], turns: [q(a.turns, 0.5), q(a.turns, 0.95), q(a.turns, 1)], pops: a.pops, popRate: Math.round((a.pops / Math.max(a.seen, 1e-9)) * 1000) / 1000, ...(a.firstPop ? { firstPop: a.firstPop } : {}) };
	}
	// `trace`: the things of that class, all of them if 16 or fewer (a short-lived few, where one that turns twice in
	// the half second it is seen fails the class), else the four that pop worst, frame by frame: [second, x, y (art px), world x, y, z, seen,
	// rest (a fallen leaf's `Plant.rest`; a --try can put anything there to watch it)].
	const tracks: Record<string, number[][]> = {};
	if (run.trace) {
		const worstOf: [number, number][] = [];
		for (let k = 0; k < nt; k++) {
			if (cls[k] !== run.trace) continue;
			let worst = 0;
			for (let f = 1; f + 1 < n; f++) if (vis[k][f - 1] && vis[k][f] && vis[k][f + 1]) worst = Math.max(worst, Math.hypot(xs[k][f + 1] - 2 * xs[k][f] + xs[k][f - 1], ys[k][f + 1] - 2 * ys[k][f] + ys[k][f - 1]));
			worstOf.push([worst, k]);
		}
		const all = worstOf.length <= 16;
		for (const [, k] of worstOf.filter(([w]) => all || w > POP_PX).sort((a, b) => b[0] - a[0]).slice(0, all ? 16 : 4)) tracks[k] = Array.from({ length: n }, (_, f) => [run.from + f / run.fps, xs[k][f], ys[k][f], wp[k][f * 3], wp[k][f * 3 + 1], wp[k][f * 3 + 2], vis[k][f], rests[k][f]].map((v) => Math.round(v * 1000) / 1000));
	}
	measuring = false;
	e.onRopes = null;
	e.ivyPlant = null;
	return { frames: n, fps: run.fps, artPx: 3, stats, lying, ivy, ...(lying ? { hover, hoverAt } : {}), ...(run.trace ? { tracks } : {}), ...(run.raw ? { raw } : {}) };
}

function patchOf(run: WindRun): ((scene: string) => string) | undefined {
	if ((!run.plant || (IVY_PLANTS as readonly string[]).includes(run.plant)) && !run.tries?.length) return undefined;
	return (scene) => {
		let s = run.plant && !(IVY_PLANTS as readonly string[]).includes(run.plant) ? plantWind(run.plant)(scene) : scene;
		for (const [a, b] of run.tries ?? []) {
			if (s.split(a).length !== 2) throw new Error(`try: "${a}" is not in the scene's shader exactly once`);
			s = s.replace(a, b);
		}
		return s;
	};
}
/** The planted bugs for hero-wind-check `--plant`: each puts one cause of shaking back, and the check must fail. */
export const WIND_PLANTS = ['carry', 'keepout', 'eddy', 'rate', 'hover', 'detach', 'free', 'drift', 'jolt'] as const;
/** The planted bugs that are the strands' (ivy.ts RopePlant): set on the engine, not in the shader. */
const IVY_PLANTS = ['free', 'drift', 'jolt'] as const;
const PLANTED: Record<Exclude<(typeof WIND_PLANTS)[number], (typeof IVY_PLANTS)[number]>, [string, string]> = {
	// carry: the air's run as it was, its step count following how far it goes: every point of the run moved each
	// frame the count changed, and what the air carries shook.
	carry: ['  let h = max(0.2, dist / 48.0);\n  let n = min(floor(dist / h), 47.0);', '  let h = dist / clamp(ceil(dist / 0.4), 1.0, 16.0);\n  let n = clamp(ceil(dist / 0.4), 1.0, 16.0) - 1.0;'],
	// keepout: what the air carries put out of a tall thing as it was, the shorter way, up onto the top read from B's
	// texel or to the first open place of a ring of tries: the place jumped from try to try (seeds round the posts; the
	// butterflies no longer meet one, plants.ts loopRoom). And as then, nothing rides over a tall thing (overTall): what
	// does is over it before the put-out, and the jumps were too few to fail.
	keepout: [
		'  p.y = max(low, p0.y + overTall(p0, hy, vec2f(0.0), true).y);\n  let tf = tallFoot(p.xz);\n',
		`  p.y = low;
  if (true) {
    let top = standsAt(p.xz) + AIR_GAP;
    var to = p;
    if (p.y < top) {
      to = vec3f(p.x, top, p.z);
      var best = top - p.y;
      for (var r = 0; r < 5; r++) {
        let rad = array<f32, 5>(0.13, 0.26, 0.42, 0.62, 0.85)[r];
        if (rad >= best) { break; }
        for (var d = 0; d < 8; d++) {
          let a = f32(d) * 0.7853982 + 0.3;
          let q = p.xz + vec2f(cos(a), sin(a)) * rad;
          if (standsAt(q) + AIR_GAP <= p.y && rad < best) {
            best = rad;
            to = vec3f(q.x, p.y, q.y);
          }
        }
      }
    }
    return vec4f(to, 1.0 - smoothstep(0.15, 0.4, length(to - p0)));
  }
  let tf = tallFoot(p.xz);
`,
	],
	// eddy: a carried run through the eddy as it wanders now, not as it was when the thing set off: the whole run swung
	// with it (a seed swept round the post, 2 m in a fifth of a second).
	eddy: ['sin(tm * 1.3 + p.x * 1.7 + p.z * 1.1)', 'sin(g.sunDir.w * 1.3 + p.x * 1.7 + p.z * 1.1)'],
	// rate: the grass's beat follows the gust (a rate that rises with it): each blade's phase races as the gust rises and falls.
	rate: ['  let sway = sin(t * 1.5 + ph + along * 0.9) * 0.5', '  let sway = sin(t * (1.5 + 6.0 * gust) + ph + along * 0.9) * 0.5'],
	// hover: a fallen leaf lying 10 cm up, on the grass's tips (as leaves once lay, over the ground).
	hover: ['gr.x + 0.004 + 0.008 * gr.y - 0.05 * end', 'gr.x + 0.104 + 0.008 * gr.y - 0.05 * end'],
	// detach: a leaf on a twig or a creeping stem carried bodily downwind by the gust, as the crowns' and the ivy's
	// once were: its stalk leaves what holds it (the leaves that floated beside the catwalk's posts).
	detach: ['    turnA = tipW;\n    turnB = normalize(tipW + push);', '    base += push * 0.25;'],
};
function plantWind(which: string): (scene: string) => string {
	return (scene) => {
		const p = PLANTED[which as keyof typeof PLANTED];
		if (!p) throw new Error(`plant: no such planted bug "${which}" (${WIND_PLANTS.join(', ')})`);
		if (scene.split(p[0]).length !== 2) throw new Error(`plant: the scene is not as the check knows it (probe.ts PLANTED.${which})`);
		return scene.replace(p[0], p[1]);
	};
}

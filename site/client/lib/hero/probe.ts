/**
 * The checks' side of `Engine.probe`: asks the shader the page draws with, under the uniforms the page sets, where
 * things are, so a check asserts what is drawn and not a copy of it. Bundled for headless Chrome by the checks
 * (scripts/hero-rain-check.ts, scripts/hero-air-check.ts); the page never loads it.
 */
import { solidDist3 } from './body';
import { Engine, type Frame, cameraAxes } from './engine';
import { airSolids } from './flow';
import { frameView } from './mount';
import { buildModel } from './scene';
import { type Spell, type Weather, envAt, weatherAt } from './sky';
import { PLACES } from './world';

let made: Engine | null = null;
/** One engine for the page's whole frame, on a canvas nobody sees. `patch` (a planted bug) changes the probes' copy of the scene's shader only. */
async function engine(): Promise<Engine> {
	if (made) return made;
	const canvas = document.createElement('canvas');
	canvas.width = 64;
	canvas.height = 64;
	const e = await Engine.create(canvas, buildModel(false));
	if (typeof e === 'string') throw new Error(e);
	made = e;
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
    out[base] = vec4f(p.pos, 1.0);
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
	for (let i = 0; i < model.plantInst.length; i += 12) if (model.plantInst[i + 7] > 1.5) leaves.push(...model.plantInst.subarray(i, i + 12));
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
	const heads = ['fn carry(p0: vec3f, dist: f32) -> vec3f {', 'fn keepOut(p0: vec3f) -> vec4f {', 'fn insideAir(p: vec3f, gap: f32) -> bool {'];
	const blind = ['if (true) { return p0 + vec3f(g.wind.x, 0.0, g.wind.y) * dist; }', 'if (true) { return vec4f(p0, 0.0); }', 'if (true) { return false; }'];
	let s = scene;
	heads.forEach((h, i) => {
		if (s.split(h).length !== 2) throw new Error(`plant: the air is not as the check knows it (probe.ts plantAir: ${h})`);
		s = s.replace(h, `${h}\n  ${blind[i]}`);
	});
	return s;
}

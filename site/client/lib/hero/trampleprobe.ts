/**
 * The grass check's probe (scripts/hero-trample-check.ts): runs the page's own engine (its trample pass, its vertex
 * stage's `trample`) through a stretch of the story at 60 frames a second and asks, each frame, of every rooted
 * plant a body comes near: how deep into a body capsule any of it is drawn (its vertices, the middles of its
 * triangles' edges and the triangles' middles: what the rasterizer fills), and its bend now (angle, way, and how long
 * it has been held down). The bends are the engine's own, stepped frame by frame as the page steps them.
 */
import { DT, SPOTS, Sim } from './behave';
import { Engine, type Frame } from './engine';
import { frameView } from './mount';
import { buildModel, layWorld } from './scene';
import { ambient, envAt, weatherAt } from './sky';
import { type Input, REST, at, frameOf } from './story';
import { HULL_WHO, hullFit } from './hull';
import { type RouteWalker, routeLegs, routeStarts, walkRoutes } from './routes';
import { SOLIDS } from './world';
import { Trample } from './trample';
import { TRAMPLE_NEST } from './trample.wgsl';

/**
 * A stretch to measure. `nap`: the page's simulation from `from`, the story held off, the fox told at `from + 1` to
 * nap `nap` seconds in the meadow (behave.ts `SPOTS.watch`): it walks there through the grass, turns, lies down,
 * curls up, sleeps, gets up and goes. `page`: the page's own frames (story.ts `at`), as a visitor sees them.
 * `routes`: `who` walks the legs `legs` (from, to: a stretch of routes.ts `routeLegs`) of every route between its
 * places, the other held still, until it is done (`seconds` at most).
 */
export type TrampleRun = { name: string; kind: 'nap' | 'page' | 'routes'; from: number; seconds: number; nap?: number; seed?: number; plant?: string; who?: RouteWalker; legs?: [number, number]; why?: boolean };
/**
 * Why the deepest plant was drawn into a body (`TrampleRun.why`, hero-trample-check --why): what the plant is, its
 * instance as plant() takes it (i0 i1 i2), its bend, and the worst triangle's three vertices: the card's (local, of
 * its height), as bent (trample.wgsl.ts `trBent`) and as drawn (`trample`: put out of the bodies), what the push did,
 * how deep each is in a body both ways (cm, < 0 clear by that; under: in the floor's last centimetre and a half, or near none), how high
 * drawn it is over the ground (cm), and its way across the middle line as plant() drew it (`Plant.side`, cm).
 */
export type TrampleWhy = {
	plant: string;
	inst: number[];
	bend: { angle: number; way: number[]; fold: number };
	verts: { card: number[]; bent: number[]; drawn: number[]; push: 'none' | 'laid down' | 'put out'; inBent: number | 'under'; inDrawn: number | 'under'; over: number; side: number[] }[];
};
/** Where something happened: the second, the plant's root (x, y, z, height), the fox's body (x, z, height over 0). */
export type TrampleAt = { t: number; root: number[]; fox: number[]; why?: Record<string, number | string>; tri?: TrampleWhy };
export type TrampleResult = {
	frames: number;
	/** Rooted plants a body came within reach of. */
	plants: number;
	/** The most of them pressed (held by a body) in one frame. */
	pressed: number;
	/** How deep into a body capsule any of them was drawn, at the deepest (m; < 0: never in one), and where. */
	deepest: number;
	deepestAt: TrampleAt | null;
	/** Frames in which some plant was drawn deeper than the probe's `skin` into a body. */
	framesIn: number;
	/**
	 * Lettings-go: a plant held bent by a body (at least `BENT`) that the body leaves. `timed`: those of them left
	 * alone long enough to say how long the plant took to come back (to within `BACK` of upright); `slowest` the
	 * longest of those, `p95` the 95th percentile. Nests (held down `NEST_DWELL` seconds or more) are apart:
	 * `nests`, how many; `nestHeld` the least of what each still had of its bend `NEST_AT` seconds on (where seen).
	 */
	letGo: number;
	timed: number;
	slowest: number;
	slowestAt: TrampleAt | null;
	p95: number;
	nests: number;
	nestHeld: number;
	/**
	 * Where the time went (ms): stepping the simulation and posing the frames; finding the plants a body reaches; the
	 * frames' inputs for the engine; the engine's frames, the trample pass and the probe on the GPU, read back; reading
	 * what came back.
	 */
	ms: { sim: number; near: number; frame: number; probe: number; read: number };
	/** In a `routes` run: when each leg was begun (s) and which (from > to). */
	legs?: [number, string][];
	/** The longest any was held pressed down (bent a radian or more: s), and where. */
	dwell: number;
	dwellAt: TrampleAt | null;
	/** The worst change of a plant's change of bend from one frame to the next (rad a frame, a frame), let go and held. */
	popFree: number;
	popFreeAt: TrampleAt | null;
	popHeld: number;
	/**
	 * How deep into a body any of them was as bent, before the vertex stage's push put it out (m, as `deepest`): what
	 * the push had to do. Over the skin, the planted nopush fails the run (hero-trample-check's `covers`).
	 */
	bentDeep: number;
};
/** A plant bent at least this far (rad) counts as pressed; it is back when within `BACK`. */
export const BENT = 0.15;
export const BACK = 0.03;
/**
 * Held down this long (s) and a plant is a nest's (trample.wgsl.ts `TRAMPLE_NEST`); `NEST_AT` s after the body goes, it
 * keeps at least part of its bend. Held down less than `NEST_FROM` s, it springs back, and is timed.
 */
export const NEST_DWELL = TRAMPLE_NEST[1];
export const NEST_FROM = TRAMPLE_NEST[0];
export const NEST_AT = 3;

/** The planted bugs (scripts/hero-trample-check.ts --plant): each an edit to the engine's own shaders. */
export const TRAMPLE_PLANTS: Record<string, [string, string][]> = {
	// The solve gone: blades are only pushed out vertex by vertex, and stand through the body between.
	nosolve: [['if (trInside(root, shape, H, d, 0.0, top, near, gy)) {', 'if (false) {']],
	// The push-out gone: only the middle line is kept out, and a blade's edge goes into a leg.
	nopush: [['if (near) {\n    // The shorter way out', 'if (false) {\n    // The shorter way out']],
	// Never let go: a blade pressed stays down for ever.
	stuck: [['if (tau <= 0.0) { return 1.0; }', 'return 1.0;']],
	// Let go at once: up in one frame, a pop.
	snap: [['if (tau <= 0.0) { return 1.0; }', 'return 0.0;']],
	// A head's petals taken as their open spread when shut (before c6d91ba458): the difference is bent as a lean, and
	// a shut flower pressed flat under a foot stands a petal up into it (--why names it: a shut head).
	openside: [['let across = vec2f(lp.x, bloom * lp.z);', 'let across = vec2f(v.x, bloom * v.z) * i0.w;']],
};
const plantEdit = (name?: string) => {
	const edits = name ? TRAMPLE_PLANTS[name] : undefined;
	if (name && !edits) throw new Error(`--plant: one of ${Object.keys(TRAMPLE_PLANTS).join(', ')}`);
	const hit = new Set<string>();
	// (After the engine is made: an edit that matched nothing is a plant that was not planted.)
	const check = () => {
		for (const [a] of edits ?? []) if (!hit.has(a)) throw new Error(`--plant ${name}: ${JSON.stringify(a)} is in none of the shaders`);
	};
	return { check, edit: edits
		? (src: string) => {
				for (const [a, b] of edits) {
					if (!src.includes(a)) continue;
					hit.add(a);
					src = src.split(a).join(b);
				}
				return src;
			}
		: undefined };
};

/** How far a body reaches a plant from (as the trample pass asks: its root within the plant's height and a bit). */
const REACH = (H: number) => 1.05 * H + 0.03;

/** vec4s a plant in the probe's answer: its deepest, bend and memory, and which capsule; with `why`, the worst triangle too. */
// (The last of them: how deep any of it is as bent, before the push: `TrampleResult.bentDeep`.)
const STRIDE = (why: boolean) => (why ? 17 : 4);
const KERNEL = (nc: number, vb: number, why: boolean) => /* wgsl */ `
// How deep p is in a body (m; -1 if under the floor or in none), and in which capsule.
var<private> trWhich: f32;
fn trDeep(p: vec3f) -> f32 {
  if (p.y <= groundAt(p.xz).x + TR_FLOOR) { return -1.0; }
  var deep = -1.0;
  let near = trNear(p, 0.0);
  for (var k = 0u; k < TR_N; k++) {
    if ((near & (1u << k)) == 0u) { continue; }
    let rg = bodyCaps[1u + TR_N + k];
    for (var i = u32(rg.x); i < u32(rg.x + rg.y); i++) {
      let A = bodyCaps[TR_CAP0 + 2u * i];
      let dd = A.w - distance(p, trOnSeg(p, A.xyz, bodyCaps[TR_CAP0 + 1u + 2u * i].xyz));
      if (dd > deep) { deep = dd; trWhich = f32(i); }
    }
  }
  return deep;
}
@compute @workgroup_size(64) fn probe(@builtin(global_invocation_id) id: vec3u) {
  let k = id.x;
  if (k >= ${nc}u) { return; }
  let i0 = cards[k * 4u];
  let i1 = cards[k * 4u + 1u];
  let i2 = cards[k * 4u + 2u];
  let m = cards[k * 4u + 3u];
  let ix = u32(m.x);
  var deep = -1.0;
  var info = vec4f(-1.0);
  var worst = 0u;
  var bentDeep = -1.0;
  for (var t = 0u; t < u32(m.z); t += 3u) {
    var q: array<vec3f, 3>;
    var qb: array<vec3f, 3>;
    for (var j = 0u; j < 3u; j++) {
      let pl = plant(cards[${vb}u + u32(m.y) + t + j], i0, i1, i2, 1.0);
      q[j] = trample(pl, i0, i1, ix).pos;
      qb[j] = trBent(pl, i0, i1, ix).pos;
    }
    // (The three corners, the edges' middles, the middle.)
    for (var s = 0u; s < 7u; s++) {
      var p = q[s % 3u];
      if (s >= 3u && s < 6u) { p = 0.5 * (q[s - 3u] + q[(s - 2u) % 3u]); }
      if (s == 6u) { p = (q[0] + q[1] + q[2]) / 3.0; }
      let dd = trDeep(p);
      if (dd > deep) { deep = dd; worst = t; info = vec4f(trWhich, p.y - groundAt(p.xz).x, cards[${vb}u + u32(m.y) + t + (s % 3u)].y, f32(s)); }
      var pb = qb[s % 3u];
      if (s >= 3u && s < 6u) { pb = 0.5 * (qb[s - 3u] + qb[(s - 2u) % 3u]); }
      if (s == 6u) { pb = (qb[0] + qb[1] + qb[2]) / 3.0; }
      bentDeep = max(bentDeep, trDeep(pb));
    }
  }
  let b = trampled[ix * 2u];
  let mem = trampled[ix * 2u + 1u];
  let o = k * ${STRIDE(why)}u;
  out[o] = vec4f(deep, b.z, b.x, b.y);
  out[o + 1u] = vec4f(mem.w, step(1.5, b.w), bodyCaps[0].x - mem.z, 0.0);
  out[o + 2u] = info;
  out[o + ${STRIDE(why) - 1}u] = vec4f(bentDeep, 0.0, 0.0, 0.0);${
		why
			? `
  // The worst triangle's corners: standing (plant's), bent, then drawn (put out of the bodies), and plant()'s way
  // across; and a head's middle standing (its card's (0, 1, 0)), for how far out its petals are drawn.
  let mid = plant(vec4f(0.0, 1.0, 0.0, 1.0), i0, i1, i2, 1.0).pos;
  out[o + 3u] = vec4f(f32(worst), b.w - select(0.0, 2.0, b.w > 1.5), mid.x, mid.z);
  for (var j = 0u; j < 3u; j++) {
    let pl = plant(cards[${vb}u + u32(m.y) + worst + j], i0, i1, i2, 1.0);
    let bent = trBent(pl, i0, i1, ix).pos;
    let drawn = trample(pl, i0, i1, ix).pos;
    out[o + 4u + 4u * j] = vec4f(bent, trDeep(bent));
    out[o + 5u + 4u * j] = vec4f(drawn, trDeep(drawn));
    out[o + 6u + 4u * j] = vec4f(pl.side, groundAt(drawn.xz).x);
    out[o + 7u + 4u * j] = vec4f(pl.pos, 0.0);
  }`
			: ''
	}
}
`;

/** `skin`: how deep into a body counts (m). */
export async function trampleProbe(run: TrampleRun, skin = 0.004): Promise<TrampleResult> {
	const model = buildModel(false);
	layWorld();
	const canvas = document.createElement('canvas');
	canvas.width = 64;
	canvas.height = 64;
	const { check, edit: planted } = plantEdit(run.plant);
	const e = await Engine.create(canvas, model, false, 'off', planted);
	check();
	if (typeof e === 'string') throw new Error(e);
	const view = frameView('wide', 2400, 1350);
	const sky = { seed: run.seed ?? 1, origin: 0, force: 'clear' as const };
	let n = Math.round(run.seconds * 60) + 1;
	// (Where the run's time goes: `TrampleResult.ms`.)
	const ms = { sim: 0, near: 0, frame: 0, probe: 0, read: 0 };
	let lapAt = performance.now();
	const lap = (k: keyof typeof ms) => {
		const t = performance.now();
		ms[k] += t - lapAt;
		lapAt = t;
	};
	const legsAt: [number, string][] = [];

	// The frames: the page's, or a simulation of the check's own, directed.
	const frames: Frame[] = [];
	if (run.kind === 'page') {
		for (let i = 0; i < n; i++) {
			const t = run.from + i / 60;
			const weather = weatherAt(t, sky);
			const f = at(t, { ...REST, weather });
			f.time = t;
			ambient(f, t, weather);
			frames.push(f);
		}
	} else if (run.kind === 'routes') {
		const who = run.who ?? 'robot';
		const legs = routeLegs(who).slice(...(run.legs ?? [0, Infinity]));
		const sim = new Sim(run.seed ?? 1, SOLIDS, routeStarts(who, legs));
		const w = walkRoutes(sim, who, legs);
		const input: Input = { ...REST, poked: [-1e9, -1e9] };
		let leg = -2;
		for (let i = 0; i < n && !w.done(); i++) {
			const t = run.from + i / 60;
			const weather = weatherAt(t, sky);
			input.weather = weather;
			while (sim.tick < Math.round(t / DT)) sim.step(input);
			if (w.leg() !== leg) {
				leg = w.leg();
				legsAt.push([+t.toFixed(3), `${legs[leg][0]} > ${legs[leg][1]}`]);
			}
			const f = frameOf(sim, t, input);
			f.time = t;
			ambient(f, t, weather);
			frames.push(f);
		}
		n = frames.length;
	} else {
		const sim = new Sim(run.seed ?? 1);
		sim.rehearsing = true;
		const input: Input = { ...REST, poked: [-1e9, -1e9] };
		let told = false;
		for (let i = 0; i < n; i++) {
			const t = run.from + i / 60;
			const weather = weatherAt(t, sky);
			input.weather = weather;
			if (!told && t >= run.from + 1) {
				sim.fox.interrupt(sim.fox.nap(run.nap ?? 8, SPOTS.watch));
				told = true;
			}
			while (sim.tick < Math.round(t / DT)) sim.step(input);
			const f = frameOf(sim, t, input);
			f.time = t;
			ambient(f, t, weather);
			frames.push(f);
		}
	}

	lap('sim');
	// The plants a body comes within reach of, some time in the stretch (the check's own Trample: the same capsules).
	const P = model.plantInst;
	const tr = new Trample();
	const spheres = frames.map((f) => {
		const D = tr.frame(f.bones, f.time);
		return [0, 1, 2, 3].map((k) => [...D.subarray((1 + k) * 4, (2 + k) * 4)]);
	});
	const fox = new Float32Array(n * 3);
	spheres.forEach((s, i) => fox.set([s[1][0], s[1][2], s[1][3] < 0 ? -1 : s[1][1]], i * 3));
	const draws = model.plantDraws;
	// (The rooted plants in a grid of `CELL` squares, each body's sphere asked of the squares it reaches: a long run's
	// frames against every plant one by one is most of its time.)
	const CELL = 0.5;
	const cell = (v: number) => Math.floor(v / CELL);
	const grid = new Map<string, number[]>();
	let reachMax = 0;
	for (let i = 0; i < P.length / 12; i++) {
		if (P[i * 12 + 7] >= 0.5) continue;
		const k = `${cell(P[i * 12])},${cell(P[i * 12 + 2])}`;
		(grid.get(k) ?? grid.set(k, []).get(k) as number[]).push(i);
		reachMax = Math.max(reachMax, REACH(P[i * 12 + 3]));
	}
	const near = new Uint8Array(P.length / 12);
	for (const s of spheres)
		for (const b of s) {
			if (b[3] < 0) continue;
			const R = b[3] + reachMax;
			for (let cx = cell(b[0] - R); cx <= cell(b[0] + R); cx++)
				for (let cz = cell(b[2] - R); cz <= cell(b[2] + R); cz++)
					for (const i of grid.get(`${cx},${cz}`) ?? []) {
						if (near[i]) continue;
						const x = P[i * 12], y = P[i * 12 + 1], z = P[i * 12 + 2], H = P[i * 12 + 3];
						if (Math.hypot(x - b[0], y - b[1], z - b[2]) < b[3] + REACH(H)) near[i] = 1;
					}
		}
	const cand: number[] = [];
	for (let i = 0; i < near.length; i++) if (near[i]) cand.push(i);
	const nc = cand.length;
	// Their instances and shapes, then the shapes' vertices.
	const verts = model.plantVerts;
	const vb = nc * 4;
	const input = new Float32Array(vb * 4 + verts.length);
	cand.forEach((i, k) => {
		const dr = draws.find((d) => i >= d.inst && i < d.inst + d.n);
		if (!dr) throw new Error(`trample probe: instance ${i} is in no draw`);
		input.set(P.subarray(i * 12, i * 12 + 12), k * 16);
		input.set([i, dr.first, dr.count, 0], k * 16 + 12);
	});
	input.set(verts, vb * 4);

	lap('near');
	const sorted = hullFit().caps.slice().sort((x, y) => x.who - y.who);
	const capName = (i: number) => (i < 0 ? '-' : `${HULL_WHO[sorted[i].who]} ${sorted[i].part} r ${sorted[i].r.toFixed(3)}`);
	const S = STRIDE(!!run.why);
	// (--why: the deepest plant's worst triangle, read out of its answer at `o`.)
	const cm = (v: number) => +(v * 100).toFixed(2);
	const whyOf = (got: Float32Array, o: number, k: number): TrampleWhy => {
		const i = cand[k];
		const inst = [...P.subarray(i * 12, i * 12 + 12)];
		const [H, i1z, i2w] = [inst[3], inst[6], inst[11]];
		const dr = draws.find((d) => i >= d.inst && i < d.inst + d.n)!;
		const t = got[o + 12];
		const verts = [0, 1, 2].map((j) => {
			const q = o + 16 + 16 * j;
			const card = [...model.plantVerts.subarray((dr.first + t + j) * 4, (dr.first + t + j) * 4 + 4)];
			const bent = [...got.subarray(q, q + 3)];
			const drawn = [...got.subarray(q + 4, q + 7)];
			const moved = Math.hypot(drawn[0] - bent[0], drawn[1] - bent[1], drawn[2] - bent[2]);
			const across = Math.hypot(drawn[0] - bent[0], drawn[2] - bent[2]);
			// (trDeep: -1 under the floor's last centimetre and a half, or near none; else how deep, < 0 clear by.)
			const into = (d: number) => (d <= -0.999 ? ('under' as const) : cm(d));
			return {
				card: card.map((v) => +v.toFixed(4)),
				bent: bent.map(cm),
				drawn: drawn.map(cm),
				push: moved < 1e-5 ? ('none' as const) : across < 1e-5 ? ('laid down' as const) : ('put out' as const),
				inBent: into(got[q + 3]),
				inDrawn: into(got[q + 7]),
				over: cm(drawn[1] - got[q + 11]),
				side: [...got.subarray(q + 8, q + 11)].map(cm),
				open: Math.hypot(card[0], card[2]) * H,
				drawnOut: Math.hypot(got[q + 12] - got[o + 14], got[q + 14] - got[o + 15]),
				keptOut: Math.hypot(got[q + 8], got[q + 10]),
			};
		});
		// (A head's petals as drawn, standing, from its middle, against their open spread: drawn in as it shuts; and
		// what trample keeps level of them, which is to be the same.)
		const wide = verts.filter((v) => v.open > 1e-3);
		const of = (k: 'drawnOut' | 'keptOut') => (wide.length ? Math.max(...wide.map((v) => v[k] / v.open)) : 1);
		const [drawn, kept] = [of('drawnOut'), of('keptOut')];
		const head = `flower head, ${drawn < 0.98 ? 'shut' : 'open'} (petals drawn at ${drawn.toFixed(2)} of their open spread, kept level at ${kept.toFixed(2)}${Math.abs(kept - drawn) > 0.02 ? ': NOT AS DRAWN, the rest is bent as a lean' : ''})`;
		const plant = i1z >= 50 ? head : i2w < 0.7 ? 'fern frond' : i2w < 0.95 ? 'flower stem' : 'blade';
		return {
			plant,
			inst: inst.map((v) => +v.toFixed(4)),
			bend: { angle: +got[o + 1].toFixed(3), way: [+got[o + 2].toFixed(3), +got[o + 3].toFixed(3)], fold: +got[o + 13].toFixed(3) },
			verts: verts.map(({ open: _o, drawnOut: _d, keptOut: _k, ...v }) => v),
		};
	};
	const per = Math.max(16, Math.ceil((nc * S) / 16) * 16);
	const kernel = KERNEL(nc, vb, !!run.why);
	const roots = cand.map((i) => [P[i * 12], P[i * 12 + 1], P[i * 12 + 2], P[i * 12 + 3]].map((v) => +v.toFixed(3)));
	const where = (f: number, k: number): TrampleAt => ({ t: +frames[f].time.toFixed(3), root: roots[k], fox: [...fox.subarray(f * 3, f * 3 + 3)].map((v) => +v.toFixed(2)) });
	const res: TrampleResult = { ...(run.kind === 'routes' ? { legs: legsAt } : {}), frames: n, ms, plants: nc, pressed: 0, deepest: -1, deepestAt: null, framesIn: 0, letGo: 0, timed: 0, slowest: 0, slowestAt: null, p95: 0, nests: 0, nestHeld: Infinity, dwell: 0, dwellAt: null, popFree: 0, popFreeAt: null, popHeld: 0, bentDeep: -1 };
	// Per plant, as the frames go by: its last two bends (as vectors), whether it was held, and an open letting-go.
	const prev = new Float32Array(nc * 4).fill(Number.NaN);
	// (The last few frames' bend and how long since it was held, for saying what a pop was.)
	const hist = Array.from({ length: nc }, () => [] as string[]);
	const heldLast = new Uint8Array(nc);
	const go = Array.from({ length: nc }, () => null as null | { f: number; th: number; dwell: number; nest: boolean; slow: boolean });
	const times: number[] = [];
	// (A few hundred frames at a time: each frame's answer is its own buffer. The bends carry on between calls.)
	const CHUNK = 240;
	for (let a = 0; a < n; a += CHUNK) {
		const part = frames.slice(a, a + CHUNK).map((f) => ({ view, f, env: envAt(f.time, weatherAt(f.time, sky)), internal: view.internal }));
		lap('frame');
		const got = await e.probe(part, kernel, [Math.max(1, Math.ceil(nc / 64)), 1, 1], per, planted, input);
		lap('probe');
		for (let j = 0; j < part.length; j++) {
			const f = a + j;
			let inFrame = false;
			let pressed = 0;
			for (let k = 0; k < nc; k++) {
				const o = (j * per + k * S) * 4;
				const deep = got[o], th = got[o + 1], bx = got[o + 2] * th, bz = got[o + 3] * th, dwell = got[o + 4], age = got[o + 6];
				if (deep > res.deepest) {
					res.deepest = deep;
					res.deepestAt = { ...where(f, k), why: { cap: capName(got[o + 8]), over: +got[o + 9].toFixed(3), y: +got[o + 10].toFixed(2), sample: got[o + 11], bend: +th.toFixed(3), near: got[o + 5], age: +age.toFixed(3) } };
					if (run.why) res.deepestAt.tri = whyOf(got, o, k);
				}
				if (deep > skin) inFrame = true;
				const held = age <= 0 && th > 1e-4;
				if (held && th >= BENT) pressed++;
				res.bentDeep = Math.max(res.bentDeep, got[o + 4 * (S - 1)]);
				// The change of its change of bend: a pop is a jump, or a start or stop with no easing.
				const q = k * 4;
				if (!Number.isNaN(prev[q + 2])) {
					const d2 = Math.hypot(bx - 2 * prev[q] + prev[q + 2], bz - 2 * prev[q + 1] + prev[q + 3]);
					// (Held, it goes where the body puts it; let go, it is the spring's, and must be smooth.)
					if (held || heldLast[k]) res.popHeld = Math.max(res.popHeld, d2);
					else if (d2 > res.popFree) {
						res.popFree = d2;
						res.popFreeAt = { ...where(f, k), why: { last: [...hist[k], `${th.toFixed(3)}@${age.toFixed(3)} d${dwell.toFixed(2)}`].join(' ') } };
					}
				}
				prev[q + 2] = prev[q];
				prev[q + 3] = prev[q + 1];
				prev[q] = bx;
				prev[q + 1] = bz;
				if (dwell > res.dwell) {
					res.dwell = dwell;
					res.dwellAt = where(f, k);
				}
				// Letting go: held bent, then not.
				const open = go[k];
				if (held) go[k] = null;
				else if (heldLast[k] && th >= BENT) {
					res.letGo++;
					go[k] = { f, th, dwell, nest: dwell >= NEST_DWELL, slow: dwell >= NEST_FROM };
					if (go[k]!.nest) res.nests++;
				} else if (open) {
					const s = frames[f].time - frames[open.f].time;
					if (open.nest) {
						if (s >= NEST_AT) {
							res.nestHeld = Math.min(res.nestHeld, th / open.th);
							go[k] = null;
						}
					} else if (open.slow) {
						// (Partly a nest: it comes back partly slowly, and is not timed.)
						go[k] = null;
					} else if (th < BACK) {
						times.push(s);
						if (s > res.slowest) {
							res.slowest = s;
							res.slowestAt = where(open.f, k);
						}
						go[k] = null;
					}
				}
				heldLast[k] = held ? 1 : 0;
				hist[k].push(`${th.toFixed(3)}@${age.toFixed(3)}`);
				if (hist[k].length > 5) hist[k].shift();
			}
			if (inFrame) res.framesIn++;
			res.pressed = Math.max(res.pressed, pressed);
		}
		lap('read');
	}
	// Still bent at the end: as long as it has been let go, if that is longer than any that came back.
	const last = frames[n - 1].time;
	go.forEach((open, k) => {
		if (!open || open.slow) return;
		const s = last - frames[open.f].time;
		if (s > res.slowest) {
			times.push(s);
			res.slowest = s;
			res.slowestAt = where(open.f, k);
		}
	});
	res.timed = times.length;
	times.sort((x, y) => x - y);
	res.p95 = times.length ? times[Math.floor(0.95 * (times.length - 1))] : 0;
	if (res.nestHeld === Infinity) res.nestHeld = -1;
	return res;
}

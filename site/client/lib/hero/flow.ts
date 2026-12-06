/**
 * The air round what stands in the clearing: what the wind knows of the world, so what it carries goes round things
 * and never through them. Solved once, on the CPU, when the engine starts; the shader reads it as three small
 * textures (COMMON's `airAt`, `carry`, `keepOut`, `shelterAt`), so each frame's cost is a few texture reads a card.
 *
 *   A  the flow round the tall things (1 m and up), a 2D potential flow (Laplace, solved by over-relaxation) for a
 *      free wind along +x and one along +z: any wind is the sum of the two (the flow is linear in it). Air goes
 *      round the sides, faster at the corners, and stands still at a face it meets square on. Above a thing it
 *      blends back to the free wind (`tall`).
 *   B  what is solid. Every solid stands from the ground to its top, so what is solid is a height field: `stands`,
 *      per texel the highest top of anything that reaches into the texel at all, rounded up, read unfiltered. A point
 *      higher than that is outside every solid, exactly (no blur across a face, no stacking a plinth hides). Then
 *      `rise`, the low things' tops blurred outward (what is carried low rides up over a crate), and `tall`, the
 *      tall things' tops blurred outward (how high the flow round them reaches).
 *   C  the lee, for the wind's direction now (`shelter`): how sheltered a place on the ground is by what stands
 *      upwind of it, and how tall that is. Recomputed when the wind turns more than `TURN` (every few seconds at
 *      most: the wind's direction drifts slowly, sky.ts).
 *
 * The solids are the walkers' (`bodySolids`) with the machine and the trees as the air knows them (world.ts
 * `MACHINE_AIR`, `TRUNKS_AIR`).
 * scripts/hero-air-check.ts proves that nothing the wind carries is drawn inside one.
 */
import { bodySolids } from './body';
import { solidDist } from './nav';
import { FLOOR, MACHINE_AIR, SOLIDS, type Solid, TRUNKS_AIR, heightAt, slabAt } from './world';

/** The ground the air is solved over, metres (outside it the wind is free and nothing stands). */
export const AIR = { x0: -16, z0: -15, size: 30 } as const;
/** Texels across A and C, and across B (finer: it says where a surface is). */
export const AIR_N = 120;
export const SOLID_N = 240;
/** Ranges the textures (rgba8unorm) hold: flow in free-wind units, heights in metres. */
export const AIR_RANGE = { flow: 2.5, height: 10 } as const;
/** What is this tall or more turns the flow aside; what is lower is ridden over. */
export const TALL = 1;
/** How far the wind may turn (radians) before the lee is worked out again. */
export const TURN = 0.02;
/** How far from a surface what the wind carries keeps, metres (the textures' error is well under it). */
export const AIR_GAP = 0.07;
/** Over-relaxation sweeps for the flow (it starts from the free wind, exact far from anything). */
const ITERATIONS = 300;

/**
 * The solids the air goes round, each its top as a height above y 0 (a walker's `h` is how far a thing stands
 * above the ground or the pad it stands on: a crate on the slabs is 0.1 higher than its `h`).
 */
export function airSolids(): Solid[] {
	const air = new Set(['machine', 'machine-rear', 'tree', 'great-tree']);
	const stood = [...SOLIDS.filter((s) => !air.has(s.name)), ...TRUNKS_AIR].map((s) => (s.name === 'desk' ? s : { ...s, h: s.h + (slabAt(s.x, s.z) ? FLOOR : Math.max(0, heightAt(s.x, s.z))) }));
	return [...bodySolids(stood), ...MACHINE_AIR];
}

const byte = (v: number, lo: number, hi: number) => Math.max(0, Math.min(255, Math.round(((v - lo) / (hi - lo)) * 255)));
const smooth = (a: number, b: number, x: number) => {
	const t = Math.max(0, Math.min(1, (x - a) / (b - a)));
	return t * t * (3 - 2 * t);
};

export type Air = {
	/** A: AIR_N x AIR_N, rgba8: the flow for a free wind along +x (r, g: its x and z) and along +z (b, a). */
	flow: Uint8Array;
	/** B: SOLID_N x SOLID_N, rgba8: stands (rounded up), spare, rise, tall. */
	solid: Uint8Array;
	/** B's distance and top as numbers (the lee reads them). */
	dist: Float32Array;
	top: Float32Array;
	/** The solve's largest residual at the end (a check that it converged), free-wind units per texel. */
	residual: number;
};

/** Works out A and B. About 20 ms. */
export function solveAir(solids: Solid[] = airSolids()): Air {
	// ---- B: what is solid ----
	const n = SOLID_N;
	const h = AIR.size / n;
	const dist = new Float32Array(n * n).fill(2);
	const top = new Float32Array(n * n);
	const topIn = new Float32Array(n * n);
	const stands = new Float32Array(n * n);
	const rise = new Float32Array(n * n);
	// (A texel's square reaches a footprint if its middle is within half its diagonal of it.)
	const reachIn = h * Math.SQRT1_2 + 1e-4;
	const tall = new Float32Array(n * n);
	const reach = 1.6;
	for (const s of solids) {
		const ext = Math.max(s.hx, s.hz) * 1.5 + reach;
		const i0 = Math.max(1, Math.floor((s.x - ext - AIR.x0) / h)), i1 = Math.min(n - 2, Math.ceil((s.x + ext - AIR.x0) / h));
		const j0 = Math.max(1, Math.floor((s.z - ext - AIR.z0) / h)), j1 = Math.min(n - 2, Math.ceil((s.z + ext - AIR.z0) / h));
		for (let j = j0; j <= j1; j++)
			for (let i = i0; i <= i1; i++) {
				const k = j * n + i;
				const d = solidDist(s, AIR.x0 + (i + 0.5) * h, AIR.z0 + (j + 0.5) * h);
				if (d < dist[k]) {
					dist[k] = d;
					top[k] = s.h;
				}
				if (d < 0) topIn[k] = Math.max(topIn[k], s.h);
				if (d < reachIn) stands[k] = Math.max(stands[k], s.h);
				if (s.h < TALL) rise[k] = Math.max(rise[k], s.h * (1 - smooth(0, 0.5, d)));
				else tall[k] = Math.max(tall[k], s.h * (1 - smooth(0, 1.5, d)));
			}
	}
	const solid = new Uint8Array(n * n * 4);
	for (let k = 0; k < n * n; k++) {
		// (Where things overlap, the highest of them; outside, the nearest one's top.)
		if (topIn[k] > 0) top[k] = topIn[k];
		solid[k * 4] = Math.min(255, Math.ceil((stands[k] / AIR_RANGE.height) * 255 - 1e-6));
		solid[k * 4 + 2] = byte(rise[k], 0, AIR_RANGE.height);
		solid[k * 4 + 3] = byte(tall[k], 0, AIR_RANGE.height);
	}

	// ---- A: the flow round the tall things ----
	const m = AIR_N;
	const g = AIR.size / m;
	const wall = new Uint8Array(m * m);
	for (const s of solids) {
		if (s.h < TALL) continue;
		const ext = Math.max(s.hx, s.hz) * 1.5 + g;
		const i0 = Math.max(1, Math.floor((s.x - ext - AIR.x0) / g)), i1 = Math.min(m - 2, Math.ceil((s.x + ext - AIR.x0) / g));
		const j0 = Math.max(1, Math.floor((s.z - ext - AIR.z0) / g)), j1 = Math.min(m - 2, Math.ceil((s.z + ext - AIR.z0) / g));
		for (let j = j0; j <= j1; j++) for (let i = i0; i <= i1; i++) if (solidDist(s, AIR.x0 + (i + 0.5) * g, AIR.z0 + (j + 0.5) * g) < 0) wall[j * m + i] = 1;
	}
	// The potential of each free wind, from the free wind's own (exact far away) and held there on the edge.
	const px = new Float64Array(m * m);
	const pz = new Float64Array(m * m);
	for (let j = 0; j < m; j++) for (let i = 0; i < m; i++) {
		px[j * m + i] = i * g;
		pz[j * m + i] = j * g;
	}
	// (A wall's side holds no flow through it: a wall neighbour stands in as the cell itself, so each open cell
	// takes the mean of its open neighbours. Their weights, 1/count or 0, are worked out once.)
	const open: number[] = [];
	const wt = new Float64Array(m * m * 4);
	for (let j = 1; j < m - 1; j++)
		for (let i = 1; i < m - 1; i++) {
			const k = j * m + i;
			if (wall[k]) continue;
			const c = 4 - wall[k - 1] - wall[k + 1] - wall[k - m] - wall[k + m];
			if (!c) continue;
			open.push(k);
			wt[k * 4] = wall[k - 1] ? 0 : 1 / c;
			wt[k * 4 + 1] = wall[k + 1] ? 0 : 1 / c;
			wt[k * 4 + 2] = wall[k - m] ? 0 : 1 / c;
			wt[k * 4 + 3] = wall[k + m] ? 0 : 1 / c;
		}
	const cells = Int32Array.from(open);
	const omega = 1.9;
	let residual = 0;
	for (let it = 0; it < ITERATIONS; it++) {
		residual = 0;
		for (let q = 0; q < cells.length; q++) {
			const k = cells[q];
			const a = wt[k * 4], b = wt[k * 4 + 1], c = wt[k * 4 + 2], d = wt[k * 4 + 3];
			const dx = a * px[k - 1] + b * px[k + 1] + c * px[k - m] + d * px[k + m] - px[k];
			const dz = a * pz[k - 1] + b * pz[k + 1] + c * pz[k - m] + d * pz[k + m] - pz[k];
			px[k] += omega * dx;
			pz[k] += omega * dz;
			const r = Math.max(Math.abs(dx), Math.abs(dz));
			if (r > residual) residual = r;
		}
	}
	const flow = new Uint8Array(m * m * 4);
	const grad = (p: Float64Array, k: number, step: number) => {
		const a = wall[k - step] ? p[k] : p[k - step];
		const b = wall[k + step] ? p[k] : p[k + step];
		const span = (wall[k - step] ? 0 : 1) + (wall[k + step] ? 0 : 1);
		return span ? (b - a) / (span * g) : 0;
	};
	for (let j = 0; j < m; j++)
		for (let i = 0; i < m; i++) {
			const k = j * m + i;
			const edge = i === 0 || j === 0 || i === m - 1 || j === m - 1;
			const v = wall[k] ? [0, 0, 0, 0] : edge ? [1, 0, 0, 1] : [grad(px, k, 1), grad(px, k, m), grad(pz, k, 1), grad(pz, k, m)];
			for (let c = 0; c < 4; c++) flow[k * 4 + c] = byte(v[c], -AIR_RANGE.flow, AIR_RANGE.flow);
		}
	return { flow, solid, dist, top, residual: residual / g };
}

/**
 * C for a wind along `dir` (unit, x and z): per texel, how sheltered the ground is (r, 0..1) and the height of what
 * shelters it (g). A thing H tall shelters what is downwind of it for about five times H, the most just behind it;
 * the shader takes the shelter away above that height. Looked for 6 m upwind.
 */
export function shelterFor(air: Air, dir: [number, number]): Uint8Array {
	const m = AIR_N;
	const g = AIR.size / m;
	const n = SOLID_N;
	const h = AIR.size / n;
	const out = new Uint8Array(m * m * 4);
	const at = (x: number, z: number) => {
		const i = Math.floor((x - AIR.x0) / h), j = Math.floor((z - AIR.z0) / h);
		if (i < 0 || j < 0 || i >= n || j >= n) return 0;
		const k = j * n + i;
		return air.dist[k] < 0 ? air.top[k] : 0;
	};
	for (let j = 0; j < m; j++)
		for (let i = 0; i < m; i++) {
			const x = AIR.x0 + (i + 0.5) * g, z = AIR.z0 + (j + 0.5) * g;
			let best = 0, by = 0;
			for (let s = 1; s <= 24; s++) {
				const d = s * 0.25;
				const H = at(x - dir[0] * d, z - dir[1] * d);
				if (H < 0.15) continue;
				const sh = Math.max(0, 1 - d / Math.min(6, 5 * H));
				if (sh > best) {
					best = sh;
					by = H;
				}
			}
			const k = (j * m + i) * 4;
			out[k] = byte(best, 0, 1);
			out[k + 1] = byte(by, 0, AIR_RANGE.height);
		}
	return out;
}

const w = (v: number) => (Number.isInteger(v) ? `${v}.0` : `${+v.toFixed(6)}`);
/**
 * The air in the shader (COMMON). Group 0's bindings 1 to 4 (engine.ts). Every function here is a few texture reads;
 * `carry` is a short march of them, for what moves with the wind (cards, falling leaves), in their vertices only.
 */
export const AIR_WGSL = /* wgsl */ `
@group(0) @binding(1) var airFlow: texture_2d<f32>;
@group(0) @binding(2) var airSolid: texture_2d<f32>;
@group(0) @binding(3) var airLee: texture_2d<f32>;
@group(0) @binding(4) var airSamp: sampler;
fn airUv(p: vec2f) -> vec2f { return (p - vec2f(${w(AIR.x0)}, ${w(AIR.z0)})) / ${w(AIR.size)}; }
// How high what stands at p reaches: nothing above it is inside a solid (the texel's own value, never blended with a
// neighbour's, and rounded up).
fn standsAt(p: vec2f) -> f32 {
  let ij = clamp(vec2i(floor(airUv(p) * ${w(SOLID_N)})), vec2i(0), vec2i(${SOLID_N - 1}));
  return textureLoad(airSolid, ij, 0).x * ${w(AIR_RANGE.height)};
}
// Near p: how high what is carried low must ride (over a crate), and how high the flow round the tall things reaches.
fn riseAt(p: vec2f) -> vec2f {
  return textureSampleLevel(airSolid, airSamp, airUv(p), 0.0).zw * ${w(AIR_RANGE.height)};
}
// How sheltered p is from the wind now (0..1): by what stands upwind of it, if that is taller than p is high.
fn shelterAt(p: vec3f) -> f32 {
  let c = textureSampleLevel(airLee, airSamp, airUv(p.xz), 0.0);
  let hs = c.y * ${w(AIR_RANGE.height)};
  return c.x * (1.0 - smoothstep(0.6 * hs, 1.1 * hs + 0.2, p.y));
}
// The air's flow at p, across the ground, in units of the free wind (g.wind.xy at 1): round the sides of what stands,
// faster at its corners, still at a face it meets square on; free again above it; slow in its lee, and wandering
// there, an eddy across the wind.
fn airAt(p: vec3f) -> vec2f {
  let dir = g.wind.xy;
  let a = textureSampleLevel(airFlow, airSamp, airUv(p.xz), 0.0) * ${w(2 * AIR_RANGE.flow)} - ${w(AIR_RANGE.flow)};
  var v = a.xy * dir.x + a.zw * dir.y;
  let tall = riseAt(p.xz).y;
  v = mix(v, dir, smoothstep(tall - 0.3, tall + 0.8, p.y));
  let s = shelterAt(p);
  return v * (1.0 - 0.6 * s) + vec2f(-dir.y, dir.x) * s * 0.45 * sin(g.sunDir.w * 1.3 + p.x * 1.7 + p.z * 1.1);
}
// Where the air takes what it carries from p0 over a run of dist metres of free wind: along the flow, round what
// stands in its way (midpoint steps of at most 0.4 m).
fn carry(p0: vec3f, dist: f32) -> vec3f {
  let n = i32(clamp(ceil(abs(dist) / 0.4), 0.0, 16.0));
  var p = p0;
  let h = dist / max(f32(n), 1.0);
  for (var i = 0; i < n; i++) {
    let v1 = airAt(p);
    let v2 = airAt(p + vec3f(v1.x, 0.0, v1.y) * (0.5 * h));
    p += vec3f(v2.x, 0.0, v2.y) * h;
  }
  return p;
}
// Nothing the wind carries is inside a solid: what is low it rides over (rise), and out of anything else it is put
// the shorter way, up onto the top or out to the nearest open place beside it at its own height (looked for within
// 0.85 m; deeper in, up). w is how far it was moved: a thing that began deep inside is hidden by its caller.
const AIR_GAP = ${w(AIR_GAP)};
fn insideAir(p: vec3f, gap: f32) -> bool {
  return p.y < standsAt(p.xz) + gap;
}
fn keepOut(p0: vec3f) -> vec4f {
  var p = p0;
  // (A smooth max: it rides up before the crate and over it.)
  let fl = riseAt(p.xz).x + AIR_GAP;
  let k = 0.15;
  let hh = clamp(0.5 + 0.5 * (p.y - fl) / k, 0.0, 1.0);
  p.y = mix(fl, p.y, hh) + k * hh * (1.0 - hh);
  let top = standsAt(p.xz) + AIR_GAP;
  if (p.y < top) {
    var to = vec3f(p.x, top, p.z);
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
    p = to;
  }
  return vec4f(p, length(p - p0));
}
`;

/**
 * Water in the clearing of "First fire", answered for the processor: where it stands and how deep (the twin of the
 * shader's `poolDeep`, from the same list, world.ts `POOLS`), and how much rain reaches a place (the canopy, the
 * catwalk and the machine keep it off). The world's plants, the story's feet and fur, and the sound all read these;
 * nothing else decides where water lies or where it is dry.
 */

import { Math } from './dmath';
import type { Weather } from './sky';
import { CATWALK, FLOOR, M, POOLS, SPILLS, type Crown, type Hollow, heightAt, nestRoofTop, slabAt, solidAt, underNestRoof } from './world';

const clamp = (v: number, lo = 0, hi = 1) => Math.max(lo, Math.min(hi, v));

/** How full a hollow is, 0..1, when the weather's `pool` is `pool`: the ones that never dry keep their base. */
export const fillOf = (h: Hollow, pool: number): number => Math.max(h.base, clamp(pool * 1.6 - 0.6 * h.order));

/**
 * How far inside a hollow's rim (when brim-full) a place is: 0 at its middle, 1 on the rim, by the same formula as
 * the shader (keep the two in step: shaders.wgsl.ts `poolDeep`).
 */
function rimOf(h: Hollow, i: number, x: number, z: number): number {
	const dx = x - h.x;
	const dz = z - h.z;
	const c = Math.cos(h.yaw);
	const s = Math.sin(h.yaw);
	const qx = (dx * c + dz * s) / h.rx;
	const qz = (-dx * s + dz * c) / h.rz;
	return (qx * qx + qz * qz) * (1 + 0.3 * Math.sin(qx * 5 + i * 1.7) * Math.sin(qz * 4 + i * 0.9));
}

/**
 * Standing water at a place on the pad: above 0 in water (more toward a hollow's middle, about 0.1 a hand deep in
 * the picture's terms, at most 1), 0 or less out of it. `pool` is `Weather.pool`. The water's top is `FLOOR`.
 */
export function poolAt(x: number, z: number, pool: number): number {
	let best = -1;
	for (let i = 0; i < POOLS.length; i++) best = Math.max(best, fillOf(POOLS[i], pool) - rimOf(POOLS[i], i, x, z));
	for (const sp of SPILLS) {
		const [ax, az] = sp.a;
		const [bx, bz] = sp.b;
		const h = clamp(((x - ax) * (bx - ax) + (z - az) * (bz - az)) / ((bx - ax) ** 2 + (bz - az) ** 2));
		best = Math.max(best, (sp.w * clamp((pool - sp.from) / (1 - sp.from)) - Math.hypot(x - ax - (bx - ax) * h, z - az - (bz - az) * h)) * 2);
	}
	return best;
}
/** Whether a foot at (x, z) is in standing water. */
export const inWater = (x: number, z: number, pool: number): boolean => poolAt(x, z, pool) > 0;
/** The height of standing water's top. */
export const WATER_Y = FLOOR;

let canopy: Crown[] = [];
/** scene.ts hands in the crowns once the world is built (they are laid by its seeded dice). */
export function setCanopy(crowns: Crown[]) {
	canopy = crowns;
}

/**
 * How much of the rain is kept off a point, 0 (open sky) to 1 (dry): under the catwalk's deck and the machine's
 * body all of it, under a tree's crown most of it, more under two. A leaf in a crown is sheltered by the part of the
 * crown above it, so the top of the canopy is in the open and its underside is not.
 */
export function shelterAt(x: number, y: number, z: number, roofBuilt = false): number {
	if (x > CATWALK.x0 && x < CATWALK.x1 && z > CATWALK.z0 && z < CATWALK.z1 && y < CATWALK.y) return 1;
	if (x > M.x0 && x < M.x1 && z > M.z0 && z < M.z1 && y < 2) return 1;
	if (roofBuilt && underNestRoof(x, y, z)) return 1;
	let open = 1;
	for (const c of canopy) {
		const dx = (x - c.c[0]) / c.r[0];
		const dz = (z - c.c[2]) / c.r[2];
		const d2 = dx * dx + dz * dz;
		if (d2 >= 1) continue;
		// How much of this crown is above the point: all of it from below, none from its top.
		const above = clamp((c.c[1] + c.r[1] * Math.sqrt(1 - d2) - y) / (2 * c.r[1]));
		open *= 1 - 0.75 * above * (1 - d2 * 0.5);
	}
	return 1 - open;
}

/**
 * The rain falling on a point, 0..1: the weather's rain less what shelter keeps off, and, under leaves, the drips
 * that come late and go on after the shower (they follow how wet the leaves are, not the sky).
 */
export function rainAt(x: number, y: number, z: number, w: Weather, roofBuilt = false): number {
	const sh = shelterAt(x, y, z, roofBuilt);
	const under = (x > CATWALK.x0 && x < CATWALK.x1 && z > CATWALK.z0 && z < CATWALK.z1 && y < CATWALK.y) || (roofBuilt && underNestRoof(x, y, z));
	const drips = under || (x > M.x0 && x < M.x1 && z > M.z0 && z < M.z1) ? 0 : sh * 0.35 * clamp(w.wet * 1.5 - 0.3);
	return clamp(w.rain * (1 - sh) + drips);
}

/**
 * What a drop let go at (x, y, z) lands on: the height of the first thing under it (the catwalk's deck, a cabinet, a
 * crate, the stone, the ground) and whether that is one of the pad's hollows, where water stands in rain.
 */
export function landAt(x: number, y: number, z: number, roofBuilt = false): { y: number; water: boolean } {
	if (x > CATWALK.x0 && x < CATWALK.x1 && z > CATWALK.z0 && z < CATWALK.z1 && y > CATWALK.y + 0.1) return { y: CATWALK.y + 0.06, water: false };
	if (roofBuilt) {
		const rt = nestRoofTop(x, z);
		if (rt !== null && y > rt + 0.05) return { y: rt + 0.024, water: false };
	}
	const slab = slabAt(x, z, 0);
	const ground = slab ? FLOOR : heightAt(x, z);
	const s = solidAt(x, z);
	if (s && ground + s.h < y - 0.1) return { y: ground + s.h, water: false };
	return { y: ground, water: slab && poolAt(x, z, 1) > 0 };
}

/**
 * When the leaf with number `key` next lets its water go, at or after second `after`: the twin of the clock in
 * shaders.wgsl.ts `leafLoad` (it fills over `period` seconds, dumps, and springs back over the next second).
 */
export function leafDump(key: number, after: number): { at: number; period: number } {
	const fract = (x: number) => x - Math.floor(x);
	const period = 7 + 9 * fract(Math.fround(key) * 3.183);
	const phase = fract(Math.fround(key) * 1.618);
	return { at: (Math.ceil(after / period + phase) - phase) * period, period };
}

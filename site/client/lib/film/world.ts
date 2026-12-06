import type { Grade } from './grade';
import type { Rgb, Vec3 } from './math';

// ---------------------------------------------------------------------------------------------------------------
// What a scene asks the renderer to draw: its region (the World) and its objects (the Batch).

/**
 * The land a region stands on (land.ts bakes and weathers it): its kind, its size, the rivers carved in it and its
 * pads. What a kind makes of them is in terrain.wgsl.ts (`coast`, `glacier`, `alpine`, `islands`).
 */
export type Terrain = {
	kind: 'glacier' | 'alpine' | 'islands' | 'coast';
	/** Metres across the baked square (centred on the origin, mirrored beyond it). */
	extent: number;
	/** The highest the land reaches (metres), for early outs. */
	maxH: number;
	water: number;
	/**
	 * Points the land is held to, [x, z, radius, height], at most 8: a peak's summit (glacier, alpine), the flat top of
	 * a sea stack (islands), or the path's stations up the terraced mountain, in order (coast).
	 */
	pads: [number, number, number, number][];
	/**
	 * River polylines, each point [x, z, width, wall]: wall is the height of the canyon's rims over the river there
	 * (0 for open banks). At most 32 points in all, with one more between rivers.
	 */
	rivers: [number, number, number, number][][];
	/** The coast: the shoreline's z (the sea lies beyond it, toward +z) and a rocky headland [x, z, radius, height]. */
	shore?: { z: number; headland: [number, number, number, number] };
};

export type Region = 'sky' | 'canyon' | 'glacier' | 'alpine' | 'ocean' | 'islands' | 'valley' | 'space';
export const REGION: Record<Region, number> = { sky: 0, canyon: 1, glacier: 2, alpine: 3, ocean: 4, islands: 5, valley: 6, space: 7 };
export const TERRAIN_KIND = { glacier: 2, alpine: 3, islands: 4, coast: 5 } as const;

/** A chapter's world: where it is, its light, its weather and its grade. */
export type World = {
	region: Region;
	terrain: Terrain | null;
	/** Toward the sun (or the moon when `moon`), and its strength (1 = a clear day). */
	sun: Vec3;
	sunAmt: number;
	sunTint?: Rgb;
	moon?: boolean;
	exposure: number;
	/** The cloud layer: base and top (metres), coverage 0..1, density, kind (0 cumulus, 1 stratus sea, 2 storm deck). */
	clouds: { bottom: number; top: number; coverage: number; density: number; kind: 0 | 1 | 2; wind?: [number, number] } | null;
	/** Cloud towers ([x, z, radius, top]; a negative radius adds an anvil under the head) or holes (top < 0). At most 4. */
	features?: [number, number, number, number][];
	/** Water level (metres) where the region has open water, and the swell's amplitude. */
	water: number | null;
	waves?: number;
	/**
	 * The sea's clock (seconds). A scene whose objects ride the waves (client/lib/film/waves.ts `ride`) sets it to
	 * the time it asked `ride` for; unset, the water runs on the frame's time.
	 */
	waveTime?: number;
	/** Calm water under the dome: [x, z, radius]. */
	calm?: [number, number, number];
	aurora?: number;
	stars?: number;
	rain?: number;
	/** Height fog: density (per metre at sea level) and scale height (metres). */
	fog?: number;
	fogH?: number;
	/**
	 * A soft burn behind on-screen text that sits over bright sky: [x, y] in 0..1 of the view, a radius in view
	 * heights (twice as wide as tall), and how much it darkens at its centre.
	 */
	shade?: [number, number, number, number];
	/** A lightning flash's light: [x, y, z, strength]. */
	flash?: [number, number, number, number];
	tint?: Rgb;
	sat?: number;
	contrast?: number;
	vignette?: number;
	rays?: number;
	bloom?: number;
	snowline?: number;
	/** The region's look after the tone map: split toning, the black point, the accent, letterbox (grade.ts `LOOK`). */
	grade?: Grade;
	/** The lens: anamorphic flare (0.6 if unset), lateral colour fringe (1 if unset). */
	flare?: number;
	aberration?: number;
	/** How far the whole picture is faded to black (0..1), the spark's own light included. */
	black?: number;
	/** Where the reader's pointer touches the world: [x, y, z, strength], for a region that answers it. */
	poke?: [number, number, number, number];
};

export const MAX_OBJ = 64;
export const MAX_LIGHT = 8;

/**
 * The objects of one frame, in world metres: glows (points and segments, which also light what is near), and the
 * solid luminous forms. Every intensity is linear HDR.
 */
export class Batch {
	readonly obj = new Float32Array(MAX_OBJ * 16);
	readonly lit = new Float32Array(MAX_LIGHT * 12);
	n = 0;
	nl = 0;
	reset() {
		this.n = 0;
		this.nl = 0;
	}
	private put(v: number[]) {
		if (this.n >= MAX_OBJ) return;
		this.obj.set(v, this.n * 16);
		this.n++;
	}
	/** A point of light of radius `r` and colour `col` times `amt`. */
	glow(p: Vec3, r: number, col: Rgb, amt: number) {
		if (amt <= 0) return;
		this.put([p[0], p[1], p[2], 0, 0, 0, 0, r, col[0] * amt, col[1] * amt, col[2] * amt, 0, 0, 0, 0, 0]);
	}
	/**
	 * A living light (the elder light, the spark): a core of radius `r` that brightens all the way in, a body, a halo
	 * and a far veil, each a deeper colour, under a slow uneven corona. `restless` 0 is steady, 1 flickers like a
	 * flame; `heat` is how white its core burns (0..1); `seed` sets it apart from the other lights.
	 */
	orb(p: Vec3, r: number, col: Rgb, amt: number, restless = 0, heat = 0.6, seed = 0) {
		if (amt <= 0) return;
		this.put([p[0], p[1], p[2], 0, 1, restless, seed, r, col[0] * amt, col[1] * amt, col[2] * amt, heat, 0, 0, 0, 0]);
	}
	/** A line of light from a to b, `w` wide, its strength going from `ia` to `ib`; `ja`/`jb` mark joints shared with the next segment. */
	seg(a: Vec3, b: Vec3, w: number, col: Rgb, ia: number, ib: number, ja = false, jb = false, thread = false) {
		if (ia <= 0 && ib <= 0) return;
		this.put([a[0], a[1], a[2], 1, b[0], b[1], b[2], w, col[0], col[1], col[2], thread ? 1 : 0, ia, ib, ja ? 1 : 0, jb ? 1 : 0]);
	}
	/**
	 * A beam of light in haze from `a` to `b`: `wa` wide at a and `wb` at b, as bright as `amt` at a and `tail` times
	 * that at b. It shows by the haze it crosses, brightest seen down its length and where it points at the eye. With
	 * `column` it is a pillar of rising, shimmering filaments about a white-hot line (`seed` sets its pattern).
	 */
	beam(a: Vec3, b: Vec3, wa: number, wb: number, col: Rgb, amt: number, tail = 0, column = false, seed = 0) {
		if (amt <= 0) return;
		this.put([a[0], a[1], a[2], 8, b[0], b[1], b[2], wa, col[0] * amt, col[1] * amt, col[2] * amt, wb, tail, column ? 1 : 0, seed, 0]);
	}
	/** A pillar of light standing at `base`: `h` tall, `r` across, formed up to `form` (0..1). */
	spire(base: Vec3, h: number, r: number, form: number, col: Rgb, amt: number, phase: number) {
		this.put([base[0], base[1], base[2], 2, h, r, form, 0, col[0], col[1], col[2], amt, phase, 0, 0, 0]);
	}
	/** A glass dome over `c` of radius `r`; `hit` is where lightning last struck it (a unit vector from the centre) and `age` how long ago. */
	dome(c: Vec3, r: number, col: Rgb, amt: number, hit: Vec3, age: number) {
		this.put([c[0], c[1], c[2], 3, 0, 0, 0, r, col[0], col[1], col[2], amt, hit[0], hit[1], hit[2], age]);
	}
	/** A small ship at `p` (its waterline), turned by yaw, pitch and roll; `lamp` its cabin light. */
	ship(p: Vec3, yaw: number, pitch: number, roll: number, size: number, lamp: Rgb, amt: number) {
		this.put([p[0], p[1], p[2], 4, yaw, pitch, roll, size, lamp[0], lamp[1], lamp[2], amt, 0, 0, 0, 0]);
	}
	/** A lighthouse standing at `p`: `h` tall, `r` across at its foot, on a sea rock of radius `rock` (0 for none); its lantern room lit `lamp` times `amt`. */
	tower(p: Vec3, h: number, r: number, rock: number, lamp: Rgb, amt: number) {
		this.put([p[0], p[1], p[2], 6, h, r, rock, 0, lamp[0], lamp[1], lamp[2], amt, 0, 0, 0, 0]);
	}
	/**
	 * A monolith device standing at `p`, the size of a building: 0 server tower (4.6 units tall with its mast), 1
	 * desktop (a slab of screen 3 wide, 2.2 tall), 2 GPU (2.8 long, 1.4 tall), 3 firmware board (a plateau 2.5 wide
	 * leaning back to 2.1), 4 neural chip (a stele 2 wide, 2.2 tall). `size` is metres per unit, `wake` how far
	 * light has climbed it (0 dormant .. 1 lit), `next` whether it is still forming, `stir` how far the reader's
	 * pointer has stirred it (0..1, its light swells).
	 */
	device(kind: number, p: Vec3, yaw: number, size: number, wake: number, next: boolean, col: Rgb, stir = 0) {
		this.put([p[0], p[1], p[2], 5, yaw, size, kind, wake, col[0], col[1], col[2], next ? 1 : 0, stir, 0, 0, 0]);
	}
	/** A light on the land, water and clouds near it (no glow of its own): a point, or a line when `b` is given. */
	light(p: Vec3, col: Rgb, amt: number, soft: number, b?: Vec3) {
		if (this.nl >= MAX_LIGHT || amt <= 0) return;
		const e = b ?? p;
		this.lit.set([p[0], p[1], p[2], soft, col[0] * amt, col[1] * amt, col[2] * amt, b ? 1 : 0, e[0], e[1], e[2], 0], this.nl * 12);
		this.nl++;
	}
}

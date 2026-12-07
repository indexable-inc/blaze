/**
 * The place of "First fire": a clearing in a wood where a furnace-engine the size of a house sleeps under ivy and the
 * roots of a great tree. Cracked concrete slabs in front of it, a beige terminal on a crate wired to the machine,
 * cabinets of old computer hardware under a rusted catwalk, a leaning lamp post, crates, a camp stove, a puddle.
 *
 * Metres; y up; the slabs' top is `FLOOR`. The camera looks from +x +z, so a thing's +z face is the lit face on the
 * left of it in the picture and its +x face the shaded one on the right. `buildWorld` adds the solid parts to the
 * mesh and returns where plants.ts should grow things.
 */
import { Math } from './dmath';
import { type Collider, ROPE, type Strand, colliderDist, nearest } from './ivy';
import { type Rng, type V3, TAU, add, chain, clamp, cross, dot, fbm2, hex, lerp, lerp3, mulS, noise2, norm, rng, rotX, rotY, rotZ, smooth, spline, sub, translate } from './math';
import { SUN } from './engine';
import { MAT, type Mesh, WHO } from './mesh';
import type { Bounds } from './nav';

export const BONE = {
	robotBody: 1, robotHead: 2, robotArmL: 3, robotArmR: 4, robotKey: 5,
	foxBody: 6, foxHead: 7, foxTail: 8, foxTailTip: 9, foxEarL: 10, foxEarR: 11,
	reelA: 12, needleA: 13, needleB: 14, needleC: 15, reelB: 16, kettle: 17, lid: 19,
	// The crumb the robot holds out on its palm for a bird (behave.ts `Robot.crumb`): nothing, the rest of the time.
	crumb: 18,
	birdA: 20, birdAHead: 21, birdB: 22, birdBHead: 23,
	// Each bird's wings (an arm and a hand a side, so the hand folds at the wrist), its tail and its feet (birds.ts).
	birdAArmL: 48, birdAHandL: 49, birdAArmR: 50, birdAHandR: 51, birdATail: 52, birdAFeet: 53,
	birdBArmL: 54, birdBHandL: 55, birdBArmR: 56, birdBHandR: 57, birdBTail: 58, birdBFeet: 59,
	// The thorn (behave.ts scene `thorn`): the sliver, the strip wound on the paw, and the strip loose (story.ts poses them).
	thornSliver: 60, thornBand: 61, thornStrip: 62,
	// The red squirrel (squirrel.ts): its body, head, tail in three, fore legs, haunches, the nut, the crumbs falling.
	sqBody: 63, sqHead: 64, sqTailA: 65, sqTailB: 66, sqTailC: 67, sqFore: 68, sqHind: 69, sqNut: 70, sqCrumbs: 71,
	// What the robot builds (projects.ts), each part on its own bone wherever it is (on the scrap heap, in its hands,
	// laid out at its place, fitted): the bird feeder's post, tray, seed tin and seeds; the wind spinner's mast and vane;
	// the squirrel baffle's old pan; the nest roof's post, bracket arm and pitched awning sheet; 82.. the later works.
	feederPost: 72, feederTray: 73, feederTin: 74, feederSeeds: 75, spinMast: 76, spinVane: 77, bafflePan: 78, roofPost: 79, roofBrace: 80, roofSheet: 81,
} as const;
/** How many bones a frame has (engine.ts uploads them, shaders.wgsl.ts reads them): `BONE`, `WORLD_BONE` and rig.ts `ABONE` all fit under it. */
export const BONES = 88;

/** Bones the world moves itself (sky.ts), not the story: from 24 up. */
export const WORLD_BONE = { shade: 24, dial: 25 } as const;
/** Which of the firebox's gauges (`PLACES.needles`) is the day dial: its needle goes once round in a day. */
export const DAY_DIAL = 0;
/** The share of the dial's round that is night (the dark part of its face, at the bottom). */
export const DIAL_NIGHT = 27 / 72;
export const C = {
	iron: hex('#4a566b'), ironDark: hex('#343c4f'), ironPale: hex('#66758a'), rust: hex('#8f4f2b'), rustDark: hex('#6b3a2a'),
	beige: hex('#c9b994'), beigePale: hex('#e2d6b3'), beigeDark: hex('#a8977a'), cream: hex('#f3ecd2'),
	concrete: hex('#b1ab97'), concreteDark: hex('#8f8a7c'), concretePale: hex('#d0c9b0'),
	wood: hex('#8f6a42'), woodDark: hex('#6b4a32'), bark: hex('#5a4038'), barkDark: hex('#3f2d2c'),
	sumi: hex('#1f1d2b'), glass: hex('#232838'), verm: hex('#d6401c'), ember: hex('#ee7a2b'), yellow: hex('#f6c55a'),
	leaf: hex('#3f7a3f'), leafDark: hex('#2d5e3a'), leafDeep: hex('#1f4634'), leafPale: hex('#82ad45'), moss: hex('#4f8a6c'),
	rope: hex('#7d6e58'), brass: hex('#c9ab45'), red: hex('#b3321d'),
};

export const FLOOR = 0.1;
/** The crate the terminal stands on, the robot before it, the fox at the robot's side. */
/**
 * The desk stands before the cabinets, right of the firebox door's column on the picture: the stone straight below
 * the door (toward the camera) is left open, because that is where the fire lies mirrored when water stands there.
 */
export const DESK: V3 = [0.42, FLOOR, 0.78];
/**
 * How far the desk is turned about its middle (0: the screen faces +z, down-left on the picture). The crate, the
 * terminal, the keyboard before its screen and whoever types all turn with it: one axis, keyboard then screen.
 */
export const DESK_YAW = -0.35;
/** A point given in the desk's own frame (x along the screen, z out of it toward whoever types), in the world. */
export const onDesk = (dx: number, y: number, dz: number): V3 => [DESK[0] + dx * Math.cos(DESK_YAW) + dz * Math.sin(DESK_YAW), y, DESK[2] - dx * Math.sin(DESK_YAW) + dz * Math.cos(DESK_YAW)];
/** Where the robot types (behave.ts `SPOTS.terminal`), and the fox's place beside it, at its right hand. */
export const ROBOT: V3 = onDesk(0, FLOOR, 0.835);
export const FOX: V3 = onDesk(0.95, FLOOR, 0.6);
export const SCREEN: V3 = onDesk(0, FLOOR + 0.78, 0.1);
/** The keyboard's middle, at its key tops: squarely before the screen, at the desk's front edge. */
export const KEYS: V3 = onDesk(0, FLOOR + 0.495, 0.33);
export const STOVE: V3 = [-2.35, FLOOR, 2.75];
export const KETTLE_SPOUT: V3 = [STOVE[0] + 0.2, FLOOR + 0.62, STOVE[2]];
/** The machine's footprint. Its lit front is the z1 face. */
export const M = { x0: -5.0, x1: 0.4, z0: -5.0, z1: -1.5 };
const DOOR: V3 = [-3.55, 1.6, -1.7];
const BOILER = { y: 1.95, z: -3.25, r: 1.45, x0: -2.3, x1: 0.2 };
/** The great drum behind and above the boiler, its far end run into the bank under the tree. */
const REAR = { y: 2.55, z: -5.55, r: 1.75, x0: -5.3, x1: 2.3 };
const STACK: V3 = [-4.2, 3.0, -2.5];
/** The firebox: a riveted iron block left of the boiler, the door in its front (z1) face. */
const FIREBOX = { x0: -4.8, x1: -2.3, z0: -4.8, z1: DOOR[2], y0: 0.45, y1: 3.0 };
/** The steam chest on the firebox's roof: its middle and size (a lid 0.1 wider each way sits on it). */
const CHEST = { at: [-3.88, 3.33, -4.1] as V3, size: [1.75, 0.66, 1.3] as V3 };
/** The bank the great drum's far end is buried in: a mound, its middle and radii. */
const BANK = { at: [REAR.x1 + 0.3, -0.2, REAR.z - 0.1] as V3, r: [2.3, 2.9, 2.6] as V3 };
const POST: V3 = [-5.2, FLOOR, 2.3];
/**
 * The wire from the post's lamp to the catwalk's rail, sagging: the point `t` of the way along it (0 at the post, 1
 * at the catwalk). A bird sits on it (`PLACES.perches`, a little over its point 7/16) and may hop along it
 * (behave.ts `Sim.stirBird`).
 */
export function wireAt(t: number): V3 {
	const p = lerp3([POST[0] + 0.36, 3.42, POST[2]], [-2.28, 3.45, -0.92], t);
	return [p[0], p[1] - 0.55 * Math.sin(t * Math.PI), p[2]];
}
export const TREE: V3 = [3.7, 0, -5.4];

/**
 * Edges that drip when things are wet: from `a` to `b`, `n` drips, each falling `drop` metres. The catwalk's front
 * edge over the cabinets, its open end, the rim of the post's lamp shade. (The crowns' drips are laid in plants.ts.)
 */
export const DRIP_EDGES: { a: V3; b: V3; n: number; drop: number }[] = [
	{ a: [-2.28, 2.4, -0.9], b: [0.5, 2.4, -0.9], n: 30, drop: 2.4 },
	{ a: [0.52, 2.4, -1.8], b: [0.52, 2.4, -0.92], n: 5, drop: 2.25 },
	{ a: [POST[0] + 0.8, 3.05, POST[2] - 0.05], b: [POST[0] + 1.24, 3.05, POST[2] - 0.05], n: 4, drop: 2.9 },
];
export const PLACES = {
	door: [DOOR[0], DOOR[1] - 0.12, DOOR[2] + 0.2] as V3,
	grate: [-3.55, 0.75, -1.62] as V3,
	/** The machine's lamps, lowest first. */
	lamps: [[-2.5, 1.25, -1.6], [-4.7, 2.3, -1.6], [-2.25, 3.62, -0.98], [0.32, 3.62, -0.98], [-1.0, 4.3, BOILER.z], [STACK[0] + 0.62, 4.2, STACK[2] + 0.3]] as V3[],
	post: [POST[0] + 1.02, 3.02, POST[2] - 0.05] as V3,
	stackTop: [STACK[0], STACK[1] + 1.9, STACK[2]] as V3,
	/** What the post's lamp shade hangs from. */
	shadePivot: [POST[0] + 1.02, 3.32, POST[2] - 0.05] as V3,
	needles: [[-4.25, 2.55, -1.64], [-3.55, 2.55, -1.64], [-2.85, 2.55, -1.64]] as V3[],
	reels: [[-1.72, 1.42, -1.03], [-1.22, 1.42, -1.03]] as V3[],
	/** The firebox door's glass: its middle (x, y), its radius and its plane's z (it stands across x, facing the eye's side). */
	doorGlass: [DOOR[0], DOOR[1], 0.56, DOOR[2] + 0.05] as const,
	/** The tape unit's window: its middle (x, y) and half its width and height. */
	tapeWindow: [-1.475, 1.35, 0.475, 0.35] as const,
	cable: [] as V3[],
	/**
	 * The splice on the live (red) cable at the cabinets' foot, on the cable's middle: an old joint taped over, split,
	 * two strands of copper out of it, at the rim of the water before the firebox door. In hard rain it fizzes now and
	 * then (sky.ts `fizzesAt`): the sparks, steam and blue light are story.ts's, the sound ear.ts's and sound.ts's, the
	 * fox's flinch and the robot's look behave.ts's.
	 */
	splice: [-1.28, FLOOR + 0.05, -0.866] as V3,
	/**
	 * Where the two birds sit and which way they face (birds.ts `Spot`): on the hung wire a little over its point 7/16,
	 * and on the catwalk's rail. Set here, not by the mesh, so the simulation without a picture (the scripts) has them.
	 */
	perches: [{ at: add(wireAt(7 / 16), [0, 0.012, 0]), yaw: 0.9 }, { at: [0.5, 2.45 + 1.03, -0.92], yaw: -0.4 }] as { at: V3; yaw: number }[],
};

/**
 * Glass: one material for every pane and cover in the scene, a level per kind (the shader's `glassAt`). What makes
 * it read as glass is art, not optics: a highlight that stays put whatever is behind it, a pale rim at the frame,
 * what is behind it set back (tinted, darker toward the frame, cut by the frame's shadow), what glass collects
 * (soot, dust, rain in beads and runs that catch the light behind them), and a faint reflection, weighted to grazing
 * angles, of what the pools mirror: the sky, the ground before it, the lamps, the fire, and the robot or the fox
 * when one stands close. Never a mirror: at most `reflect` (0.15) of what the glass shows is reflection.
 * Where each kind is: the firebox door is `MAT.glow` slot 0, the lamps `MAT.glow` slots 2 to 8, the terminal's
 * screen `MAT.screen`, the tape reels `MAT.reel` (they are behind the window), the rest `MAT.glass` with the kind
 * as `param`.
 */
export const GLASS = { door: 0, gauge: 1, crt: 2, lamp: 3, tape: 4, visor: 5, husk: 6 } as const;
/**
 * Each kind's level. tint: what the glass does to what is behind it (at its edge most); reflect: the most of the
 * reflection, at a grazing look (a quarter of it face on); blur: how soft what it reflects is (0 crisp, 1 frosted);
 * dome: how far a flat cover is drawn as bulging; grime: soot or dust; depth: how far behind it what it covers
 * sits (the frame's shadow on it); shape: 0 two streaks across a flat pane, 1 a dot and an arc on a domed cover,
 * 2 a soft sheen (frosted or dusty), 3 a spot where curved glass turns to the eye.
 */
export const GLASS_KINDS: { tint: V3; reflect: number; blur: number; dome: number; grime: number; depth: number; shape: 0 | 1 | 2 | 3 }[] = [
	// The firebox door: thick old glass, smoky green-brown, sooted at the top where the smoke curls against it, the
	// fire well back behind it. The strongest highlight in the scene: it is the picture's middle.
	{ tint: [0.6, 0.68, 0.54], reflect: 0.15, blur: 0.2, dome: 0, grime: 0.85, depth: 1, shape: 0 },
	// The gauges: small domed covers, clear and clean (someone wipes them to read them). A crisp dot and an arc; the
	// needle sits a little back under the brass lip.
	{ tint: [0.96, 0.96, 0.9], reflect: 0.12, blur: 0, dome: 0.9, grime: 0.12, depth: 0.55, shape: 1 },
	// The terminal's tube: curved, faintly green, dim: its glow is what it shows; the sky and the lamps lie faint
	// across it.
	{ tint: [0.84, 0.95, 0.9], reflect: 0.07, blur: 0.45, dome: 0.5, grime: 0.08, depth: 0.25, shape: 1 },
	// The lamps' glass: frosted, glowing; next to nothing reflected, a soft sheen, beads in rain lit by the lamp.
	{ tint: [1, 0.97, 0.9], reflect: 0.04, blur: 1, dome: 0, grime: 0.15, depth: 0, shape: 2 },
	// The tape unit's window: a plain clear pane, a little blue, the reels behind it.
	{ tint: [0.84, 0.87, 0.95], reflect: 0.1, blur: 0.15, dome: 0, grime: 0.2, depth: 0.35, shape: 0 },
	// The robot's visor: dark, smooth, polished: a spot where it turns to the eye.
	{ tint: [1, 1, 1], reflect: 0.14, blur: 0.08, dome: 0, grime: 0, depth: 0, shape: 3 },
	// The dead hardware in the ferns: dust and moss over it, no clear highlight, a dull sheen.
	{ tint: [0.8, 0.9, 0.8], reflect: 0.08, blur: 0.6, dome: 0, grime: 0.9, depth: 0, shape: 2 },
];

/** The pad: flagstones `SLAB` square, `nx` by `nz` of them from (x0, z0). (The shader steps the water's edge by them.) */
export const SLAB = 1.2;
export const PAD = { x0: -6.2, z0: -1.46, nx: 8, nz: 4 };
const hash2 = (i: number, j: number) => {
	const s = Math.sin(i * 127.1 + j * 311.7) * 43758.5453;
	return s - Math.floor(s);
};
/** Whether slab (i, j) of the pad is still there: the ones at the worn edges are not. */
function slabThere(i: number, j: number): boolean {
	if (i < 0 || j < 0 || i >= PAD.nx || j >= PAD.nz) return false;
	if (i >= 3 && i <= 5 && j <= 2) return true;
	const edge = (i === 0 ? 1 : 0) + (j === PAD.nz - 1 ? 1 : 0) + (i === PAD.nx - 1 ? 1 : 0);
	return hash2(i, j) > 0.12 + 0.3 * edge;
}
/**
 * How far (x, z) is from the nearest slab as drawn (each one's square, `slabAt`'s own edge; 0 on or in one, a
 * knocked-off corner counted as there): what a ball over the ground keeps its height from (hull.ts `floorUnder`).
 */
export function slabGap(x: number, z: number): number {
	const i0 = Math.floor((x - PAD.x0) / SLAB);
	const j0 = Math.floor((z - PAD.z0) / SLAB);
	let best = Infinity;
	for (let i = i0 - 1; i <= i0 + 1; i++)
		for (let j = j0 - 1; j <= j0 + 1; j++) {
			if (!slabThere(i, j)) continue;
			const lx = PAD.x0 + i * SLAB + 0.03;
			const lz = PAD.z0 + j * SLAB + 0.03;
			const dx = Math.max(lx - x, 0, x - (lx + SLAB - 0.06));
			const dz = Math.max(lz - z, 0, z - (lz + SLAB - 0.06));
			best = Math.min(best, Math.sqrt(dx * dx + dz * dz));
		}
	return best;
}
/** True where a concrete slab covers the ground (its gaps do not count). */
export function slabAt(x: number, z: number, margin = 0.03): boolean {
	const u = (x - PAD.x0) / SLAB;
	const v = (z - PAD.z0) / SLAB;
	const i = Math.floor(u);
	const j = Math.floor(v);
	if (!slabThere(i, j)) return false;
	const fu = (u - i) * SLAB;
	const fv = (v - j) * SLAB;
	return fu > margin && fu < SLAB - margin && fv > margin && fv < SLAB - margin;
}
const inMachine = (x: number, z: number, m = 0) => (x > M.x0 - m && x < M.x1 + m && z > M.z0 - m && z < M.z1 + m) || (x > REAR.x0 - m && x < REAR.x1 + m && Math.abs(z - REAR.z) < REAR.r + m);

// ---- where things stand ----
// Every solid thing on the ground is placed here, once: the builders below draw from these lists, and `SOLIDS` is
// worked out from the same lists, so what is drawn and what a walker goes round cannot drift apart.
const CAB_Z = -1.03;
/** The cabinets in a row along the boiler's front: left edge, width, height. Their faces are at z = CAB_Z. */
const CABS = [{ x0: -2.05, w: 1.15, h: 1.75 }, { x0: -0.88, w: 0.95, h: 1.95 }, { x0: 0.1, w: 0.72, h: 1.4 }] as const;
/** Crates: centre, size (w along its own x, d along its own z), turn, and the height it stands at above the floor. */
export const CRATES = [
	{ x: -4.25, z: 1.15, w: 0.9, h: 0.62, d: 0.9, yaw: 0.2, up: 0 },
	{ x: -4.3, z: 1.2, w: 0.62, h: 0.42, d: 0.6, yaw: -0.3, up: 0.65 },
	{ x: -3.3, z: 0.7, w: 0.7, h: 0.5, d: 0.7, yaw: 0.5, up: 0 },
	{ x: 2.75, z: 0.55, w: 0.8, h: 0.55, d: 0.7, yaw: -0.35, up: 0 },
] as const;
/** The crate the terminal stands on. */
const DESK_CRATE = { x: onDesk(0, 0, 0.05)[0], z: onDesk(0, 0, 0.05)[2], w: 1.15, h: 0.4, d: 0.8, yaw: 0.05 + DESK_YAW };
/** Oil drums: `tilt` near a quarter turn is one lying on its side, its top toward -x. */
const DRUMS = [{ x: 1.7, z: -0.7, col: '#4f7fa3', tilt: 0 }, { x: 2.4, z: -0.9, col: '#b3562a', tilt: 0.1 }, { x: 1.6, z: 0.25, col: '#2f7d5c', tilt: Math.PI / 2 - 0.1 }] as const;
/** Lengths of pipe lying in the grass: one end, turn, length. */
const LOGS = [[-6.6, 4.6, 0.3, 2.2], [-6.4, 4.95, 0.34, 1.7], [4.3, 3.2, -0.7, 2.0]] as const;
/** Dead hardware on the quiet side: a tipped terminal, a cabinet half sunk. */
const HUSKS = { terminal: [3.4, 1.2] as const, cabinet: [5.2, -0.6] as const };
/**
 * What the robot builds (projects.ts says when each part is where): the bird feeder, a pipe planted on the open stone
 * out before the tape cabinets under the ivy, left of the desk, with a plank tray on top (`post` its foot, `len` its length, `r` its
 * radius and its foot plate's; the tray's half sizes and thickness, the seed tin's radius and height); and the scrap
 * heap the parts come from, among the stones left of the broken slabs, clear of the crates on the picture.
 */
export const WORKS = {
	feeder: { x: -1.14, z: 0.44, len: 0.64, r: 0.022, foot: 0.04, tray: { hx: 0.16, hz: 0.11, t: 0.024 }, tin: { r: 0.042, h: 0.085 } },
	heap: { x: -5.0, z: 0.3, r: 0.3, h: 0.3 },
	// The wind spinner: a mast stood in the grass left of the stone, by the socket, and on its top three cups on arms
	// that turn about it in the wind, the same from any side (`r`: a cup's reach from the hub; `cup`: its size).
	spinner: { x: -3.0, z: 0.2, len: 0.64, r: 0.018, vane: { r: 0.155, cup: 0.05 } },
	// The squirrel baffle: an old wide metal pan inverted and clamped round the feeder post (`y`: crown height over
	// FLOOR, `r`: dome rim radius, `h`: dome depth, `collar`: split iron collar depth under its crown).
	baffle: { y: 0.535, r: 0.145, h: 0.075, collar: 0.04 },
	// The nest roof: a flanged iron post planted on the stone beside the fox's nest (clear of the kettle stand and the
	// fox's ways), a forged cantilever bracket bolted to its top, and a pitched corrugated-tin and timber-batten roof
	// awning reaching out along `yaw` over the nest, high enough for the fox to sit under and open to the eye.
	roof: { x: -1.4, z: 2.08, len: 0.88, r: 0.024, foot: 0.044, yaw: -2.063, pitch: 0.14, brace: { len: 0.46, drop: 0.22 }, sheet: { x0: -0.04, x1: 0.88, z0: -0.38, z1: 0.2, t: 0.024 } },
} as const;
/** Height of the fitted nest roof's underside at (x, z), or null outside its awning footprint (projects.ts `roofStands`). */
export function nestRoofTop(x: number, z: number): number | null {
	const r = WORKS.roof;
	const s = r.sheet;
	const c = Math.cos(r.yaw);
	const sn = Math.sin(r.yaw);
	const dx = x - r.x;
	const dz = z - r.z;
	const lx = dx * c - dz * sn;
	const lz = dx * sn + dz * c;
	const cosP = Math.cos(r.pitch);
	if (lx < s.x0 * cosP || lx > s.x1 * cosP || lz < s.z0 || lz > s.z1) return null;
	return FLOOR + r.len + lx * Math.tan(r.pitch);
}
/** Whether (x, y, z) lies under the fitted nest roof's awning. */
export function underNestRoof(x: number, y: number, z: number): boolean {
	const top = nestRoofTop(x, z);
	return top !== null && y < top;
}
/**
 * The scrap heap as drawn, from its foot: a mound of earth, a blob of these radii sat on the ground and pushed out by
 * `bump`; and in it a pipe end (along its local y from 0), a wheel stood on edge (its axle along its local y; the rim
 * from `hub` out to `r`, `t` either side), a plank (a box of `size`) and an old tin (its local y up from 0), each
 * where it lies. worksMesh draws them; `heapDepth` measures a ball against them.
 */
const HEAP = {
	mound: { r: [WORKS.heap.r, WORKS.heap.h * 0.55, WORKS.heap.r * 0.85] as V3, bump: (d: V3) => 1 + 0.12 * noise2(d[0] * 5, d[2] * 5) },
	pipe: { at: chain(translate(-0.05, 0.12, -0.08), rotY(0.6), rotZ(-1.25)), r: 0.07, len: 0.5 },
	wheel: { at: chain(translate(0.1, 0.2, 0.05), rotY(-0.4), rotX(Math.PI / 2 - 0.25)), r: 0.17, hub: 0.1, t: 0.03 },
	plank: { at: chain(translate(-0.12, 0.13, 0.12), rotY(0.3), rotZ(0.35)), size: [0.42, 0.025, 0.1] as V3 },
	tin: { at: chain(translate(0.16, 0.1, -0.12), rotX(0.4)), r: 0.045, h: 0.09 },
};
/** A point in the frame `m` (a turn and a move, no scale) as seen from inside it. */
const inFrame = (m: Float32Array, p: V3): V3 => {
	const q: V3 = [p[0] - m[12], p[1] - m[13], p[2] - m[14]];
	return [m[0] * q[0] + m[1] * q[1] + m[2] * q[2], m[4] * q[0] + m[5] * q[1] + m[6] * q[2], m[8] * q[0] + m[9] * q[1] + m[10] * q[2]];
};
/** How far a point is outside a box of half sizes `h` about its middle (negative inside: how far in from its nearest face). */
const outOfBox = (p: V3, h: V3): number => {
	const d: V3 = [Math.abs(p[0]) - h[0], Math.abs(p[1]) - h[1], Math.abs(p[2]) - h[2]];
	return Math.hypot(Math.max(d[0], 0), Math.max(d[1], 0), Math.max(d[2], 0)) + Math.min(Math.max(d[0], d[1], d[2]), 0);
};
/** The mound's surface, finely: its smooth shape, which its few-sided mesh lies just inside (made once, when asked). */
let moundSkin: V3[] | null = null;
/**
 * How deep a ball of radius `r` at `p` is in the scrap heap as drawn (positive: in it, by so much; negative: clear of
 * it by so much): the mound, the pipe, the wheel, the plank and the tin. The heap's solid in `SOLIDS` is a round
 * about all of it, for walkers to go round; this is the heap itself, for what may lie on it.
 */
export function heapDepth(p: V3, r: number): number {
	const h = WORKS.heap;
	const q: V3 = [p[0] - h.x, p[1] - heightAt(h.x, h.z), p[2] - h.z];
	const [rx, ry, rz] = HEAP.mound.r;
	let worst = -Infinity;
	// The mound: inside its surface along the way out from its middle, and how far from it (the nearest of its fine skin).
	if (Math.hypot(q[0], q[2]) < rx + r && q[1] < ry * 1.35 * 1.12 + r) {
		if (!moundSkin) {
			moundSkin = [];
			for (let i = 0; i <= 48; i++)
				for (let j = 0; j < 96; j++) {
					const th = (i / 48) * Math.PI;
					const ph = (j / 96) * TAU;
					const d: V3 = [Math.sin(th) * Math.cos(ph), Math.cos(th), Math.sin(th) * Math.sin(ph)];
					const k = HEAP.mound.bump(d);
					moundSkin.push([d[0] * rx * k, Math.max(d[1] * ry * k, -ry * 0.35) + ry * 0.35, d[2] * rz * k]);
				}
		}
		let near = Infinity;
		for (const s of moundSkin) near = Math.min(near, Math.hypot(q[0] - s[0], q[1] - s[1], q[2] - s[2]));
		const n: V3 = [q[0] / rx, Math.max(q[1] - ry * 0.35, -ry * 0.35) / ry, q[2] / rz];
		const k = Math.hypot(n[0], n[1], n[2]);
		const inside = k < 1e-9 || k < HEAP.mound.bump([n[0] / k, n[1] / k, n[2] / k]);
		worst = Math.max(worst, inside ? r + near : r - near);
	}
	// The pipe: a tube of its radius along its length.
	const lp = inFrame(HEAP.pipe.at, q);
	worst = Math.max(worst, r - Math.hypot(Math.max(Math.hypot(lp[0], lp[2]) - HEAP.pipe.r, 0), Math.max(-lp[1], lp[1] - HEAP.pipe.len, 0)));
	// The wheel: its rim's cross-section, turned about its axle.
	const lw = inFrame(HEAP.wheel.at, q);
	const across = Math.hypot(lw[0], lw[2]);
	worst = Math.max(worst, r - Math.hypot(Math.max(HEAP.wheel.hub - across, across - HEAP.wheel.r, 0), Math.max(Math.abs(lw[1]) - HEAP.wheel.t, 0)));
	// The plank and the tin: a box each (the tin's about its middle, half its height up).
	const s = HEAP.plank.size;
	worst = Math.max(worst, r - outOfBox(inFrame(HEAP.plank.at, q), [s[0] / 2, s[1] / 2, s[2] / 2]));
	const lt = inFrame(HEAP.tin.at, q);
	worst = Math.max(worst, r - Math.hypot(Math.max(Math.hypot(lt[0], lt[2]) - HEAP.tin.r, 0), Math.max(-lt[1], lt[1] - HEAP.tin.h, 0)));
	return worst;
}
/** A signboard fallen off its post, its face blank. */
const SIGN = { x: -4.9, z: 3.35, yaw: 0.5 };
/** The wood: x, z, height, crown spread. Nothing tall stands toward the afternoon sun (the lower left). */
const WOOD: readonly (readonly [number, number, number, number])[] = [
	[-8.2, -6.4, 7.6, 3.0], [-3.2, -9.6, 8.4, 3.2], [1.0, -10.6, 8.2, 3.1], [8.2, -8.4, 7.6, 3.0], [-12.0, -2.6, 7.0, 2.9], [9.6, -3.8, 7.2, 2.8],
	[-10.5, -10.5, 8.6, 3.3], [-5.5, -13.5, 9.0, 3.4], [0.5, -14.5, 8.8, 3.3], [6.0, -13.0, 8.4, 3.2], [12.5, -10.0, 8.0, 3.2], [15.0, -5.5, 7.6, 3.0],
	[13.5, -0.5, 7.4, 2.9], [-14.5, -7.5, 7.8, 3.0], [-16.0, 1.0, 7.0, 2.8], [18.0, -2.0, 7.4, 2.9], [17.0, 3.5, 7.4, 2.8], [-18.0, -4.0, 7.6, 3.0],
	[-7.2, -9.8, 9.4, 3.0], [4.4, -9.4, 9.6, 3.0], [-11.4, -6.0, 8.8, 2.8], [-1.2, -12.2, 10.0, 3.2], [10.6, -6.4, 8.6, 2.8], [-15.5, -11.5, 9.5, 3.2],
];
const trunkOf = (h: number) => 0.34 + 0.05 * h;
/** The great tree's roots: over the boiler, over the flank, and one along the ground toward the slabs. */
const ROOTS: { pts: V3[]; r: number }[] = [
	{ pts: [[TREE[0] - 0.5, 0.9, TREE[2]], [2.4, 1.2, -4.6], [1.4, 1.5, -3.6], [0.75, 2.6, -3.3], [0.2, 3.3, -3.2], [-0.8, 3.45, -3.0], [-1.9, 3.2, -2.6]], r: 0.3 },
	{ pts: [[TREE[0] - 0.4, 0.7, TREE[2] + 0.4], [2.6, 0.5, -3.8], [1.5, 0.8, -2.6], [0.7, 1.4, -1.9], [0.55, 2.2, -1.9], [0.3, 2.9, -2.1]], r: 0.22 },
	{ pts: [[TREE[0] - 0.3, 0.5, TREE[2] + 0.6], [3.0, 0.3, -3.4], [2.2, 0.25, -2.0], [1.3, 0.12, -0.9], [0.9, 0.1, 0.2]], r: 0.2 },
	{ pts: [[TREE[0] - 0.6, 1.2, TREE[2] - 0.3], [2.0, 1.8, -5.0], [1.0, 2.5, -4.4], [0.3, 3.2, -4.3], [-1.2, 3.3, -4.2]], r: 0.24 },
];
/** Shallow water on the slabs that never dries: centre and radii in fair weather. A walker may cross it. */
export const PUDDLES = [{ x: 1.0, z: 2.55, rx: 0.9, rz: 0.58 }, { x: -3.85, z: 2.3, rx: 0.5, rz: 0.34 }] as const;
/**
 * The hollows of the pad, where water stands: the two that never dry (`PUDDLES`, which rain makes wider) and the
 * ones a shower fills. Centre, radii when brim-full, the turn of its long axis, `base` how full it is in fair
 * weather (0 dry), `order` how late in a shower it starts to fill (0 first; the later ones take the overflow of
 * the earlier). The shader draws the water from this list (shaders.wgsl.ts `poolDeep`) and water.ts answers the
 * same questions for feet and sound (`poolAt`): this list is the one home of where water lies.
 *
 * Placed where water earns its keep: before the firebox door, before the cabinets (their lamps lie in it), by the
 * fox's place at the desk, on the way to the stove, by the drums; the lamp's and the far one are the two that never
 * dry. (From this camera a thing's mirror image lies straight below it on the picture, as far below its foot as it
 * stands above it: the door's fire falls where the terminal and the cables are, and shows only between them.)
 */
export type Hollow = { x: number; z: number; rx: number; rz: number; yaw: number; base: number; order: number };
const BASE = 0.45;
export const POOLS: Hollow[] = [
	...PUDDLES.map((p, i): Hollow => ({ x: p.x, z: p.z, rx: p.rx / Math.sqrt(BASE), rz: p.rz / Math.sqrt(BASE), yaw: 0, base: BASE, order: 0.2 * i })),
	// Before the firebox door: its fire lies in it (the image's middle is near (-1.7, 0.35), 1.3 m long toward the eye
	// and 1.1 m across). Wide enough that there is open water on both sides of the image, and of one who stands at its edge.
	{ x: -1.9, z: 0.4, rx: 1.75, rz: 1.2, yaw: Math.PI / 4, base: 0, order: 0.1 },
	// Between the crates and the stove, in open stone: the crates stand in it.
	{ x: -2.9, z: 1.65, rx: 1.0, rz: 0.62, yaw: -0.5, base: 0, order: 0.3 },
	// Right of the desk, in open stone: the drums and the last cabinet lie in it. Long across the picture.
	{ x: 2.0, z: 1.3, rx: 1.0, rz: 0.7, yaw: -Math.PI / 4, base: 0, order: 0.2 },
];
/**
 * The one puddle that is mud: on the trodden way in, a step before the pad. Opaque brown water with no mirror image,
 * a little always there, more after rain; nothing grows in it. Flat, not a solid: a walker goes through it.
 */
export const MUD = { x: -1.3, z: 4.55, rx: 0.66, rz: 0.4, yaw: 0.35, base: 0.3 };
export function inMud(x: number, z: number, grow = 1): boolean {
	const c = Math.cos(MUD.yaw), s = Math.sin(MUD.yaw);
	const qx = ((x - MUD.x) * c + (z - MUD.z) * s) / MUD.rx, qz = (-(x - MUD.x) * s + (z - MUD.z) * c) / MUD.rz;
	return qx * qx + qz * qz < grow;
}
/** Whether a place on the pad is inside a hollow's outline when it is full (nothing is strewn there). */
export function inHollow(x: number, z: number): boolean {
	return POOLS.some((h) => {
		const c = Math.cos(h.yaw), s = Math.sin(h.yaw);
		const qx = ((x - h.x) * c + (z - h.z) * s) / h.rx, qz = (-(x - h.x) * s + (z - h.z) * c) / h.rz;
		return qx * qx + qz * qz < 1.15;
	});
}
/** Where a full hollow runs over into the next lower one: a thin stream from `a` to `b` (x, z), `w` wide, once `Weather.pool` passes `from`. */
export const SPILLS: { a: [number, number]; b: [number, number]; w: number; from: number }[] = [{ a: [1.6, 1.85], b: [1.25, 2.25], w: 0.075, from: 0.8 }];
/** The catwalk's deck: what is under it is out of the rain. */
/** The roof map: over a metre-square cell of the ground, how high the first thing that keeps rain off it is (scene.ts lays it; the shader's rain reads it). */
export const ROOF = { x0: -12, z0: -14, nx: 24, nz: 22 };
export const CATWALK = { x0: -2.28, x1: 0.5, z0: -1.82, z1: -0.92, y: 2.45 };

/**
 * The footprint of one solid thing, for whoever walks here. A box: centre (x, z), half-sizes `hx`, `hz` along its own
 * axes, its own x axis turned to (cos yaw, -sin yaw) in world x, z (the turn `rotY(yaw)` makes). A round one has `r`
 * as well (then hx = hz = r). `h`: how far it stands above the ground, metres: a low one can be stepped over.
 */
export type Solid = { name: string; x: number; z: number; hx: number; hz: number; yaw: number; r?: number; h: number };
const round = (name: string, x: number, z: number, r: number, h: number): Solid => ({ name, x, z, hx: r, hz: r, yaw: 0, r, h });
const boxed = (name: string, x: number, z: number, hx: number, hz: number, yaw: number, h: number): Solid => ({ name, x, z, hx, hz, yaw, h });
/** Stones: the lumps left of broken slabs, and boulders at the wood's edge. Laid from their own seed. */
const ROCKS: { x: number; z: number; size: number; moss: number; lump: boolean }[] = (() => {
	const r = rng(120501);
	const out: { x: number; z: number; size: number; moss: number; lump: boolean }[] = [];
	for (let j = 0; j < PAD.nz; j++)
		for (let i = 0; i < PAD.nx; i++)
			if (!slabThere(i, j) && hash2(i + 9, j) > 0.45) for (let k = 0; k < 3; k++) out.push({ x: PAD.x0 + (i + r.in(0.2, 0.8)) * SLAB, z: PAD.z0 + (j + r.in(0.2, 0.8)) * SLAB, size: r.in(0.12, 0.24), moss: 0, lump: true });
	for (let i = 0; i < 46; i++) {
		const a = r() * TAU;
		const d = r.in(5.5, 14);
		const x = -1 + Math.cos(a) * d * 1.3;
		const z = 0.5 + Math.sin(a) * d;
		const size = r.in(0.2, 0.6);
		const moss = r.in(0.3, 0.9);
		if (!inMachine(x, z, 1) && !slabAt(x, z, -0.4)) out.push({ x, z, size, moss, lump: false });
	}
	return out;
})();

/**
 * The places worth finding, up the meadow the fox explores (behave.ts `Fox.explore`): few and small, each with
 * something to nose at. `burrow`, a mouth in a low earth bank (the mouth faces `face`, a heading); `log`, a mossy
 * log with mushrooms at one end, lying along `face`, `len` long; `clover`, a patch a moth keeps to; `spanner`, an
 * old spanner dropped in the grass and grown over with fern. Round each the grass is short (`findClearing`), so the
 * fox at it is seen.
 */
export const FINDS = {
	burrow: { x: -9.4, z: -4.4, face: -1.28, len: 0 },
	log: { x: -7.5, z: -3.3, face: 0.6, len: 1.0 },
	clover: { x: -8.9, z: -2.6, face: 0, len: 0 },
	spanner: { x: -7.1, z: -1.3, face: 2.2, len: 0 },
} as const;
export type FindName = keyof typeof FINDS;
/** How far the burrow's bank of earth reaches round its middle. */
export const BURROW_R = 0.32;
/** The log's radius. */
export const LOG_R = 0.15;

/**
 * Everything a walker must go round, in world space. The cables on the slabs lie flat and are not here; nor is the
 * water (`PUDDLES`). story.ts and its helpers read this; nothing in this file may place a solid thing any other way.
 */
export const SOLIDS: Solid[] = [
	// The machine on its plinth, with what stands behind it, and the cabinets along its front.
	boxed('machine', (M.x0 + M.x1) / 2, (M.z0 + M.z1) / 2, (M.x1 - M.x0) / 2 + 0.15, (M.z1 - M.z0) / 2 + 0.15, 0, 5),
	boxed('machine-rear', (REAR.x0 + REAR.x1) / 2, REAR.z, (REAR.x1 - REAR.x0) / 2 + 0.3, REAR.r + 0.2, 0, 5),
	boxed('cabinets', (CABS[0].x0 + CABS[2].x0 + CABS[2].w) / 2, CAB_Z - 0.345, (CABS[2].x0 + CABS[2].w - CABS[0].x0) / 2 + 0.08, 0.38, 0, 2),
	boxed('socket', -2.7, M.z1 + 0.14, 0.27, 0.14, 0, 1),
	boxed('flank-pipe', 1.3, -2.15, 0.7, 0.3, 0, 2.6),
	boxed('desk', DESK_CRATE.x, DESK_CRATE.z, DESK_CRATE.w / 2, DESK_CRATE.d / 2, DESK_CRATE.yaw, 1.1),
	...CRATES.filter((c) => c.up === 0).map((c) => boxed('crate', c.x, c.z, c.w / 2, c.d / 2, c.yaw, c.h)),
	...DRUMS.map((d) => (d.tilt > 1 ? boxed('drum-lying', d.x - 0.46, d.z, 0.48, 0.33, 0, 0.64) : round('drum', d.x, d.z, 0.33, 0.92))),
	round('stove', STOVE[0], STOVE[2], 0.25, 0.75),
	round('post', POST[0], POST[2], 0.22, 3.4),
	// The robot's works (`WORKS`): the feeder's post by its foot plate (from the first, since the feeder is begun at the
	// opening, so no way is ever planned through where it will stand), and the scrap heap. (The spinner and the nest
	// roof have no static solid before they are built: the walkers go round their posts/awnings once fitted via
	// projects.ts `worksSoft`, and `WORKS_ROOF_SOLID` stands in for place-checking `roofBuild`/`roofFit`/`roofLay`.)
	round('works-feeder', WORKS.feeder.x, WORKS.feeder.z, WORKS.feeder.foot, FLOOR + WORKS.feeder.len + WORKS.feeder.tray.t),
	round('heap', WORKS.heap.x, WORKS.heap.z, WORKS.heap.r, heightAt(WORKS.heap.x, WORKS.heap.z) + WORKS.heap.h),
	...LOGS.map(([x, z, yaw, len]) => boxed('pipe-lying', x + (Math.cos(yaw) * len) / 2, z - (Math.sin(yaw) * len) / 2, len / 2, 0.18, yaw, 0.34)),
	round('husk-terminal', HUSKS.terminal[0], HUSKS.terminal[1], 0.5, 0.7),
	round('husk-cabinet', HUSKS.cabinet[0], HUSKS.cabinet[1], 0.6, 0.9),
	boxed('sign', SIGN.x, SIGN.z, 0.62, 0.42, SIGN.yaw, 0.5),
	round('great-tree', TREE[0], TREE[2], 1.6, 8),
	// The root that runs along the ground toward the slabs: low enough to step over.
	...Array.from({ length: 7 }, (_, i) => spline(ROOTS[2].pts, 0.35 + (i / 6) * 0.65)).map((p) => round('root', p[0], p[2], 0.2, 0.3)),
	...WOOD.map(([x, z, h]) => round('tree', x, z, trunkOf(h) * 1.6, h)),
	...ROCKS.map((k) => round(k.lump ? 'lump' : 'rock', k.x, k.z, k.size * 1.1, k.size * 0.55)),
	// The finds up the meadow that stand off the ground: the burrow's bank and the log. (Boxes, as the log lies; the
	// bank's corners are grass a walker keeps off. Not round: `KEEP`'s circles are for what stands, and grass grows
	// up round both.)
	// (Their tops as heights, as the others': the meadow lies a little above the slabs' level.)
	boxed('burrow', FINDS.burrow.x, FINDS.burrow.z, BURROW_R, BURROW_R, FINDS.burrow.face, heightAt(FINDS.burrow.x, FINDS.burrow.z) + 0.2),
	boxed('log', FINDS.log.x, FINDS.log.z, FINDS.log.len / 2 + 0.04, LOG_R + 0.03, FINDS.log.face, heightAt(FINDS.log.x, FINDS.log.z) + 2 * LOG_R + 0.04),
];
/** The nest roof's post as a solid once fitted, for stand-placement checks (`place.ts`, `projects.ts`, `hero-place-check.ts`) without placing a phantom obstacle on the pad before it is built. */
export const WORKS_ROOF_SOLID: Solid = round('works-roof', WORKS.roof.x, WORKS.roof.z, WORKS.roof.foot, FLOOR + WORKS.roof.len);
/**
 * The machine as the air knows it (flow.ts): the walker's `machine` and `machine-rear` are one padded block 5 m
 * high, a step-around; the wind needs its true masses, so the smoke leaves the stack's mouth, steam the firebox's
 * roof, and a leaf can lie on the boiler. Each stands on the ground to its top, like every `Solid`.
 */
export const MACHINE_AIR: Solid[] = [
	boxed('plinth', (M.x0 + M.x1) / 2, (M.z0 + M.z1) / 2, (M.x1 - M.x0) / 2 + 0.15, (M.z1 - M.z0) / 2 + 0.15, 0, 0.45),
	boxed('firebox', (FIREBOX.x0 + FIREBOX.x1) / 2, (FIREBOX.z0 + FIREBOX.z1) / 2, (FIREBOX.x1 - FIREBOX.x0) / 2, (FIREBOX.z1 - FIREBOX.z0) / 2, 0, FIREBOX.y1),
	boxed('steam-chest', CHEST.at[0], CHEST.at[2], CHEST.size[0] / 2 + 0.05, CHEST.size[2] / 2 + 0.05, 0, CHEST.at[1] + CHEST.size[1] / 2 + 0.06),
	// (Its mouth is open: what leaves it starts at its top.)
	round('stack', STACK[0], STACK[2], 0.56, STACK[1] + 1.88),
	boxed('boiler', (BOILER.x0 + BOILER.x1) / 2, BOILER.z, (BOILER.x1 - BOILER.x0) / 2, BOILER.r, 0, BOILER.y + BOILER.r),
	boxed('great-drum', (REAR.x0 + REAR.x1) / 2, REAR.z, (REAR.x1 - REAR.x0) / 2, REAR.r, 0, REAR.y + REAR.r),
	round('bank', BANK.at[0], BANK.at[2], BANK.r[0] * 0.8, BANK.at[1] + BANK.r[1] * 0.8),
];
/**
 * The trees as the air knows them (flow.ts): their trunks, to where the boughs leave them (`tree` below: 0.7 of the
 * height, flared at the foot, leaning a little). The walkers' `tree` is the step-around, a column as wide as the
 * crown's reach and as tall as the tree; the air goes through a crown, and its leaves are born there. Heights above
 * the ground, as in `SOLIDS`.
 */
export const TRUNKS_AIR: Solid[] = [round('great-tree', TREE[0], TREE[2], 0.95 * 1.2 + 0.3, 8.2 * 0.7), ...WOOD.map(([x, z, h]) => round('tree', x, z, trunkOf(h) * 1.26 + 0.3, h * 1.06 * 0.7))];
/**
 * The ground a walker may use (nav.ts `Bounds`): the slabs and the grass round them, in front of the machine, and the
 * meadow up the picture's left, behind the lamp post, as far as the trees and the stack's foot, where the fox goes
 * exploring (`FINDS`). The box less what of it is not that ground (`out`): the wood off the picture's left edge,
 * the grass the stack and the firebox hide, and all behind the machine's front line.
 */
export const WALK = {
	x0: -10.0,
	x1: 4.6,
	z0: -5.1,
	z1: 5.2,
	out: [
		{ x0: -10.0, x1: -7.4, z0: -0.8, z1: 5.2 },
		{ x0: -10.0, x1: -8.6, z0: -1.7, z1: -0.8 },
		{ x0: -5.3, x1: 4.6, z0: -5.1, z1: -1.25 },
		{ x0: -8.0, x1: -5.3, z0: -5.1, z1: -4.2 },
		{ x0: -7.0, x1: -5.3, z0: -4.2, z1: -3.5 },
		{ x0: -6.3, x1: -5.3, z0: -3.5, z1: -2.6 },
	],
};
/** How short the grass is at (x, z) for the finds' clearings: 1 as it grows, down to about a fifth at a find. */
export const findClearing = (x: number, z: number): number => {
	// (All of them lie up the meadow: a clearing reaches 0.95 m, none to x -6.1 or z -0.3.)
	if (x > -6.1 || z > -0.3) return 1;
	let k = 1;
	for (const f of Object.values(FINDS)) k = Math.min(k, 0.18 + 0.82 * smooth(0.35, 0.95, Math.hypot(x - f.x, z - f.z)));
	return k;
};
/** How the top of a place to stand lies: the `ground` (the slabs and the earth: `groundAt`), or `flat` at height `y`. */
export type Top = { kind: 'ground' } | { kind: 'flat'; y: number };
/**
 * A place a walker can stand, one level of the walkable world: the ground is level 0 (`WALK`, `SOLIDS`); the rest
 * are the raised places on the machine the fox climbs to on its outing up there (behave.ts `Fox.roofOuting`). `at`:
 * its footprint (nav.ts `Bounds`: where a body's middle may be); `top`: the height under a foot anywhere over it;
 * `solids`: what stands on it, as `SOLIDS` (tops as heights in the world, not above the level); `warm`: metal the
 * fire under it warms (it suns there); `spots`: what the fox goes to there (behave.ts `Fox.roofOuting`), facing
 * `face` (a heading). Ways from one level to another are `HOPS`; a walker is on one level at a time (behave.ts
 * `Mover.level`), and paths, the room it has and the ground under its feet are that level's.
 */
export type Surface = {
	name: string;
	at: Bounds;
	top: Top;
	solids: readonly Solid[];
	warm: boolean;
	spots: readonly { name: 'edge' | 'chimney' | 'vents' | 'moss'; x: number; z: number; face: number }[];
};
/** The drum the fox gets up on first: the green one's lid, inside its rim (the lathe's lid lies 0.879 above its foot, `props`). */
const STEP_DRUM = DRUMS[0];
const DRUM_LID = heightAt(STEP_DRUM.x, STEP_DRUM.z) + 0.02 + 0.879;
/** The catwalk's deck: the slats' tops (`cabinets`). */
const DECK = CATWALK.y + 0.05;
/** The firebox's roof, round the stack: moss over iron plate. */
const ROOF_Y = FIREBOX.y1;
export const SURFACES = [
	{ name: 'ground', at: WALK, top: { kind: 'ground' }, solids: SOLIDS, warm: false, spots: [] },
	{ name: 'drum', at: { x0: STEP_DRUM.x - 0.22, x1: STEP_DRUM.x + 0.22, z0: STEP_DRUM.z - 0.22, z1: STEP_DRUM.z + 0.22 }, top: { kind: 'flat', y: DRUM_LID }, solids: [], warm: false, spots: [] },
	{
		name: 'catwalk',
		at: { x0: CATWALK.x0 + 0.06, x1: CATWALK.x1 - 0.02, z0: CATWALK.z0 + 0.02, z1: CATWALK.z1 - 0.03 },
		top: { kind: 'flat', y: DECK },
		// The rail's posts along the front edge (`cabinets`).
		solids: [0, 1, 2, 3, 4].map((k) => round('rail-post', CATWALK.x0 + (k * (CATWALK.x1 - CATWALK.x0)) / 4, CATWALK.z1, 0.04, DECK + 1.0)),
		warm: false,
		spots: [],
	},
	{
		name: 'roof',
		at: { x0: FIREBOX.x0 + 0.05, x1: FIREBOX.x1 - 0.03, z0: FIREBOX.z0 + 0.05, z1: -2.08, out: [{ x0: FIREBOX.x0, x1: CHEST.at[0] + CHEST.size[0] / 2 + 0.08, z0: FIREBOX.z0, z1: CHEST.at[2] + CHEST.size[2] / 2 + 0.05 }] },
		top: { kind: 'flat', y: ROOF_Y },
		// The stack, and its foot's flange (paws keep off it; a head goes over it); the steam chest; the pipe from the dome
		// where it comes down onto the roof; the pipe along the front edge.
		solids: [
			round('stack', STACK[0], STACK[2], 0.64, STACK[1] + 1.95),
			round('stack foot', STACK[0], STACK[2], 0.8, STACK[1] + 0.14),
			boxed('steam-chest', CHEST.at[0], CHEST.at[2], CHEST.size[0] / 2 + 0.05, CHEST.size[2] / 2 + 0.05, 0, CHEST.at[1] + CHEST.size[1] / 2 + 0.06),
			round('pipe', -3.1, -3.9, 0.15, 3.6),
			boxed('pipe', (FIREBOX.x0 + 0.3 + FIREBOX.x1) / 2, -1.93, (FIREBOX.x1 - FIREBOX.x0 - 0.3) / 2, 0.1, 0, ROOF_Y + 0.4),
			// (The boiler's end, where it meets the roof: a wall where its round side stands a head's height over the roof.)
			boxed('boiler', (BOILER.x0 + BOILER.x1) / 2, BOILER.z - 0.2, (BOILER.x1 - BOILER.x0) / 2, 0.85, 0, BOILER.y + BOILER.r),
		],
		warm: true,
		// (Each where the fox fits facing it, whole, on the roof: the moss by the front pipe, the stack's warm side, the
		// steam chest, and the front edge by the landing, facing out over it toward where the robot keeps.)
		spots: [
			{ name: 'moss', x: -2.75, z: -2.7, face: Math.PI * 0.8 },
			{ name: 'chimney', x: -2.7, z: -2.5, face: Math.PI * 0.92 },
			{ name: 'vents', x: -3.1, z: -2.7, face: Math.PI * 0.75 },
			{ name: 'edge', x: -3.05, z: -2.85, face: Math.PI * 1.75 },
		],
	},
] as const satisfies readonly Surface[];
/**
 * How thick a raised place's top is taken to be (a lid, a deck, a plate): a part of a body over it and further under
 * it than this is under it, not in it (behave.ts `Fox.floorAt`, hero-nav-check's `flight`).
 */
export const TOP_DEPTH = 0.15;
/** A level: which of `SURFACES` a walker stands on. 0 is the ground. */
export type Level = number;
/** The level of the place named `name` in `SURFACES`. */
export const levelOf = (name: (typeof SURFACES)[number]['name']): Level => SURFACES.findIndex((s) => s.name === name);
/** A place the fox goes to up on the machine (`Surface.spots`). */
export type PerchSpot = Surface['spots'][number];
/**
 * A way between two levels: a jump from `a` on level `from` to `b` on level `to`, heading from one to the other (and
 * back the same way, `hopsFrom`). Every one is a scripted jump (behave.ts `Fox.jump`), never a path's step. The rise
 * is the tops' difference at the two ends; up or down is its sign. `clear`: how high over the higher end the arc's top
 * is (what it must get over on the way: the drum's rim, the deck's edge, the pipe along the front of the roof).
 */
export type Hop = { from: Level; to: Level; a: readonly [number, number]; b: readonly [number, number]; clear: number };
export const HOPS: readonly Hop[] = [
	{ from: 0, to: 1, a: [1.95, 0.5], b: [STEP_DRUM.x, STEP_DRUM.z], clear: 0.18 },
	{ from: 1, to: 2, a: [STEP_DRUM.x, STEP_DRUM.z], b: [0.15, -1.5], clear: 0.2 },
	{ from: 2, to: 3, a: [-1.7, -1.5], b: [-2.95, -2.75], clear: 0.55 },
];
/** The height of level `level`'s top at (x, z), for a level that is not the ground (`groundAt` is that). */
export function topAt(level: Level, x: number, z: number): number {
	const t: Top = SURFACES[level].top;
	if (t.kind === 'flat') return t.y;
	throw new Error(`topAt: level ${level} (${SURFACES[level].name}) is the ground: ask groundAt`);
}
/** The jumps off level `level`, each as from it: `a` where it springs from, `b` where it lands on level `to`. */
export function hopsFrom(level: Level): Leap[] {
	return HOPS.flatMap((h) => (h.from === level ? [{ to: h.to, a: h.a, b: h.b, clear: h.clear }] : h.to === level ? [{ to: h.from, a: h.b, b: h.a, clear: h.clear }] : []));
}
/** One jump as it is taken, from where a walker stands: from `a` to `b` on level `to` (a `Hop`, either way). */
export type Leap = { to: Level; a: readonly [number, number]; b: readonly [number, number]; clear: number };
/** The jumps from level `from` to level `to`, in order (the fewest: `HOPS` searched breadth first); none if they are one. */
export function hopRoute(from: Level, to: Level): Leap[] {
	const via = new Map<Level, { from: Level; leap: Leap }>();
	const q: Level[] = [from];
	for (let i = 0; i < q.length && !via.has(to); i++)
		for (const l of hopsFrom(q[i]))
			if (l.to !== from && !via.has(l.to)) {
				via.set(l.to, { from: q[i], leap: l });
				q.push(l.to);
			}
	if (from !== to && !via.has(to)) throw new Error(`hopRoute: no way from ${SURFACES[from].name} to ${SURFACES[to].name} in HOPS`);
	const out: Leap[] = [];
	for (let at = to; at !== from; ) {
		const v = via.get(at);
		if (!v) throw new Error(`hopRoute: lost the way back at ${SURFACES[at].name}`);
		out.unshift(v.leap);
		at = v.from;
	}
	return out;
}
/** The solid thing at (x, z), if any, counting a walker `margin` wide and stepping over anything up to `step` high. */
export function solidAt(x: number, z: number, margin = 0, step = 0): Solid | undefined {
	for (const s of SOLIDS) {
		if (s.h <= step) continue;
		const dx = x - s.x;
		const dz = z - s.z;
		if (s.r !== undefined) {
			if (dx * dx + dz * dz < (s.r + margin) ** 2) return s;
			continue;
		}
		const c = Math.cos(s.yaw);
		const n = Math.sin(s.yaw);
		if (Math.abs(dx * c - dz * n) < s.hx + margin && Math.abs(dx * n + dz * c) < s.hz + margin) return s;
	}
	return undefined;
}

// ---- the ground ----
/** The trodden way in from the bottom of the picture: 0..1. */
/** The middle of the worn path across the meadow at z (it runs from z 3.2 toward the picture's bottom). */
export const pathMid = (z: number): number => -2.2 + 0.9 * Math.sin(z * 0.45) + (z - 3.4) * 0.12;
export function pathAt(x: number, z: number): number {
	const cx = pathMid(z);
	return z > 3.2 ? 1 - smooth(0.25, 0.75, Math.abs(x - cx)) : 0;
}
export function heightAt(x: number, z: number): number {
	const far = smooth(2.5, 9, Math.hypot(x + 1.5, (z - 0.5) * 1.2));
	const base = 0.02 + far * (0.55 * (fbm2(x * 0.16 + 3, z * 0.16 + 9) - 0.45) + 0.12 * (noise2(x * 0.9, z * 0.9) - 0.5));
	return Math.max(base, -0.05) + 0.03 * (noise2(x * 2.3 + 5, z * 2.3) - 0.5);
}
/**
 * The ground's height under a walker's foot: the slabs' top (to 6 cm past their edge: a paw half on it is on it), or the
 * earth (behave.ts's walkers); on a raised `level` (`SURFACES`), its top.
 */
export const groundAt = (x: number, z: number, level: Level = 0) => (level ? topAt(level, x, z) : slabAt(x, z, -0.06) ? FLOOR : Math.max(heightAt(x, z), -0.02));
/**
 * The ground under a body as the picture draws it: the slabs' top to their own edge (not past it, as `groundAt` is for
 * a paw), else the earth. What a body lying, sitting or curled on the ground is kept over (behave.ts `Fox.fitBody`)
 * and what the collide check measures it against (hero-collide-check.ts).
 */
export const drawnGroundAt = (x: number, z: number) => (slabAt(x, z) ? FLOOR : Math.max(heightAt(x, z), -0.02));
/**
 * The ground as drawn, for small things on it (birds.ts's birds, worms.ts's worms): the slabs' top to within 3 cm of
 * an edge with no slab beyond (between two slabs there is no step), as the shader's `onSlab` draws it, else the earth.
 */
export function soilAt(x: number, z: number): number {
	const u = (x - PAD.x0) / SLAB;
	const v = (z - PAD.z0) / SLAB;
	const i = Math.floor(u);
	const j = Math.floor(v);
	if (!slabThere(i, j)) return heightAt(x, z);
	const fu = (u - i) * SLAB;
	const fv = (v - j) * SLAB;
	const e = Math.min(slabThere(i - 1, j) ? 9 : fu, slabThere(i + 1, j) ? 9 : SLAB - fu, slabThere(i, j - 1) ? 9 : fv, slabThere(i, j + 1) ? 9 : SLAB - fv);
	return e > 0.03 ? FLOOR : heightAt(x, z);
}
function groundColour(x: number, z: number): V3 {
	const n = fbm2(x * 0.5 + 20, z * 0.5 + 7);
	let c = lerp3(hex('#1f4634'), hex('#2d5e3a'), smooth(0.3, 0.7, n));
	c = lerp3(c, hex('#4a3a2c'), smooth(0.55, 0.75, fbm2(x * 0.9 + 80, z * 0.9 + 3)) * 0.6);
	c = lerp3(c, hex('#8f7a52'), pathAt(x, z) * 0.85);
	if (inMachine(x, z, 0.6)) c = hex('#3a3a36');
	return c;
}

function land(mb: Mesh) {
	const R = 24;
	const N = 120;
	const step = (2 * R) / N;
	const ps: V3[] = [];
	const ns: V3[] = [];
	const cols: V3[] = [];
	for (let j = 0; j <= N; j++)
		for (let i = 0; i <= N; i++) {
			const x = -R + i * step;
			const z = -R + j * step;
			const e = 0.2;
			ps.push([x, heightAt(x, z), z]);
			ns.push(norm([heightAt(x - e, z) - heightAt(x + e, z), 2 * e, heightAt(x, z - e) - heightAt(x, z + e)]));
			cols.push(groundColour(x, z));
		}
	const tris: number[] = [];
	for (let j = 0; j < N; j++)
		for (let i = 0; i < N; i++) {
			const a = j * (N + 1) + i;
			tris.push(a, a + N + 1, a + N + 2, a, a + N + 2, a + 1);
		}
	mb.with({ mat: MAT.ground, noline: true }, () => mb.smooth(ps, ns, tris, undefined, undefined, cols));
}

function slabs(mb: Mesh, r: Rng) {
	// What is left of the broken slabs, and the boulders round the clearing.
	for (const k of ROCKS) rock(mb, r, k.x, k.z, k.size, k.lump ? C.concreteDark : hex('#6e6a62'), k.moss);
	for (let j = 0; j < PAD.nz; j++)
		for (let i = 0; i < PAD.nx; i++) {
			if (!slabThere(i, j)) continue;
			const x0 = PAD.x0 + i * SLAB + 0.03;
			const z0 = PAD.z0 + j * SLAB + 0.03;
			const s = SLAB - 0.06;
			const tone = hash2(i * 3 + 1, j * 5 + 2);
			const col = lerp3(C.concrete, tone > 0.7 ? C.concretePale : C.concreteDark, Math.abs(tone - 0.5) * 0.9);
			// A corner knocked off some of them.
			const cut = hash2(i + 40, j + 17) > 0.62 ? r.in(0.18, 0.4) : 0;
			const poly: [number, number][] = cut ? [[x0 + s, z0], [x0 + s, z0 + s - cut], [x0 + s - cut, z0 + s], [x0, z0 + s], [x0, z0]] : [[x0 + s, z0], [x0 + s, z0 + s], [x0, z0 + s], [x0, z0]];
			mb.prism(poly, -0.05, FLOOR, { col, mat: MAT.stone, param: 40 + Math.floor(tone * 120), thin: true, shadeLow: 0.6 });
			// Cracks: a dark line or two wandering across.
			if (hash2(i + 5, j + 60) > 0.4) {
				let p: V3 = [x0 + r.in(0.1, s - 0.1), FLOOR + 0.004, z0 + 0.02];
				const dir = r.in(-0.5, 0.5);
				for (let k = 0; k < 5; k++) {
					const q: V3 = [clamp(p[0] + dir * 0.22 + r.s() * 0.12, x0 + 0.03, x0 + s - 0.03), p[1], Math.min(z0 + s - 0.02, p[2] + s / 5)];
					mb.tube([p, q], 0.012, 3, { col: hex('#4c4a4a'), noline: true, caps: false });
					p = q;
				}
			}
		}
}

function rock(mb: Mesh, r: Rng, x: number, z: number, size: number, col: V3, moss = 0) {
	const sx = size * r.in(0.8, 1.3);
	const sz = size * r.in(0.8, 1.3);
	const ph = r() * 10;
	mb.at(chain(translate(x, heightAt(x, z) - size * 0.2, z), rotY(r() * TAU)), () =>
		mb.blob([sx, size * r.in(0.55, 0.8), sz], (d) => 1 + 0.16 * Math.sin(d[0] * 4 + ph) * Math.cos(d[2] * 3.3 + ph), { col, mat: MAT.stone, param: Math.floor(moss * 255), rings: 5, seg: 8, sit: true, thin: true }),
	);
}

/** A disc, ring or dial that faces +z: the lathe's axis laid forward. */
const facing = (mb: Mesh, at: V3, fn: () => void) => mb.at(chain(translate(at[0], at[1], at[2]), rotX(Math.PI / 2)), fn);
/** Rivets in a row from `a` to `b`. */
function rivets(mb: Mesh, a: V3, b: V3, n: number, col: V3 = C.ironPale) {
	for (let i = 0; i < n; i++) mb.box(lerp3(a, b, n === 1 ? 0.5 : i / (n - 1)), [0.05, 0.05, 0.05], { col, noline: true });
}
/** A small caged lamp: its glass glows with `lit[slot]`. */
function lamp(mb: Mesh, p: V3, slot: number) {
	mb.box([p[0], p[1] - 0.13, p[2]], [0.16, 0.06, 0.16], { col: C.ironDark });
	mb.at(translate(p[0], p[1], p[2]), () => mb.blob([0.09, 0.11, 0.09], () => 1, { col: C.cream, mat: MAT.glow, param: slot, rings: 4, seg: 6, noline: true }));
	mb.box([p[0], p[1] + 0.13, p[2]], [0.14, 0.04, 0.14], { col: C.ironDark, noline: true });
}

function machine(mb: Mesh, r: Rng) {
	const iron = { col: C.iron, mat: MAT.iron, param: 90 };
	// The plinth.
	mb.box([(M.x0 + M.x1) / 2, 0.2, (M.z0 + M.z1) / 2], [M.x1 - M.x0 + 0.3, 0.5, M.z1 - M.z0 + 0.3], { col: C.concreteDark, mat: MAT.stone, param: 150, shadeLow: 0.6 });
	// The firebox: a riveted iron block, plates in courses.
	const { x0: fx0, x1: fx1, z0: fz0, z1: fz1, y0: fy0, y1: fy1 } = FIREBOX;
	mb.box([(fx0 + fx1) / 2, (fy0 + fy1) / 2, (fz0 + fz1) / 2], [fx1 - fx0, fy1 - fy0, fz1 - fz0], { ...iron, shadeLow: 0.75 });
	for (const y of [fy0 + 0.06, 1.0, 2.15, fy1 - 0.06]) {
		mb.box([(fx0 + fx1) / 2, y, fz1 + 0.012], [fx1 - fx0 + 0.04, 0.09, 0.03], { col: C.ironDark, mat: MAT.iron, param: 140, thin: true });
		rivets(mb, [fx0 + 0.1, y, fz1 + 0.035], [fx1 - 0.1, y, fz1 + 0.035], 17);
		mb.box([fx0 - 0.012, y, (fz0 + fz1) / 2], [0.03, 0.09, fz1 - fz0 + 0.04], { col: C.ironDark, mat: MAT.iron, param: 140, thin: true });
	}
	for (const x of [fx0 + 0.05, fx1 - 0.05]) {
		mb.box([x, (fy0 + fy1) / 2, fz1 + 0.012], [0.1, fy1 - fy0, 0.03], { col: C.ironDark, mat: MAT.iron, param: 140, thin: true });
		rivets(mb, [x, fy0 + 0.2, fz1 + 0.035], [x, fy1 - 0.2, fz1 + 0.035], 12);
	}
	// The door: a thick ring of bolts round dark glass, a hinge, a wheel handle (what the pointer presses: WHO.firebox).
	mb.with({ who: WHO.firebox }, () => {
		facing(mb, DOOR, () => {
			mb.lathe([[0.78, 0], [0.78, 0.1], [0.66, 0.16], [0.56, 0.12], [0.56, 0]], 24, { col: C.ironDark, mat: MAT.iron, param: 60 });
			mb.lathe([[0, PLACES.doorGlass[3] - DOOR[2]], [PLACES.doorGlass[2], PLACES.doorGlass[3] - DOOR[2]]], 24, { col: C.glass, mat: MAT.glow, param: 0, noline: true, caps: false });
			for (let i = 0; i < 12; i++) {
				const a = (i / 12) * TAU;
				mb.box([Math.cos(a) * 0.7, 0.13, Math.sin(a) * 0.7], [0.07, 0.06, 0.07], { col: C.brass, noline: true });
			}
		});
		mb.box([DOOR[0] - 0.84, DOOR[1], DOOR[2] + 0.08], [0.16, 0.5, 0.12], { col: C.ironDark });
		facing(mb, [DOOR[0] + 0.86, DOOR[1], DOOR[2] + 0.1], () => {
			mb.lathe([[0.15, 0], [0.15, 0.04], [0.11, 0.04], [0.11, 0]], 10, { col: C.red });
			mb.rod([0, 0, 0], [0, 0.1, 0], 0.03, 0.03, 6, { col: C.ironDark });
		});
	});
	// The ash grate under it: bars with the embers behind.
	mb.box([DOOR[0], 0.75, fz1 + 0.01], [1.1, 0.34, 0.04], { col: hex('#2f1e22'), mat: MAT.glow, param: 1, noline: true });
	for (let i = 0; i < 9; i++) mb.box([DOOR[0] - 0.5 + i * 0.125, 0.75, fz1 + 0.05], [0.045, 0.38, 0.05], { col: C.ironDark, thin: true });
	mb.box([DOOR[0], 0.54, fz1 + 0.12], [1.3, 0.06, 0.26], { col: C.ironDark });
	// Gauges: cream dials in brass, each needle on its own bone.
	// (The day dial is one thing to point at: WHO.dial, its brass, face and needle.)
	PLACES.needles.forEach((g, i) => mb.with({ who: i === DAY_DIAL ? WHO.dial : 0 }, () => {
		facing(mb, g, () => {
			mb.lathe([[0.22, -0.04], [0.22, 0.05], [0.17, 0.07], [0.17, 0.03]], 14, { col: C.brass });
			mb.lathe([[0, 0.03], [0.17, 0.03]], 14, { col: C.cream, mat: MAT.glass, param: GLASS.gauge, noline: true, caps: false });
		});
		// (Everything on the face is under the glass cover: the shader draws its highlight over the needle too.)
		mb.with({ mat: MAT.glass, param: GLASS.gauge }, () => {
			if (i === DAY_DIAL) {
				// The day dial: no figures. A pale face for the day with a sun at the top, a dark part at the bottom for the
				// night with a moon (a pale dot: a notched one read as a letter), and a needle (the world's own bone) that goes once round in a day, noon straight up.
				const half = Math.PI * DIAL_NIGHT;
				const wedge: [number, number][] = [[0, 0]];
				for (let k = 0; k <= 8; k++) {
					const a = -Math.PI / 2 - half + (2 * half * k) / 8;
					// (In the dial's own frame z runs down the wall.)
					wedge.push([Math.cos(a) * 0.168, -Math.sin(a) * 0.168]);
				}
				facing(mb, g, () => mb.prism(wedge, 0.03, 0.036, { col: hex('#27324e'), noline: true }));
				mb.box([g[0], g[1] + 0.115, g[2] + 0.038], [0.05, 0.05, 0.01], { col: C.yellow, noline: true });
				mb.box([g[0], g[1] - 0.115, g[2] + 0.041], [0.046, 0.046, 0.01], { col: C.cream, noline: true });
				mb.with({ bone: WORLD_BONE.dial }, () => mb.box([g[0], g[1] + 0.075, g[2] + 0.05], [0.03, 0.15, 0.012], { col: C.verm, noline: true }));
				mb.box([g[0], g[1], g[2] + 0.055], [0.045, 0.045, 0.02], { col: C.brass, noline: true });
				return;
			}
			for (let k = 0; k < 5; k++) {
				const a = Math.PI * (0.15 + 0.175 * k);
				mb.box([g[0] + Math.cos(a) * 0.13, g[1] + Math.sin(a) * 0.13, g[2] + 0.035], [0.02, 0.02, 0.01], { col: k === 4 ? C.red : C.sumi, noline: true });
			}
			mb.with({ bone: [BONE.needleA, BONE.needleB, BONE.needleC][i] }, () => mb.box([g[0], g[1] + 0.07, g[2] + 0.045], [0.022, 0.15, 0.012], { col: C.red, noline: true }));
			mb.box([g[0], g[1], g[2] + 0.05], [0.04, 0.04, 0.02], { col: C.sumi, noline: true });
		});
	}));
	// The stack: rings, a flared lip, rungs up its front.
	mb.at(translate(STACK[0], STACK[1], STACK[2]), () => {
		mb.lathe([[0.78, 0], [0.78, 0.14], [0.56, 0.26], [0.5, 1.2], [0.47, 1.72], [0.56, 1.77], [0.62, 1.92], [0.5, 1.95]], 16, { ...iron, param: 150 });
		for (const y of [0.5, 0.98, 1.44]) mb.lathe([[0.535, y - 0.04], [0.565, y], [0.535, y + 0.04]], 16, { col: C.ironDark, thin: true });
		mb.lathe([[0, 1.88], [0.5, 1.88]], 16, { col: hex('#14121a'), noline: true, caps: false });
		for (let k = 0; k < 6; k++) mb.box([0, 0.36 + k * 0.24, 0.56], [0.26, 0.03, 0.05], { col: C.rustDark, thin: true });
		// The bracket the stack's lamp stands on.
		mb.box([0.5, 1.02, 0.25], [0.5, 0.05, 0.16], { col: C.ironDark, thin: true });
	});
	// The boiler: a great drum on two saddles, banded and riveted, a steam dome on top.
	const B = BOILER;
	mb.at(chain(translate(B.x0, B.y, B.z), rotZ(-Math.PI / 2)), () => {
		const L = B.x1 - B.x0;
		mb.lathe([[B.r, 0], [B.r, L], [B.r * 0.93, L + 0.14], [B.r * 0.7, L + 0.27], [0, L + 0.33]], 28, { ...iron, param: 110 });
		for (const u of [0.12, 0.38, 0.64, 0.9]) {
			mb.lathe([[B.r + 0.005, u * L - 0.07], [B.r + 0.04, u * L - 0.06], [B.r + 0.04, u * L + 0.06], [B.r + 0.005, u * L + 0.07]], 28, { col: C.ironDark, mat: MAT.iron, param: 170, thin: true });
			for (let k = 0; k < 20; k++) {
				const a = (k / 20) * TAU;
				if (Math.sin(a) < -0.5) continue;
				mb.box([Math.cos(a) * (B.r + 0.05), u * L, Math.sin(a) * (B.r + 0.05)], [0.05, 0.05, 0.05], { col: C.ironPale, noline: true });
			}
		}
		// The end plate: a manhole with a ring of bolts.
		mb.lathe([[0.5, L + 0.3], [0.5, L + 0.38], [0.42, L + 0.4], [0, L + 0.4]], 14, { col: C.rustDark, mat: MAT.iron, param: 200 });
		for (let k = 0; k < 10; k++) mb.box([Math.cos((k / 10) * TAU) * 0.44, L + 0.41, Math.sin((k / 10) * TAU) * 0.44], [0.06, 0.04, 0.06], { col: C.ironPale, noline: true });
	});
	for (const x of [B.x0 + 0.5, B.x1 - 0.5]) mb.box([x, 0.75, B.z], [0.5, 0.7, 2.5], { col: C.ironDark, mat: MAT.iron, param: 120, top: [1, 0.72] });
	mb.at(translate(-1.0, B.y + B.r - 0.08, B.z), () => {
		mb.lathe([[0.5, 0], [0.5, 0.42], [0.42, 0.58], [0.2, 0.68], [0, 0.7]], 16, { ...iron, param: 80 });
		mb.lathe([[0.52, 0.06], [0.55, 0.1], [0.52, 0.14]], 16, { col: C.brass, thin: true });
		mb.rod([0.2, 0.6, 0], [0.2, 0.95, 0], 0.045, 0.03, 6, { col: C.brass });
	});
	// Pipes: from the dome down to the firebox, along the front, and down the shaded flank into the ground.
	const pipe = (pts: V3[], rad: number, col: V3, n = 24) => {
		mb.tube(Array.from({ length: n + 1 }, (_, i) => spline(pts, i / n)), rad, 8, { col, mat: MAT.iron, param: 130 });
		for (const t of [0.25, 0.7]) {
			const p = spline(pts, t);
			const q = spline(pts, t + 0.02);
			mb.rod(p, add(p, mulS(norm(sub(q, p)), 0.1)), rad + 0.03, rad + 0.03, 8, { col: C.ironDark, thin: true });
		}
	};
	pipe([[-1.35, B.y + B.r + 0.3, B.z], [-1.8, B.y + B.r + 0.75, B.z], [-2.6, 3.7, B.z - 0.2], [-3.1, 3.5, -3.9], [-3.1, 3.0, -3.9]], 0.11, C.rust);
	pipe([[fx0 + 0.3, 3.0, -2.0], [fx0 + 0.3, 3.3, -1.95], [-3.0, 3.32, -1.9], [-2.3, 3.2, -1.95], [-2.1, 2.9, -1.9], [-2.1, 2.6, -1.84]], 0.08, C.ironPale);
	for (const p of LOW_PIPES.slice(1)) pipe(p.pts, p.r, p.col, p.n);
	// A valve wheel where the front pipe turns.
	facing(mb, [-2.1, 2.75, -1.72], () => mb.lathe([[0.17, 0], [0.17, 0.04], [0.12, 0.04], [0.12, 0]], 10, { col: C.red }));
	// A round vent in the plinth's flank that glows when the fire is up.
	mb.at(chain(translate(M.x1 + 0.16, 0.24, -3.2), rotZ(-Math.PI / 2)), () => {
		mb.lathe([[0.2, 0], [0.2, 0.04], [0.15, 0.04]], 10, { col: C.ironDark });
		mb.lathe([[0, 0.02], [0.15, 0.02]], 10, { col: hex('#2f1e22'), mat: MAT.glow, param: 1, noline: true, caps: false });
	});
	PLACES.lamps.forEach((p, i) => lamp(mb, p, 2 + i));
	rear(mb, pipe);
	void r;
}

/**
 * What makes the engine the size of a house: a great drum behind and above the boiler, its far end run into the bank
 * under the tree; a steam chest on the firebox's roof with louvres and a second pair of gauges; headers, vents and
 * the fat pipes that tie them to the boiler in front.
 */
function rear(mb: Mesh, pipe: (pts: V3[], rad: number, col: V3, n?: number) => void) {
	const R = REAR;
	const L = R.x1 - R.x0;
	const iron = { col: hex('#4a4f58'), mat: MAT.iron, param: 150 };
	mb.at(chain(translate(R.x0, R.y, R.z), rotZ(-Math.PI / 2)), () => {
		mb.lathe([[0, -0.36], [R.r * 0.62, -0.3], [R.r * 0.92, -0.14], [R.r, 0], [R.r, L]], 32, iron);
		for (let u = 0.55; u < L - 0.3; u += 1.08) {
			mb.lathe([[R.r + 0.005, u - 0.09], [R.r + 0.05, u - 0.08], [R.r + 0.05, u + 0.08], [R.r + 0.005, u + 0.09]], 32, { col: C.ironDark, mat: MAT.iron, param: 190, thin: true });
			for (let k = 0; k < 30; k++) {
				const a = (k / 30) * TAU;
				// Only where they can be seen: the top and the front.
				if (Math.cos(a) > 0.25 || Math.sin(a) < -0.3) continue;
				mb.box([Math.cos(a) * (R.r + 0.06), u, Math.sin(a) * (R.r + 0.06)], [0.06, 0.06, 0.06], { col: C.ironPale, noline: true });
			}
		}
		// Seams along it, plate by plate.
		for (const a of [Math.PI * 0.62, Math.PI * 0.86, Math.PI * 1.1]) {
			for (let u = 0.2; u < L - 0.2; u += 0.36) mb.box([Math.cos(a) * (R.r + 0.03), u, Math.sin(a) * (R.r + 0.03)], [0.05, 0.05, 0.05], { col: C.ironPale, noline: true });
		}
	});
	// Its cradles, deep in the ground.
	for (const x of [R.x0 + 1.0, R.x0 + 3.6]) mb.box([x, 0.5, R.z], [0.8, 1.5, 3.2], { col: C.concreteDark, mat: MAT.stone, param: 190, top: [1, 0.7] });
	// The steam chest on the firebox's roof: plates, a row of louvres that glow with the fire, a relief valve.
	const c0 = CHEST.at;
	mb.box(c0, CHEST.size, { col: C.iron, mat: MAT.iron, param: 110, shadeLow: 0.8 });
	mb.box([c0[0], c0[1] + 0.34, c0[2]], [1.85, 0.06, 1.4], { col: C.ironDark, mat: MAT.iron, param: 150, thin: true });
	rivets(mb, [c0[0] - 0.8, c0[1] + 0.22, c0[2] + 0.665], [c0[0] + 0.8, c0[1] + 0.22, c0[2] + 0.665], 9);
	for (let k = 0; k < 5; k++) {
		mb.box([c0[0] + 0.28 + k * 0.13, c0[1] - 0.08, c0[2] + 0.655], [0.07, 0.3, 0.02], { col: hex('#2f1e22'), mat: MAT.glow, param: 1, noline: true });
		mb.box([c0[0] + 0.28 + k * 0.13, c0[1] + 0.09, c0[2] + 0.675], [0.1, 0.03, 0.05], { col: C.ironDark, noline: true });
	}
	for (const dx of [-0.55, -0.12]) {
		facing(mb, [c0[0] + dx, c0[1] - 0.02, c0[2] + 0.66], () => {
			mb.lathe([[0.19, -0.02], [0.19, 0.05], [0.145, 0.07], [0.145, 0.03]], 12, { col: C.brass });
			mb.lathe([[0, 0.03], [0.145, 0.03]], 12, { col: C.cream, noline: true, caps: false });
		});
		mb.at(chain(translate(c0[0] + dx, c0[1] - 0.02, c0[2] + 0.7), rotZ(dx < -0.3 ? 0.7 : -0.4)), () => mb.box([0, 0.055, 0], [0.02, 0.12, 0.012], { col: C.red, noline: true }));
	}
	mb.at(translate(c0[0] - 0.5, c0[1] + 0.36, c0[2] - 0.2), () => {
		mb.lathe([[0.13, 0], [0.13, 0.3], [0.18, 0.34], [0.18, 0.4], [0.08, 0.44], [0, 0.44]], 10, { col: C.brass });
		mb.rod([0, 0.44, 0], [0.26, 0.56, 0], 0.025, 0.025, 5, { col: C.ironDark, thin: true });
		mb.at(translate(0.28, 0.56, 0), () => mb.blob([0.06, 0.06, 0.06], () => 1, { col: C.red, rings: 4, seg: 6 }));
	});
	// A header along the drum's crown with mushroom vents, and a pair of gauges on a board.
	pipe([[R.x0 + 0.9, R.y + R.r + 0.14, R.z + 0.5], [-1.8, R.y + R.r + 0.14, R.z + 0.5], [1.2, R.y + R.r + 0.14, R.z + 0.5]], 0.085, C.ironPale, 20);
	for (const x of [-3.4, -1.3, 0.7]) {
		mb.at(translate(x, R.y + R.r - 0.05, R.z - 0.1), () => {
			mb.lathe([[0.2, 0], [0.2, 0.34], [0.16, 0.36]], 10, { col: C.rustDark, mat: MAT.iron, param: 200 });
			mb.lathe([[0.36, 0.38], [0.3, 0.5], [0.1, 0.58], [0, 0.59]], 10, { col: C.rust, mat: MAT.iron, param: 170 });
			mb.lathe([[0.36, 0.38], [0.2, 0.36]], 10, { col: hex('#2f1e22'), mat: MAT.glow, param: 1, noline: true, caps: false });
		});
	}
	const gb: V3 = [0.05, R.y + R.r + 0.05, R.z + 1.15];
	mb.box([gb[0], gb[1] - 0.45, gb[2] - 0.03], [0.07, 0.7, 0.07], { col: C.ironDark, thin: true });
	mb.box(gb, [0.95, 0.5, 0.06], { col: C.ironDark, mat: MAT.iron, param: 90 });
	for (const dx of [-0.23, 0.23]) {
		facing(mb, [gb[0] + dx, gb[1], gb[2] + 0.03], () => {
			mb.lathe([[0.2, -0.02], [0.2, 0.05], [0.155, 0.07], [0.155, 0.03]], 12, { col: C.brass });
			mb.lathe([[0, 0.03], [0.155, 0.03]], 12, { col: C.cream, noline: true, caps: false });
		});
		mb.at(chain(translate(gb[0] + dx, gb[1], gb[2] + 0.075), rotZ(dx < 0 ? 0.9 : 0.35)), () => mb.box([0, 0.06, 0], [0.022, 0.13, 0.012], { col: C.red, noline: true }));
	}
	// The fat pipes: the drum to the boiler's crown; the drum down its front into the ground by the roots; a
	// riser up the chest's corner.
	pipe([[-2.3, R.y + R.r - 0.1, R.z + 0.4], [-2.3, R.y + R.r + 0.5, R.z + 1.0], [-2.1, 4.3, -4.0], [-1.9, 3.7, -3.5], [-1.9, 3.3, -3.4]], 0.17, C.rust, 22);
	pipe(LOW_PIPES[0].pts, LOW_PIPES[0].r, LOW_PIPES[0].col, LOW_PIPES[0].n);
	pipe([[c0[0] + 0.7, c0[1] + 0.3, c0[2] - 0.45], [c0[0] + 0.7, 4.25, c0[2] - 0.45], [c0[0] + 0.9, 4.45, R.z + 1.2], [c0[0] + 1.0, 4.1, R.z + 0.9]], 0.09, C.ironPale, 16);
	// The bank the drum's far end is buried in.
	mb.at(translate(BANK.at[0], BANK.at[1], BANK.at[2]), () => mb.blob(BANK.r, () => 1, { col: hex('#254a33'), mat: MAT.ground, rings: 8, seg: 14, noline: true }));
}

/** The cabinets of old computer hardware in front of the boiler, and the catwalk over them. */
function cabinets(mb: Mesh, r: Rng) {
	const z1 = CAB_Z;
	const cab = ({ x0, w, h }: { x0: number; w: number; h: number }, col: V3, face: (cx: number, top: number) => void) => {
		const cx = x0 + w / 2;
		mb.group(() => {
			mb.box([cx, FLOOR + h / 2, z1 - 0.34], [w - 0.04, h, 0.68], { col, shadeLow: 0.7 });
			mb.box([cx, FLOOR + 0.05, z1 - 0.34], [w, 0.1, 0.72], { col: C.beigeDark });
		});
		mb.box([cx, FLOOR + h + 0.015, z1 - 0.34], [w - 0.1, 0.03, 0.6], { col: C.beigeDark, noline: true });
		face(cx, FLOOR + h);
	};
	// The tape unit: two reels behind a dark window, keys below.
	cab(CABS[0], C.beige, (cx, top) => {
		const [wx, wy, ww, wh] = PLACES.tapeWindow;
		mb.box([wx, wy, z1 + 0.006], [ww * 2, wh * 2, 0.02], { col: C.glass, mat: MAT.glass, param: GLASS.tape, noline: true });
		PLACES.reels.forEach((p, i) =>
			// (Each a round flange; its face, with the three openings and the tape behind them, is the shader's: it draws
			// the reel turning as the eye sees it, MAT.reel. Nothing here is on a bone.)
			{
				facing(mb, [p[0], p[1], z1 + 0.02], () => mb.lathe([[0.2, 0], [0.2, 0.03], [0.06, 0.03], [0.06, 0]], 12, { col: C.cream, mat: MAT.glass, param: GLASS.tape, thin: true }));
				mb.box([p[0], p[1], z1 + 0.053], [0.42, 0.42, 0.006], { col: C.cream, mat: MAT.reel, param: i, noline: true });
			},
		);
		mb.box([cx, top - 1.02, z1 + 0.01], [0.95, 0.16, 0.03], { col: C.beigeDark, mat: MAT.panel, param: (0 << 4) | 8, noline: true });
		for (let k = 0; k < 6; k++) mb.box([cx - 0.36 + k * 0.145, top - 1.25, z1 + 0.03], [0.1, 0.07, 0.05], { col: k === 5 ? C.verm : C.cream, thin: true });
		for (let k = 0; k < 5; k++) mb.box([cx, top - 1.42 - k * 0.05, z1 + 0.006], [0.9, 0.02, 0.02], { col: C.beigeDark, noline: true });
	});
	// The lamp panel: rows of small lights, switches, a paper tape slot.
	cab(CABS[1], C.beigePale, (cx, top) => {
		mb.box([cx, top - 0.52, z1 + 0.01], [0.78, 0.74, 0.03], { col: C.sumi, mat: MAT.panel, param: (5 << 4) | 6, noline: true });
		for (let k = 0; k < 7; k++) mb.box([cx - 0.33 + k * 0.11, top - 1.08, z1 + 0.03], [0.04, 0.1, 0.05], { col: C.ironPale, noline: true });
		mb.box([cx, top - 1.32, z1 + 0.01], [0.6, 0.05, 0.03], { col: C.sumi, noline: true });
		mb.box([cx - 0.1, top - 1.4, z1 + 0.03], [0.22, 0.14, 0.01], { col: C.cream, noline: true });
	});
	// A low unit with a small round screen and a vent.
	cab(CABS[2], C.beige, (cx, top) => {
		facing(mb, [cx - 0.08, top - 0.36, z1], () => {
			mb.lathe([[0.22, 0], [0.22, 0.04], [0.18, 0.05]], 12, { col: C.beigeDark, thin: true });
			mb.lathe([[0, 0.03], [0.18, 0.03]], 12, { col: hex('#1b3a34'), mat: MAT.panel, param: (2 << 4) | 1, noline: true, caps: false });
		});
		for (let k = 0; k < 6; k++) mb.box([cx, top - 0.8 - k * 0.07, z1 + 0.006], [0.5, 0.03, 0.02], { col: C.beigeDark, noline: true });
	});
	// The catwalk: a frame, slats with gaps, a rail on posts, brackets back to the boiler, a ladder at the open end.
	const { x0, x1, z0: za, z1: zb, y } = CATWALK;
	const rustM = { col: C.rust, mat: MAT.iron, param: 210 };
	for (const z of [za, zb]) mb.box([(x0 + x1) / 2, y, z], [x1 - x0, 0.1, 0.07], rustM);
	for (let x = x0 + 0.06; x < x1; x += 0.155) mb.box([x, y + 0.03, (za + zb) / 2], [0.11, 0.035, zb - za], { ...rustM, col: lerp3(C.rust, C.rustDark, r()), thin: true });
	for (let x = x0; x <= x1 + 0.01; x += (x1 - x0) / 4) {
		mb.rod([x, y, zb], [x, y + 1.0, zb], 0.03, 0.03, 5, { col: C.rustDark });
		mb.rod([x, y - 0.05, za], [x, y - 0.7, za - 0.05], 0.03, 0.03, 5, { col: C.rustDark, thin: true });
	}
	for (const h of [0.55, 1.0]) mb.rod([x0, y + h, zb], [x1, y + h, zb], 0.028, 0.028, 5, { col: C.rust });
	for (const z of [za + 0.15, zb - 0.1]) mb.rod([x1 + 0.06, FLOOR, z], [x1 + 0.06, y + 0.9, z], 0.03, 0.03, 5, { col: C.rustDark });
	for (let k = 0; k < 9; k++) mb.rod([x1 + 0.06, FLOOR + 0.25 + k * 0.26, za + 0.15], [x1 + 0.06, FLOOR + 0.25 + k * 0.26, zb - 0.1], 0.02, 0.02, 4, { col: C.rust, thin: true });
}

/** Cross sections of the monitor casting, from the rubber glass seal back to the neck of the tube. */
function monitor(mb: Mesh, salvaged: boolean) {
	const section = (cx: number, cy: number, w: number, h: number, cut: number, z: number): V3[] => [
		[cx - w + cut, cy - h, z], [cx + w - cut, cy - h, z], [cx + w, cy - h + cut, z], [cx + w, cy + h - cut, z],
		[cx + w - cut, cy + h, z], [cx - w + cut, cy + h, z], [cx - w, cy + h - cut, z], [cx - w, cy - h + cut, z],
	];
	const housing = salvaged ? C.rope : C.beige;
	const lip = salvaged ? C.beigeDark : C.beigePale;
	const screen = section(-0.027, 0.428, 0.247, 0.197, 0.02, 0.113);
	let prev = screen;
	mb.group(() => {
		const band = (ring: V3[], col: V3) => {
			mb.with({ col }, () => {
				for (let i = 0; i < ring.length; i++) {
					const j = (i + 1) % ring.length;
					mb.quad(prev[i], ring[i], ring[j], prev[j]);
				}
			});
			prev = ring;
		};
		band(section(-0.027, 0.428, 0.27, 0.22, 0.034, 0.137), C.sumi);
		band(section(-0.027, 0.428, 0.283, 0.238, 0.04, 0.15), housing);
		band(section(0, 0.404, 0.342, 0.277, 0.049, 0.15), lip);
		band(section(0, 0.404, 0.36, 0.295, 0.055, 0.119), lip);
		band(section(0, 0.404, 0.36, 0.295, 0.055, 0.044), housing);
		band(section(0, 0.402, 0.334, 0.27, 0.047, 0.036), C.woodDark);
		band(section(0, 0.402, 0.334, 0.27, 0.047, -0.164), housing);
		band(section(0, 0.37, 0.246, 0.194, 0.042, -0.382), housing);
		mb.with({ col: salvaged ? C.ironDark : C.beigeDark }, () => {
			for (let i = 1; i < prev.length - 1; i++) mb.tri(prev[0], prev[i + 1], prev[i]);
		});
	});
	// The bezel masks the four corners of the glass. Keep the live phosphor on its original UVs.
	mb.with({ col: salvaged ? hex('#1b3a34') : C.sumi, mat: salvaged ? MAT.glass : MAT.screen, param: salvaged ? GLASS.husk : 0, noline: true }, () =>
		mb.quad([-0.28, 0.226, 0.112], [0.226, 0.226, 0.112], [0.226, 0.63, 0.112], [-0.28, 0.63, 0.112], [0, 1, 1, 1, 1, 0, 0, 0]));
	// Stamped louvers on the broad side of the shell. The stripped set has an empty bay and two card edges.
	mb.box([0.334, 0.444, -0.067], [0.004, 0.238, 0.15], { col: salvaged ? C.sumi : C.beigeDark, noline: true });
	for (let i = 0; i < (salvaged ? 2 : 4); i++) {
		mb.at(chain(translate(0.339, 0.359 + i * 0.056, -0.067), rotZ(-0.25)), () =>
			mb.box([0, 0, 0], [0.015, 0.023, 0.14], { col: salvaged ? C.rust : lip, noline: true }));
	}
	if (!salvaged) {
		mb.box([0.15, 0.166, 0.153], [0.135, 0.03, 0.016], { col: C.ironDark, noline: true });
		mb.box([0.191, 0.166, 0.164], [0.037, 0.019, 0.011], { col: C.verm, noline: true });
	}
}

/** The terminal on its packing crate, with a separate keyboard, a mug and cards. */
function terminal(mb: Mesh, r: Rng) {
	crate(mb, r, DESK_CRATE.x, DESK_CRATE.z, DESK_CRATE.w, DESK_CRATE.h, DESK_CRATE.d, DESK_CRATE.yaw);
	// A shallow parts drawer let into the end of the keeper's crate. Its folded pull sits inside the corner stiles.
	mb.at(chain(translate(DESK_CRATE.x, DESK[1] + 0.192, DESK_CRATE.z), rotY(DESK_CRATE.yaw), translate(DESK_CRATE.w / 2 - 0.041, 0, 0)), () => {
		mb.box([0, 0, 0], [0.012, 0.197, 0.56], { col: C.woodDark, thin: true });
		mb.box([0.01, 0, 0], [0.018, 0.169, 0.526], { col: C.rope, mat: MAT.iron, param: 50, thin: true });
		mb.box([0.025, 0.018, 0], [0.014, 0.057, 0.158], { col: C.sumi, noline: true });
		mb.at(chain(translate(0.03, 0.039, 0), rotZ(-0.4)), () =>
			mb.box([0, 0, 0], [0.021, 0.042, 0.183], { col: C.beigeDark, thin: true }));
		for (const side of [-1, 1]) mb.box([0.022, 0.05, side * 0.23], [0.009, 0.019, 0.019], { col: C.ironDark, noline: true });
	});
	const top = DESK[1] + 0.4;
	// In the desk's own frame (`onDesk`): the screen faces +z, the keyboard lies before it.
	mb.at(chain(translate(DESK[0], 0, DESK[2]), rotY(DESK_YAW)), () => {
		const x = 0;
		const z = 0;
		// (The box, its screen and the keyboard are what the pointer presses: WHO.terminal; not the mug or the cards.)
		mb.with({ who: WHO.terminal }, () => {
			mb.box([0, top + 0.046, -0.106], [0.55, 0.092, 0.426], { col: C.beigeDark, top: [0.9, 0.86] });
			mb.box([0, top + 0.113, -0.105], [0.39, 0.06, 0.28], { col: C.ironDark, thin: true });
			mb.at(translate(0, top, 0), () => monitor(mb, false));
			// The keyboard, squarely before the screen: a wedge with rows of keys, its lead into the terminal's front.
			mb.at(translate(0, top, 0.33), () => {
				mb.box([0, 0.023, 0], [0.606, 0.045, 0.23], { col: C.beigeDark });
				mb.at(chain(translate(0, 0.05, 0), rotX(0.12)), () => {
					mb.box([0, 0, 0], [0.62, 0.034, 0.24], { col: C.beige, top: [0.97, 0.93], thin: true });
					mb.box([0, 0.018, 0], [0.568, 0.006, 0.176], { col: C.ironDark, noline: true });
					const cap = (x: number, z: number, w: number, col: V3) =>
						mb.box([x, 0.031, z], [w, 0.025, 0.047], { col, top: [0.9, 0.88], noline: true });
					for (let row = 0; row < 2; row++) {
						for (let k = 0; k < 7; k++) cap(-0.248 + k * 0.064 + row * 0.011, -0.058 + row * 0.058, 0.055, C.cream);
						cap(0.223, -0.058 + row * 0.058, 0.098, row ? C.verm : C.beigeDark);
					}
					cap(-0.225, 0.058, 0.084, C.beigePale);
					cap(-0.016, 0.058, 0.308, C.cream);
					cap(0.211, 0.058, 0.122, C.beigePale);
				});
				mb.tube([[-0.2, 0.04, -0.12], [-0.25, 0.016, -0.155], [-0.2, 0.05, -0.2]], 0.014, 4, { col: C.sumi, noline: true });
			});
		});
		// A mug at the left hand, and a stack of punched cards at the right.
		mb.at(translate(x - 0.47, top, z + 0.24), () => mb.lathe([[0.05, 0], [0.055, 0.11], [0.045, 0.11], [0.045, 0.02]], 8, { col: C.verm, thin: true }));
		for (let k = 0; k < 4; k++) mb.at(chain(translate(x + 0.45, top + 0.008 + k * 0.012, z + 0.3), rotY(Math.PI / 2 + r.s() * 0.3)), () => mb.box([0, 0, 0], [0.2, 0.012, 0.1], { col: C.cream, thin: true }));
	});
}

function crate(mb: Mesh, r: Rng, x: number, z: number, w: number, h: number, d: number, yaw: number, y0 = FLOOR) {
	mb.at(chain(translate(x, y0, z), rotY(yaw)), () => {
		const n = Math.max(2, Math.round(h / 0.14));
		const rise = (h - 0.035) / n;
		const lid = lerp3(C.wood, C.beigeDark, 0.42);
		mb.group(() => {
			for (let k = 0; k < n; k++) {
				const timber = { col: lerp3(C.wood, C.woodDark, r() * 0.7), mat: MAT.wood };
				const y = (k + 0.5) * rise;
				if (k < n - 1) {
					mb.box([0, y, 0], [w - 0.09, rise - 0.01, d - 0.09], timber);
				} else {
					// The end plank is cut away below the lid for a hand. Leave real depth behind the opening.
					const grip = d * 0.37;
					const end = (d - 0.09 - grip) / 2;
					for (const side of [-1, 1]) mb.box([0, y, side * (grip + end) / 2], [w - 0.09, rise - 0.01, end], timber);
					mb.box([0, y + rise * 0.30, 0], [w - 0.09, rise * 0.33, grip], timber);
					mb.box([0, y - rise * 0.08, 0], [w - 0.19, rise * 0.8, grip], { col: C.woodDark, mat: MAT.wood });
				}
			}
		});
		const foot = y0 > FLOOR ? 0.025 : 0;
		for (const sx of [-1, 1]) for (const sz of [-1, 1])
			mb.box([sx * (w / 2 - 0.044), (h * 0.96 - foot) / 2, sz * (d / 2 - 0.045)], [0.088, h * 0.96 + foot, 0.09], { col: C.woodDark, mat: MAT.wood, thin: true });
		// A flush diagonal plank fits between the stiles, with vertical saw cuts at both ends.
		if (y0 === FLOOR) {
			const span = w - 2 * 0.088, low = 0.012, high = h - 0.04;
			const boardHeight = 0.103, thickness = 0.032, midY = (low + high) / 2;
			const matrix = translate(0, midY, d / 2 - 0.045 + thickness / 2);
			matrix[1] = (high - low - boardHeight) / span;
			mb.at(matrix, () => {
				mb.box([0, 0, 0], [span, boardHeight, thickness], { col: C.woodDark, mat: MAT.wood });
				for (const s of [-1, 1]) mb.box([s * (span / 2 - 0.045), 0, thickness / 2 + 0.002], [0.029, 0.029, 0.004], { col: C.ironDark, noline: true });
			});
		}
		for (let i = 0; i < 3; i++)
			mb.box([0, h - 0.015, (i - 1) * d / 3], [w - 0.012, 0.04, d / 3 - 0.008], { col: i === 1 ? C.wood : lid, mat: MAT.wood, thin: true });
		for (const s of [-1, 1]) {
			const x = s * (w / 2 - 0.09);
			const strap = { col: C.ironDark, mat: MAT.iron, param: 92, thin: true };
			mb.group(() => {
				mb.box([x, h + 0.009, 0], [0.051, 0.009, d], strap);
				mb.box([x, h - 0.027, d / 2], [0.051, 0.08, 0.012], strap);
			});
		}
	});
}

function props(mb: Mesh, r: Rng) {
	// The lamp post: leaning, an arm, a shade with a bulb that still works.
	const lean = 0.11;
	mb.at(chain(translate(POST[0], POST[1], POST[2]), rotZ(-lean)), () => {
		mb.lathe([[0.2, 0], [0.2, 0.12], [0.1, 0.3], [0.065, 0.5], [0.055, 3.3], [0.08, 3.34], [0, 3.4]], 8, { col: C.ironDark, mat: MAT.iron, param: 160 });
		mb.tube([[0, 3.1, 0], [0.3, 3.36, 0], [0.62, 3.3, 0]], 0.03, 5, { col: C.ironDark });
		mb.with({ bone: WORLD_BONE.shade }, () =>
			mb.at(chain(translate(0.66, 3.1, 0), rotZ(lean)), () => {
				mb.lathe([[0.04, 0.2], [0.1, 0.16], [0.26, 0], [0.24, -0.02]], 10, { col: C.rustDark, mat: MAT.iron, param: 220 });
				mb.at(translate(0, -0.06, 0), () => mb.blob([0.12, 0.12, 0.12], () => 1, { col: C.cream, mat: MAT.glow, param: 8, rings: 4, seg: 7, noline: true }));
			}),
		);
	});
	// A wire from the post to the catwalk, sagging: a bird sits on it.
	const wire = Array.from({ length: 17 }, (_, i): V3 => wireAt(i / 16));
	const wireLen = wire.reduce((a, q, i) => (i ? a + Math.hypot(...sub(q, wire[i - 1])) : 0), 0);
	// It sways (the vertex shader moves a `wire` by its place along its length, given in decimetres).
	mb.tube(wire, 0.014, 4, { col: C.sumi, mat: MAT.wire, param: Math.round(wireLen * 10), noline: true });
	// Crates by the post, one open, straw in it; a drum; a coil of cable.
	for (const c of CRATES) crate(mb, r, c.x, c.z, c.w, c.h, c.d, c.yaw, FLOOR + c.up);
	for (const { x, z, col, tilt } of DRUMS) {
		const paint = hex(col);
		const steel = { col: lerp3(paint, C.ironDark, 0.67), mat: MAT.iron, param: 90 };
		// The horizontal drum beds into the verge on its rolling hoops.
		mb.at(chain(translate(x, heightAt(x, z) + (tilt > 1 ? 0.245 : 0.02), z), rotZ(tilt)), () => {
			mb.lathe([[0.297, 0.015], [0.294, 0.12], [0.307, 0.25], [0.307, 0.68], [0.294, 0.81], [0.297, 0.9]], 12, { col: paint, mat: MAT.iron, param: 168 });
			for (const y of [0.26, 0.65])
				mb.lathe([[0.305, y - 0.035], [0.325, y - 0.014], [0.325, y + 0.012], [0.305, y + 0.033]], 12, { ...steel, thin: true });
			for (const top of [false, true]) {
				mb.at(chain(translate(0, top ? 0.888 : 0.025, 0), rotX(top ? 0 : Math.PI)), () => {
					mb.lathe([[0.295, -0.02], [0.31, 0], [0.31, 0.027], [0.286, 0.029], [0.272, 0.006]], 12, steel);
					mb.lathe([[0.272, 0.006], [0.238, 0.006], [0.213, -0.009], [0, -0.009]], 12, { col: lerp3(paint, C.beigeDark, 0.42), thin: true });
					if (top) {
						for (const [bx, bz, rad] of [[0.115, 0.09, 0.055], [-0.12, -0.09, 0.034]]) {
							mb.at(translate(bx, 0, bz), () =>
								mb.lathe([[rad, -0.009], [rad, 0.015], [rad * 0.75, 0.022]], 6, { col: C.brass, caps: true, thin: true }));
						}
						mb.box([0.115, 0.023, 0.09], [0.049, 0.005, 0.009], { col: C.woodDark, noline: true });
					}
				});
			}
		});
	}
	// The camp stove, and the kettle on it.
	mb.at(translate(STOVE[0], STOVE[1], STOVE[2]), () => {
		for (let k = 0; k < 3; k++) {
			const a = (k / 3) * TAU + 0.4;
			const dx = Math.cos(a), dz = Math.sin(a);
			mb.tube([[dx * 0.20, 0.009, dz * 0.20], [dx * 0.16, 0.027, dz * 0.16], [dx * 0.112, 0.27, dz * 0.112], [dx * 0.137, 0.325, dz * 0.137]], 0.015, 5, { col: C.ironDark, thin: true });
		}
		mb.lathe([[0.14, 0.2], [0.16, 0.28], [0.1, 0.3]], 10, { col: hex('#4f7fa3'), thin: true });
		mb.lathe([[0, 0.29], [0.1, 0.29]], 8, { col: C.ember, mat: MAT.glow, param: 10, noline: true, caps: false });
		// The kettle rides its own bone (picked up and carried by the robot to put out the tail fire: behave.ts
		// `Robot.kettle`); its lid's bone rides on it (story.ts).
		mb.with({ bone: BONE.kettle }, () => {
		mb.lathe([[0.112, 0.321], [0.151, 0.332], [0.17, 0.365]], 12, { col: C.ironDark, thin: true });
		mb.lathe([[0.17, 0.365], [0.184, 0.404], [0.174, 0.474], [0.139, 0.519], [0.102, 0.546], [0.105, 0.559]], 12, { col: C.beigePale });
		// A pressed spout, broad at its soldered root, flares around a dark open mouth at the steam source.
		const mouth: V3 = [0.229, 0.603, -0.035];
		mb.tube([[0.13, 0.436, 0.035], [0.181, 0.462, 0.027], [0.196, 0.518, 0.012], [0.206, 0.57, -0.014], mouth],
			(t) => t < 0.75 ? lerp(0.062, 0.025, t / 0.75) : lerp(0.025, 0.036, (t - 0.75) * 4), 8, { col: C.beige });
		mb.rod([0.222, 0.593, -0.029], [0.225, 0.597, -0.031], 0.029, 0.028, 8, { col: C.sumi, noline: true });
		// The bail swings on two iron lugs. Its bent wire clears the lid and carries a separate wood grip.
		mb.at(rotY(0.21), () => {
			for (const side of [-1, 1]) {
				mb.rod([side * 0.147, 0.48, 0], [side * 0.173, 0.48, 0], 0.035, 0.032, 8, { col: C.ironDark });
				mb.tube([[side * 0.17, 0.48, 0], [side * 0.183, 0.566, 0.015], [side * 0.16, 0.638, 0.033], [side * 0.084, 0.692, 0.046]], 0.012, 5, { col: C.ironDark });
			}
			mb.rod([-0.091, 0.692, 0.046], [0.091, 0.692, 0.046], 0.022, 0.022, 8, { col: C.woodDark });
		});
		mb.with({ bone: BONE.lid }, () => {
			mb.lathe([[0.1, 0.553], [0.113, 0.558], [0.11, 0.569], [0.082, 0.576], [0.047, 0.587], [0.018, 0.589]], 12, { col: C.ironPale, thin: true });
			mb.lathe([[0.016, 0.585], [0.016, 0.602], [0.03, 0.607], [0.029, 0.625]], 8, { col: C.woodDark, caps: true });
		});
		});
	});
	// The thorn (behave.ts scene `thorn`), each on its own bone, placed by story.ts and shrunk to nothing when not there:
	// the sliver, pale and bigger than a true one so it is seen from the home view in the robot's dark fingers and in the
	// air (out along -y from its root), the off-white strip wound on the paw (a sleeve over the sock of the
	// fox's lower fore leg, just over the paw, in that bone's frame: actors.ts), and the strip loose (in the robot's
	// fingers, in the fox's teeth, on the ground: along x, a little crumpled).
	mb.with({ bone: BONE.thornSliver }, () => mb.rod([0, 0.015, 0], [0, -0.055, 0], 0.011, 0.003, 5, { col: C.beigePale }));
	// (The strip, as the sliver, bigger than a true one and pale, so it is seen at the home view's size: wound thick on
	// the paw, and loose a long broad rag.)
	mb.with({ bone: BONE.thornBand }, () => mb.lathe([[0.036, -0.15], [0.043, -0.142], [0.045, -0.11], [0.043, -0.075], [0.036, -0.068]], 10, { col: C.cream, caps: true }));
	mb.with({ bone: BONE.thornStrip }, () => mb.tube([[-0.1, 0, 0], [-0.05, 0.007, 0.011], [0, 0, -0.006], [0.05, 0.006, 0.009], [0.1, 0, 0]], 0.024, 6, { col: C.cream, flat: 0.22 }));
	worksMesh(mb);
	// A dead terminal, tipped over in the ferns on the quiet side, and a cabinet half sunk.
	mb.at(chain(translate(HUSKS.terminal[0], heightAt(HUSKS.terminal[0], HUSKS.terminal[1]) + 0.2, HUSKS.terminal[1]), rotY(0.5), rotZ(0.28)), () => {
		mb.at(translate(0, -0.204, 0.136), () => monitor(mb, true));
	});
	mb.at(chain(translate(HUSKS.cabinet[0], heightAt(HUSKS.cabinet[0], HUSKS.cabinet[1]) - 0.75, HUSKS.cabinet[1]), rotZ(-0.3), rotX(0.16)), () => {
		mb.box([0, 0.8, 0], [0.9, 1.6, 0.7], { col: hex('#7d6e58'), mat: MAT.iron, param: 40 });
		mb.box([0, 1.1, 0.36], [0.7, 0.5, 0.02], { col: C.glass, mat: MAT.glass, param: GLASS.husk, noline: true });
	});
	// Lengths of pipe in the grass, a tyre.
	for (const [x, z, yaw, len] of LOGS) {
		mb.at(chain(translate(x, heightAt(x, z) + 0.16, z), rotY(yaw), rotZ(-Math.PI / 2)), () => mb.lathe([[0.17, 0], [0.17, len], [0.13, len], [0.13, 0]], 10, { col: C.rust, mat: MAT.iron, param: 230 }));
	}
	// (The water lying on the slabs has no mesh: the shader draws it on the stone, from `POOLS`.)
	// The signboard that fell off its post: its face blank, rust running down it, propped on a stone.
	mb.at(chain(translate(SIGN.x, heightAt(SIGN.x, SIGN.z) + 0.1, SIGN.z), rotY(SIGN.yaw), rotX(-0.5)), () => {
		mb.box([0, 0.03, 0], [1.2, 0.06, 0.8], { col: C.rustDark, mat: MAT.iron, param: 210 });
		mb.box([0, 0.066, 0], [1.06, 0.014, 0.66], { col: C.beigePale, mat: MAT.iron, param: 70, thin: true });
		for (const sx of [-1, 1]) for (const sz of [-1, 1]) mb.box([sx * 0.47, 0.08, sz * 0.27], [0.05, 0.02, 0.05], { col: C.ironDark, noline: true });
		mb.rod([0.2, -0.02, 0.3], [0.5, -0.06, 1.5], 0.045, 0.045, 5, { col: C.ironDark, thin: true });
	});
	// Bolts and washers shaken loose over the years.
	for (let i = 0; i < 26; i++) {
		const x = r.in(-5.6, 2.8);
		const z = r.in(-1.2, 3.1);
		if (!slabAt(x, z, 0.1) || solidAt(x, z, 0.1) || inHollow(x, z)) continue;
		mb.at(chain(translate(x, FLOOR, z), rotY(r() * TAU)), () => mb.box([0, 0.02, 0], r() < 0.5 ? [0.07, 0.04, 0.07] : [0.12, 0.03, 0.045], { col: r() < 0.4 ? C.brass : C.ironDark, noline: true }));
	}
}

/**
 * The finds up the meadow (`FINDS`), each a few big soft shapes: the burrow's bank with its dark mouth and the fresh
 * earth thrown out before it; the log with a cap of moss and three mushrooms at its near end; the clover's round
 * clumps with a few white heads; the spanner, its ring end and its open jaw, rusted, half in the ground. (No
 * random draws: what follows in `buildWorld` keeps its own.)
 */
function finds(mb: Mesh) {
	const earth = hex('#5b4330');
	const b = FINDS.burrow;
	mb.at(chain(translate(b.x, heightAt(b.x, b.z) - 0.03, b.z), rotY(b.face)), () => {
		mb.blob([BURROW_R, 0.19, BURROW_R * 0.92], (d) => 1 - 0.1 * Math.max(0, d[0]) ** 2, { col: earth, mat: MAT.stone, param: 140, rings: 6, seg: 10, sit: true });
		// The mouth: dark, in the bank's face, a little under its brow.
		mb.at(translate(BURROW_R * 0.78, 0.08, 0), () => mb.blob([0.07, 0.085, 0.11], () => 1, { col: hex('#17120f'), rings: 4, seg: 8, noline: true }));
		// The earth it threw out: a low fan of paler soil before the mouth.
		mb.at(translate(BURROW_R + 0.12, 0.0, 0.02), () => mb.blob([0.17, 0.035, 0.15], () => 1, { col: hex('#7a5a3c'), mat: MAT.stone, param: 0, rings: 4, seg: 8, sit: true, thin: true }));
	});
	const l = FINDS.log;
	const lx = Math.cos(l.face);
	const lz = -Math.sin(l.face);
	const end: V3 = [l.x - (lx * l.len) / 2, heightAt(l.x, l.z) + LOG_R * 0.8, l.z - (lz * l.len) / 2];
	mb.at(chain(translate(end[0], end[1], end[2]), rotY(l.face)), () => {
		mb.at(rotZ(-Math.PI / 2), () => {
			mb.lathe([[0, -0.005], [LOG_R * 0.85, -0.005], [LOG_R, 0.04], [LOG_R * 1.03, l.len * 0.5], [LOG_R, l.len - 0.04], [LOG_R * 0.85, l.len + 0.005], [0, l.len + 0.005]], 10, { col: C.bark, mat: MAT.wood, param: 60 });
			// The cut ends, pale.
			for (const y of [-0.008, l.len + 0.008]) mb.lathe([[0, y], [LOG_R * 0.8, y]], 10, { col: hex('#a88a62'), noline: true, thin: true });
		});
		// Moss over its back, along most of it.
		mb.at(translate(l.len * 0.42, LOG_R * 0.72, 0.01), () => mb.blob([l.len * 0.34, 0.06, LOG_R * 0.9], () => 1, { col: C.moss, rings: 4, seg: 10, noline: true }));
		// Mushrooms at its near end: two on its back, one in the grass at its foot.
		for (const [ax, ay, az, cap, tall] of [[l.len * 0.86, LOG_R * 0.9, 0.05, 0.06, 0.06], [l.len * 0.95, LOG_R * 0.75, -0.05, 0.045, 0.05], [l.len * 0.8, -LOG_R * 0.75, LOG_R + 0.09, 0.055, 0.08]]) {
			mb.at(translate(ax, ay, az), () => {
				mb.rod([0, 0, 0], [0, tall, 0], cap * 0.32, cap * 0.28, 6, { col: C.cream, noline: true });
				mb.at(translate(0, tall, 0), () => mb.lathe([[cap, -0.008], [cap * 0.95, 0.012], [cap * 0.6, cap * 0.55], [0, cap * 0.62]], 8, { col: hex('#c75f35'), caps: true }));
			});
		}
	});
	const c = FINDS.clover;
	for (const [dx, dz, rr] of [[0, 0, 0.17], [0.2, 0.12, 0.13], [-0.15, 0.16, 0.12], [0.08, -0.2, 0.14], [-0.22, -0.08, 0.1]]) {
		const x = c.x + dx;
		const z = c.z + dz;
		mb.at(translate(x, heightAt(x, z) - 0.01, z), () => mb.blob([rr, 0.05, rr * 0.9], () => 1, { col: rr > 0.13 ? C.leaf : C.leafPale, rings: 4, seg: 9, sit: true, noline: true }));
	}
	for (const [dx, dz] of [[0.05, 0.03], [0.22, 0.1], [-0.12, 0.2], [0.1, -0.22]]) {
		const x = c.x + dx;
		const z = c.z + dz;
		mb.at(translate(x, heightAt(x, z) + 0.075, z), () => mb.blob([0.03, 0.03, 0.03], () => 1, { col: dx > 0.15 ? hex('#f0b7c8') : C.cream, rings: 3, seg: 6, noline: true }));
	}
	const s = FINDS.spanner;
	mb.at(chain(translate(s.x, heightAt(s.x, s.z) + 0.012, s.z), rotY(s.face), rotX(0.12)), () => {
		const iron = { col: C.rust, mat: MAT.iron, param: 230 };
		mb.box([0, 0, 0], [0.3, 0.022, 0.05], iron);
		// The ring end.
		mb.at(translate(-0.19, -0.011, 0), () => mb.lathe([[0.03, 0], [0.062, 0], [0.062, 0.024], [0.03, 0.024], [0.03, 0]], 10, iron));
		// The open jaw.
		for (const side of [-1, 1]) mb.box([0.2, 0, side * 0.045], [0.09, 0.022, 0.03], iron);
		mb.box([0.165, 0, 0], [0.03, 0.022, 0.07], iron);
	});
}

const COPPER = hex('#c8763a');
/** The cables from the terminal to the machine: three, lying in loops over the slabs. */
function cables(mb: Mesh) {
	const b: V3 = onDesk(0, FLOOR + 0.62, -0.4);
	const sock: V3 = [-2.7, 0.78, M.z1 + 0.22];
	mb.box([sock[0], sock[1], sock[2] - 0.1], [0.5, 0.36, 0.2], { col: C.ironDark, mat: MAT.iron, param: 100 });
	mb.box([sock[0] + 0.15, sock[1] + 0.08, sock[2] + 0.005], [0.06, 0.06, 0.02], { col: C.verm, mat: MAT.glow, param: 15, noline: true });
	const cols = [C.sumi, C.red, C.beigeDark];
	for (let c = 0; c < 3; c++) {
		const o = (c - 1) * 0.11;
		const pts: V3[] = [
			[b[0] + o, b[1], b[2]], [b[0] + o, b[1] - 0.1, b[2] - 0.2], [b[0] + o * 1.5 - 0.1, FLOOR + 0.05, b[2] - 0.45],
			// (Along the cabinets' foot and the machine's, not across the open stone: the hollow before the firebox
			// door is where its fire lies mirrored in rain, and nothing may lie over that.)
			[0.0 + o, FLOOR + 0.05, -0.5 - o * 0.5], [-1.0, FLOOR + 0.05, -0.84 + o * 0.6],
			[-2.0, FLOOR + 0.05, -0.86 + o * 0.6], [-2.5 + o, FLOOR + 0.05, -0.95], [sock[0] + o, 0.5, M.z1 + 0.32], [sock[0] + o, sock[1] - 0.05, sock[2] + 0.02],
		];
		const path = Array.from({ length: 121 }, (_, i) => spline(pts, i / 120));
		mb.tube(path, 0.045, 6, { col: cols[c], thin: true });
		if (c === 1) PLACES.cable = path.map((p) => add(p, [0, 0.05, 0]));
		if (c === 1) {
			// The splice (`PLACES.splice`): a lump of black tape round it, and two bare strands of copper out of its split end.
			const near = (q: V3) => Math.hypot(q[0] - PLACES.splice[0], q[2] - PLACES.splice[2]);
			const i = path.reduce((best, q, k) => (near(q) < near(path[best]) ? k : best), 0);
			mb.tube(path.slice(i - 3, i + 4), 0.064, 6, { col: C.sumi, thin: true });
			const end = path[i + 3];
			for (const [dx, dz] of [[0.05, 0.04], [0.02, 0.07]]) mb.tube([end, add(end, [dx * 0.5, 0.03, dz * 0.5]), add(end, [dx, 0.012, dz])], 0.01, 4, { col: COPPER, thin: true });
		}
	}
	// Old runs nobody pulled up: from the cabinets to the dead terminal, and off into the grass by the post.
	const lay = (pts: [number, number][], col: V3, rad = 0.03) => {
		const p3 = pts.map(([x, z]): V3 => [x, Math.max(FLOOR, heightAt(x, z)) + rad, z]);
		mb.tube(Array.from({ length: 61 }, (_, i) => spline(p3, i / 60)), rad, 5, { col, thin: true });
	};
	lay([[0.5, -0.95], [1.2, -0.5], [2.3, -0.1], [3.0, 0.4], [3.1, 1.25]], C.sumi);
	lay([[0.3, -0.95], [0.9, 0.0], [2.9, 0.15], [3.25, 1.9], [2.7, 3.0], [2.3, 3.8]], hex('#3f6f8f'), 0.026);
	lay([[-2.3, -1.0], [-3.2, -0.3], [-4.9, 0.2], [-5.4, 1.2], [-5.9, 1.5], [-6.6, 2.6]], C.beigeDark);
	lay([[0.1, 1.5], [-0.4, 2.3], [-0.9, 2.7], [-1.7, 3.2], [-2.5, 3.1]], C.red, 0.024);
	// And one fat one from the terminal to the cabinets.
	const pts: V3[] = [[b[0] + 0.2, b[1] - 0.15, b[2]], [0.0, FLOOR + 0.04, 0.3], [0.4, FLOOR + 0.04, -0.4], [-0.2, FLOOR + 0.04, -0.85], [-0.4, FLOOR + 0.3, -1.0]];
	mb.tube(Array.from({ length: 41 }, (_, i) => spline(pts, i / 40)), 0.035, 5, { col: C.beigeDark, thin: true });
}

/** A crown of leaves. `unseen`: one of the wood's crowns above the picture, there only for the shade it throws. */
export type Crown = { c: V3; r: V3; tone: number; unseen?: boolean };

function tree(mb: Mesh, r: Rng, at: V3, h: number, rad: number, spread: number, n: number, crowns: Crown[]) {
	const [x, , z] = at;
	const y0 = heightAt(x, z) - 0.1;
	const lean: V3 = [r.s() * 0.5, 0, r.s() * 0.5];
	const trunkTop: V3 = [x + lean[0], y0 + h * 0.7, z + lean[2]];
	const path = Array.from({ length: 9 }, (_, i): V3 => {
		const t = i / 8;
		return [x + lean[0] * t * t + Math.sin(t * 5 + x) * 0.06, y0 + h * 0.7 * t, z + lean[2] * t * t];
	});
	mb.tube(path, (t) => rad * (1 - 0.5 * t) + rad * 0.55 * Math.exp(-t * 7), 10, { col: C.bark, mat: MAT.wood });
	for (let k = 0; k < 6; k++) {
		const a = (k / 6) * TAU + r.s() * 0.4;
		const l = rad * r.in(1.8, 3.2);
		const pts: V3[] = [[x, y0 + rad * 0.9, z], [x + Math.cos(a) * l * 0.4, y0 + rad * 0.5, z + Math.sin(a) * l * 0.4], [x + Math.cos(a + 0.2) * l, heightAt(x + Math.cos(a) * l, z + Math.sin(a) * l) - 0.04, z + Math.sin(a + 0.2) * l]];
		mb.tube(Array.from({ length: 7 }, (_, i) => spline(pts, i / 6)), (t) => rad * 0.42 * (1 - 0.75 * t), 6, { col: C.barkDark, mat: MAT.wood, thin: true });
	}
	for (let k = 0; k < n; k++) {
		const a = (k / n) * TAU + r.s() * 0.5;
		const d = k === 0 ? 0 : spread * r.in(0.45, 1);
		const c: V3 = [trunkTop[0] + Math.cos(a) * d, y0 + h * r.in(0.82, 1.08) - d * 0.12, trunkTop[2] + Math.sin(a) * d];
		const cr = spread * r.in(0.5, 0.72) * (k === 0 ? 1.15 : 1);
		const from = lerp3(path[5], trunkTop, r());
		mb.tube([from, lerp3(from, c, 0.5), c].map((p, i): V3 => [p[0], p[1] - (i === 1 ? 0.3 : 0), p[2]]), (t) => rad * 0.3 * (1 - 0.6 * t), 5, { col: C.bark, mat: MAT.wood, thin: true });
		const rr: V3 = [cr, cr * 0.62, cr];
		const ph = r() * 10;
		mb.at(translate(c[0], c[1], c[2]), () => mb.blob(mulS(rr, 0.86), (dd) => 1 + 0.1 * Math.sin(dd[0] * 5 + ph) * Math.cos(dd[2] * 4 + ph) + 0.06 * Math.sin(dd[1] * 7 + ph), { col: C.leafDark, rings: 7, seg: 10, thin: true }));
		crowns.push({ c, r: rr, tone: r() });
	}
}

function wood(mb: Mesh, r: Rng, crowns: Crown[]) {
	// The great tree at the machine's flank: its roots run over the boiler's end and across the ground.
	tree(mb, r, TREE, 8.2, 0.95, 2.7, 8, crowns);
	const rootTo = (pts: V3[], r0: number) => mb.tube(Array.from({ length: 15 }, (_, i) => spline(pts, i / 14)), (t) => r0 * (1 - 0.7 * t), 7, { col: C.barkDark, mat: MAT.wood, thin: true });
	for (const k of ROOTS) rootTo(k.pts, k.r);
	// The wood around the clearing.
	for (const [x, z, h, sp] of WOOD) {
		const hh = h * r.in(0.94, 1.06);
		tree(mb, r, [x, 0, z], hh, trunkOf(h) * r.in(0.9, 1.05), sp, 6, crowns);
	}
	// The canopy over the viewer's side of the clearing: never in the picture, but its shade falls across the right
	// of it and dapples the slabs' near corner.
	for (const [x, z, rad] of [[5.2, 1.4, 2.4], [7.6, 3.4, 2.8], [9.4, 0.2, 2.6], [6.4, -2.2, 2.2], [10.6, 4.6, 2.8], [4.4, 4.6, 2.2], [8.2, 6.6, 2.8], [12.4, 2.0, 2.8], [3.0, 7.2, 2.4], [11.6, -2.6, 2.4], [14.5, 5.5, 3.0], [6.0, 8.6, 2.6]] as const) {
		const t = 7.5 / SUN[1];
		crowns.push({ c: [x + SUN[0] * t, 7.5, z + SUN[2] * t], r: [rad, 1.2, rad], tone: 0.5, unseen: true });
	}
}

/**
 * A stem of ivy creeping over a surface: its points (on the surface, a stem's thickness off it) and the surface's
 * outward way at each. It does not move; only its leaves do, each on its petiole at one of its points (plants.ts).
 */
export type Creeper = { pts: V3[]; n: V3[] };
/**
 * Where ivy grows on the machine: stems creeping over its skin, and strands hanging free from its edges (ivy.ts
 * moves them), with what a strand may not go into (`solids`, `Strand.hit` indexes it).
 */
export type IvyPlan = { creepers: Creeper[]; strands: Strand[]; solids: Collider[] };
/** A creeping stem's half-thickness, and a node's step along it. */
export const IVY_STEM = 0.012;
const IVY_STEP = 0.075;
/** The pipes low by the great drum and the boiler's end, which hanging strands may meet (`machine` draws them). */
const LOW_PIPES: { pts: V3[]; r: number; col: V3; n: number }[] = [
	{ pts: [[1.1, REAR.y + 1.2, REAR.z + 1.2], [1.25, REAR.y + 1.3, REAR.z + 1.75], [1.35, 2.4, -3.55], [1.35, 0.8, -3.5], [1.35, -0.1, -3.5]], r: 0.15, col: C.rustDark, n: 22 },
	{ pts: [[BOILER.x1 + 0.25, 2.6, -2.4], [BOILER.x1 + 0.45, 2.3, -2.3], [BOILER.x1 + 0.5, 1.2, -2.3], [BOILER.x1 + 0.5, 0.5, -2.3], [BOILER.x1 + 0.9, 0.2, -2.1], [BOILER.x1 + 1.5, -0.1, -1.9]], r: 0.13, col: C.rustDark, n: 24 },
	{ pts: [[BOILER.x1 + 0.3, 1.3, -4.2], [BOILER.x1 + 0.55, 1.2, -4.2], [BOILER.x1 + 0.6, 0.6, -4.1], [BOILER.x1 + 0.6, 0.0, -4.1]], r: 0.09, col: C.ironPale, n: 12 },
];

/** The machine's solid parts near the ivy, as distances (ivy.ts): what its strands hang over and may swing into. */
export function ivySolids(): Collider[] {
	const { x0, x1, z0: za, z1: zb, y } = CATWALK;
	const B = BOILER;
	const R = REAR;
	const out: Collider[] = [
		// The catwalk: its two beams, the slats between, the rail's posts and rails.
		{ k: 'box', c: [(x0 + x1) / 2, y, zb], h: [(x1 - x0) / 2, 0.05, 0.035] },
		{ k: 'box', c: [(x0 + x1) / 2, y, za], h: [(x1 - x0) / 2, 0.05, 0.035] },
		{ k: 'box', c: [(x0 + x1) / 2, y + 0.03, (za + zb) / 2], h: [(x1 - x0) / 2, 0.018, (zb - za) / 2] },
		...[0, 1, 2, 3, 4].map((k): Collider => ({ k: 'cylY', x: x0 + (k / 4) * (x1 - x0), z: zb, r: 0.03, y0: y, y1: y + 1 })),
		...[0.55, 1.0].map((h): Collider => ({ k: 'cylX', y: y + h, z: zb, r: 0.028, x0, x1 })),
		// The cabinets under it.
		...CABS.map((c): Collider => ({ k: 'box', c: [c.x0 + c.w / 2, FLOOR + c.h / 2, CAB_Z - 0.34], h: [c.w / 2, c.h / 2, 0.36] })),
		// The boiler (its dished end as far as the dish's middle stands out), the great drum, the plinth.
		{ k: 'cylX', y: B.y, z: B.z, r: B.r, x0: B.x0, x1: B.x1 + 0.2 },
		{ k: 'cylX', y: R.y, z: R.z, r: R.r, x0: R.x0, x1: R.x1 },
		{ k: 'box', c: [(M.x0 + M.x1) / 2, 0.2, (M.z0 + M.z1) / 2], h: [(M.x1 - M.x0) / 2 + 0.15, 0.25, (M.z1 - M.z0) / 2 + 0.15] },
		{ k: 'box', c: [(FIREBOX.x0 + FIREBOX.x1) / 2, (FIREBOX.y0 + FIREBOX.y1) / 2, (FIREBOX.z0 + FIREBOX.z1) / 2], h: [(FIREBOX.x1 - FIREBOX.x0) / 2, (FIREBOX.y1 - FIREBOX.y0) / 2, (FIREBOX.z1 - FIREBOX.z0) / 2] },
	];
	// Pipes and roots, as runs of capsules along the curves they are drawn on.
	const run = (pts: V3[], r: (t: number) => number, n: number) => {
		for (let i = 0; i < n; i++) out.push({ k: 'capsule', a: spline(pts, i / n), b: spline(pts, (i + 1) / n), r: r((i + 0.5) / n) });
	};
	for (const p of LOW_PIPES) run(p.pts, () => p.r + 0.01, 16);
	for (const k of ROOTS) run(k.pts, (t) => k.r * (1 - 0.7 * t), 14);
	return out;
}

/**
 * Where ivy grows on the machine, and how. Every leaf is on a stem: stems creep over the machine's skin (`creep`, a
 * walk over a surface from a seed, turning a little at each step, stopping where it may not go), wind up the
 * catwalk's posts and along its rails, run along its front beam; and from that beam, the drum's belly and the arch of
 * the root, strands hang free (ivy.ts swings them).
 *
 * Two rules keep it from reading as an error. A leaf sits on the outer skin of something, or on a strand that hangs
 * free from an edge it is tied to; it is never laid on a wall behind a fitting, where the fitting would slice it. And
 * a trail that comes down a wall stops above the first fitting in its way (`reach`); it does not start again below.
 * Nothing grows over the firebox door: the fire has to read cleanly there.
 */
function ivy(r: Rng): IvyPlan {
	const B = BOILER;
	const R = REAR;
	const creepers: Creeper[] = [];
	const far = (p: V3, q: V3, d: number) => Math.hypot(p[0] - q[0], p[1] - q[1], p[2] - q[2]) > d;
	type At = { p: V3; n: V3 };
	/** v along the surface (the part of it across n), unit; any such way if v is along n. */
	const along = (v: V3, n: V3): V3 => {
		const t = sub(v, mulS(n, dot(v, n)));
		const l = Math.hypot(t[0], t[1], t[2]);
		return l > 1e-6 ? mulS(t, 1 / l) : norm(cross(n, Math.abs(n[1]) < 0.9 ? [0, 1, 0] : [1, 0, 0]));
	};
	/**
	 * A stem creeping over `skin` (the nearest point of the surface and its outward way) from `at`, setting off along
	 * `head`, for up to `nodes` points while `ok` holds; drawn toward `pull` (down a wall) as it goes.
	 */
	const creep = (skin: (p: V3) => At, at: V3, head: V3, nodes: number, ok: (p: V3, n: V3) => boolean, pull: V3 | null = null, wander = 0.45) => {
		let { p, n } = skin(at);
		if (!ok(p, n)) return;
		let t = along(head, n);
		const pts: V3[] = [];
		const ns: V3[] = [];
		for (let i = 0; i < nodes; i++) {
			pts.push(add(p, mulS(n, IVY_STEM)));
			ns.push(n);
			const a = r.s() * wander;
			t = add(mulS(t, Math.cos(a)), mulS(cross(n, t), Math.sin(a)));
			if (pull) t = along(add(t, mulS(pull, 0.45)), n);
			const q = skin(add(p, mulS(t, IVY_STEP)));
			if (!ok(q.p, q.n)) break;
			t = along(sub(q.p, p), q.n);
			p = q.p;
			n = q.n;
		}
		if (pts.length >= 2) creepers.push({ pts, n: ns });
	};
	const cylX = (y0: number, z0: number, rad: number) => (p: V3): At => {
		const dy = p[1] - y0, dz = p[2] - z0;
		const l = Math.hypot(dy, dz) || 1;
		return { p: [p[0], y0 + (dy / l) * rad, z0 + (dz / l) * rad], n: [0, dy / l, dz / l] };
	};
	/** The surface of a box (centre, half sizes): over an edge it rounds the corner. */
	const box = (c: V3, h: V3) => (p: V3): At => {
		const q: V3 = [Math.max(-h[0], Math.min(h[0], p[0] - c[0])), Math.max(-h[1], Math.min(h[1], p[1] - c[1])), Math.max(-h[2], Math.min(h[2], p[2] - c[2]))];
		const d = sub(sub(p, c), q);
		if (Math.hypot(d[0], d[1], d[2]) > 1e-4) return { p: add(c, q), n: norm(d) };
		// Inside: out through the nearest face.
		const g = [h[0] - Math.abs(q[0]), h[1] - Math.abs(q[1]), h[2] - Math.abs(q[2])];
		const ax = g[0] <= g[1] && g[0] <= g[2] ? 0 : g[1] <= g[2] ? 1 : 2;
		const s = Math.sign(q[ax]) || 1;
		const pp: V3 = [q[0], q[1], q[2]];
		pp[ax] = s * h[ax];
		const n: V3 = [0, 0, 0];
		n[ax] = s;
		return { p: add(c, pp), n };
	};
	const seed = (n: number) => Math.round(n / 4);

	// Over the boiler's back and crown, thinning toward the lit front; thick at the end the tree holds. Not where
	// the steam dome stands on it, nor round the foot of the pipes that enter its crown.
	const boiler = cylX(B.y, B.z, B.r);
	const onBoiler = (p: V3, n: V3) => p[0] > B.x0 + 0.03 && p[0] < B.x1 + 0.12 && n[1] > -0.37 && far(p, [-1.0, B.y + B.r, B.z], 0.7) && far(p, [-1.9, B.y + B.r, B.z - 0.15], 0.35);
	for (let i = 0; i < seed(2600); i++) {
		const x = lerp(B.x0, B.x1 + 0.2, Math.sqrt(r()));
		const a = Math.PI * (0.5 + r.s() * 0.62);
		const front = Math.cos(a) < 0 ? 1 : 0;
		const keep = front ? 0.35 + 0.65 * smooth(-1.6, 0.2, x) - 0.5 * (1 - Math.sin(a)) : 1;
		if (r() > keep) continue;
		creep(boiler, [x, B.y + Math.sin(a), B.z - Math.cos(a)], [r.s(), r.s(), r.s()], 6 + Math.floor(r() * 7), onBoiler);
	}
	// Its end, in the tree's hold: on the dished plate itself, round the manhole.
	const dish = (p: V3): At => {
		const dy = p[1] - B.y, dz = p[2] - B.z;
		const rho = Math.min(B.r, Math.hypot(dy, dz));
		const u = rho / B.r;
		return { p: [B.x1 + 0.33 * Math.pow(1 - u * u, 0.6), p[1], p[2]], n: norm([1, dy / B.r, dz / B.r]) };
	};
	for (let i = 0; i < seed(700); i++) {
		const a = r() * TAU;
		const rho = B.r * Math.sqrt(r());
		if (rho < 0.62) continue;
		creep(dish, [0, B.y + Math.sin(a) * rho, B.z + Math.cos(a) * rho], [0, r.s(), r.s()], 6 + Math.floor(r() * 6), (p) => {
			const rr = Math.hypot(p[1] - B.y, p[2] - B.z);
			return rr > 0.62 && rr < B.r - 0.03;
		});
	}
	// What stands on the firebox's front wall, as discs in its plane: a trail stops above them.
	const fittings: [number, number, number][] = [[DOOR[0], DOOR[1], 0.98], ...PLACES.needles.map((g): [number, number, number] => [g[0], g[1], 0.3]), [PLACES.lamps[1][0], PLACES.lamps[1][1], 0.22]];
	const roofY = FIREBOX.y1;
	/** How far down the front wall a trail at `x` may come from the roof's edge. */
	const reach = (x: number) => {
		let d = 1.6;
		for (const [cx, cy, cr] of fittings) if (Math.abs(x - cx) < cr) d = Math.min(d, roofY - (cy + Math.sqrt(cr * cr - (x - cx) ** 2)) - 0.04);
		return Math.max(0, d);
	};
	// The firebox's roof (not under the steam chest or the stack's foot), and trails over its front edge and down the
	// top of its front.
	const fb = box([(FIREBOX.x0 + FIREBOX.x1) / 2, (FIREBOX.y0 + FIREBOX.y1) / 2, (FIREBOX.z0 + FIREBOX.z1) / 2], [(FIREBOX.x1 - FIREBOX.x0) / 2, (FIREBOX.y1 - FIREBOX.y0) / 2, (FIREBOX.z1 - FIREBOX.z0) / 2]);
	const onRoof = (p: V3) => p[0] > -4.85 && p[0] < -2.32 && p[2] > -4.8 && !(p[0] > -4.9 && p[0] < -2.9 && p[2] > -4.85 && p[2] < -3.35) && Math.hypot(p[0] - STACK[0], p[2] - STACK[2]) >= 0.86;
	for (let i = 0; i < seed(1500 * 0.45); i++) creep(fb, [r.in(-4.85, -2.3), roofY, r.in(-4.8, -1.75)], [r.s(), 0, r.s()], 6 + Math.floor(r() * 7), (p, n) => n[1] > 0.5 && onRoof(p));
	for (let i = 0; i < 150; i++) {
		const x = r.in(-4.8, -2.35);
		const tongue = 0.25 + 0.9 * Math.pow(noise2(x * 1.7, 4.2), 1.5);
		const deep = Math.min(tongue * 1.3, reach(x)) * (0.35 + 0.65 * r());
		// (From a little back on the roof, over the edge, down the wall as far as it may.)
		creep(fb, [x, roofY, FIREBOX.z1 - 0.12], [0, 0, 1], 3 + Math.ceil(deep / IVY_STEP), (p) => onRoof(p) && p[1] > roofY - deep && p[0] < -2.32, [0, -1, 0], 0.25);
	}
	// The steam chest's lid.
	const lidY = 3.7;
	for (let i = 0; i < seed(420); i++) creep((p) => ({ p: [p[0], lidY, p[2]], n: [0, 1, 0] }), [r.in(-4.75, -3.0), lidY, r.in(-4.75, -3.45)], [r.s(), 0, r.s()], 5 + Math.floor(r() * 6), (p) => p[0] > -4.75 && p[0] < -3.0 && p[2] > -4.75 && p[2] < -3.45 && far(p, [-4.38, lidY, -4.3], 0.3));

	// The catwalk. Over its deck; up its posts, wound round each, and on along its rails; along the top of its front
	// beam, which the curtains hang from.
	const cw = CATWALK;
	const deckY = cw.y + 0.048;
	for (let i = 0; i < 26; i++) {
		const x = r.in(cw.x0, cw.x1);
		if (r() > 0.3 + 0.7 * noise2(x * 1.9, 7.7)) continue;
		creep((p) => ({ p: [p[0], deckY, p[2]], n: [0, 1, 0] }), [x, deckY, r.in(cw.z0, cw.z1)], [r.s(), 0, r.s()], 5 + Math.floor(r() * 6), (p) => p[0] > cw.x0 + 0.03 && p[0] < cw.x1 - 0.03 && p[2] > cw.z0 + 0.04 && p[2] < cw.z1 - 0.04);
	}
	const postX = (k: number) => cw.x0 + (k / 4) * (cw.x1 - cw.x0);
	const coil = (pts: V3[], ns: V3[], c: V3, axis: 0 | 1, rad: number, a0: number, from: number, to: number) => {
		// A helix round a rod along `axis` (0: x, a rail; 1: y, a post), from `from` to `to` along it, a turn every 0.45 m.
		const n = Math.max(2, Math.round(Math.abs(to - from) / 0.06));
		for (let i = 0; i <= n; i++) {
			const s = from + ((to - from) * i) / n;
			const a = a0 + (Math.abs(s - from) / 0.45) * TAU;
			const o: V3 = axis === 1 ? [Math.cos(a), 0, Math.sin(a)] : [0, Math.cos(a), Math.sin(a)];
			const p: V3 = axis === 1 ? [c[0] + o[0] * rad, s, c[2] + o[2] * rad] : [s, c[1] + o[1] * rad, c[2] + o[2] * rad];
			pts.push(p);
			ns.push(o);
		}
		return a0 + (Math.abs(to - from) / 0.45) * TAU;
	};
	for (let k = 0; k <= 4; k++) {
		const climbers = 1 + (noise2(k * 3.1, 2.2) > 0.45 ? 1 : 0);
		for (let c = 0; c < climbers; c++) {
			const pts: V3[] = [];
			const ns: V3[] = [];
			const up = r() < 0.6 ? 1.0 : 0.55;
			let a = coil(pts, ns, [postX(k), 0, cw.z1], 1, 0.03 + IVY_STEM, r() * TAU, cw.y + 0.05, cw.y + up - 0.03);
			// On along the rail it reached, one way or the other, for a stretch.
			const way = k === 0 ? 1 : k === 4 ? -1 : r() < 0.5 ? -1 : 1;
			const go = r.in(0.25, 0.8);
			const x0 = postX(k) + way * 0.04;
			a = coil(pts, ns, [0, cw.y + up, cw.z1], 0, 0.028 + IVY_STEM, a, x0, Math.max(cw.x0 + 0.02, Math.min(cw.x1 - 0.02, x0 + way * go)));
			creepers.push({ pts, n: ns });
		}
	}
	// Along the front beam's top, in runs; a strand hangs over its front edge from every so often.
	const beamTop = cw.y + 0.05 + IVY_STEM;
	const runs: [number, number][] = [];
	for (let x = cw.x0 + 0.02; x < cw.x1 - 0.1; ) {
		const l = r.in(0.35, 0.9);
		const e = Math.min(cw.x1 - 0.02, x + l);
		if (noise2(x * 2.1, 9) > 0.25) {
			const pts: V3[] = [];
			const ns: V3[] = [];
			for (let s = x; s <= e; s += IVY_STEP) {
				pts.push([s, beamTop, cw.z1 + 0.012 + 0.012 * Math.sin(s * 23)]);
				ns.push([0, 1, 0]);
			}
			if (pts.length >= 2) {
				creepers.push({ pts, n: ns });
				runs.push([x, e]);
			}
		}
		x = e + r.in(0.05, 0.3);
	}
	// The stack: round its foot and climbing it, on its own skin.
	const stackR = (h: number) => lerp(0.56, 0.5, clamp((h - 0.26) / 0.94));
	const stack = (p: V3): At => {
		const dx = p[0] - STACK[0], dz = p[2] - STACK[2];
		const l = Math.hypot(dx, dz) || 1;
		const rad = stackR(p[1] - STACK[1]);
		return { p: [STACK[0] + (dx / l) * rad, p[1], STACK[2] + (dz / l) * rad], n: [dx / l, 0, dz / l] };
	};
	for (let i = 0; i < seed(420); i++) {
		const a = r() * TAU;
		creep(stack, [STACK[0] + Math.cos(a), STACK[1] + 0.3 + r() * 0.3, STACK[2] + Math.sin(a)], [r.s() * 0.5, 1, 0], 4 + Math.floor(r() * 10), (p) => p[1] > STACK[1] + 0.28 && p[1] < STACK[1] + 1.6, [0, 1, 0], 0.5);
	}
	// The great drum behind: its crown and front thick with it, thicker toward the bank. Not where its vents and
	// its gauge board stand.
	const vents: V3[] = [-3.4, -1.3, 0.7].map((x): V3 => [x, R.y + R.r, R.z - 0.1]);
	const drum = cylX(R.y, R.z, R.r);
	const onDrum = (p: V3, n: V3) => p[0] > R.x0 + 0.03 && p[0] < R.x1 + 0.25 && n[1] > -0.33 && !vents.some((v) => !far(p, v, 0.5)) && far(p, [0.05, R.y + R.r - 0.2, R.z + 1.15], 0.75) && far(p, [-2.3, R.y + R.r, R.z + 0.4], 0.4);
	for (let i = 0; i < seed(5200); i++) {
		const x = lerp(R.x0, R.x1 + 0.3, Math.pow(r(), 0.6));
		const a = Math.PI * (0.5 + r.s() * 0.6);
		const keep = 0.04 + 0.9 * smooth(-2.6, 1.6, x) + 0.5 * smooth(0.45, 0.8, noise2(x * 0.9, a * 2.2));
		if (r() > keep) continue;
		creep(drum, [x, R.y + Math.sin(a), R.z - Math.cos(a)], [r.s(), r.s(), r.s()], 6 + Math.floor(r() * 7), onDrum);
	}
	// The bank its end is buried in.
	const bank = (p: V3): At => {
		const q: V3 = [(p[0] - BANK.at[0]) / BANK.r[0], (p[1] - BANK.at[1]) / BANK.r[1], (p[2] - BANK.at[2]) / BANK.r[2]];
		const u = norm(q);
		return { p: [BANK.at[0] + u[0] * BANK.r[0], BANK.at[1] + u[1] * BANK.r[1], BANK.at[2] + u[2] * BANK.r[2]], n: norm([u[0] / BANK.r[0], u[1] / BANK.r[1], u[2] / BANK.r[2]]) };
	};
	for (let i = 0; i < seed(2600); i++) {
		const a = r() * TAU;
		const e = Math.pow(r.in(0.15, 1.0), 0.7);
		const d: V3 = [Math.cos(a) * Math.cos(e), Math.sin(e), Math.sin(a) * Math.cos(e)];
		creep(bank, add(BANK.at, [d[0] * BANK.r[0], d[1] * BANK.r[1], d[2] * BANK.r[2]]), [r.s(), r.s(), r.s()], 6 + Math.floor(r() * 7), (p, n) => n[1] > Math.sin(Math.pow(0.15, 0.7)) * 0.8 && n[0] + n[2] >= -0.9);
	}
	// The plinth's front edge, either side of the cables' socket.
	const plinth = box([(M.x0 + M.x1) / 2, 0.2, (M.z0 + M.z1) / 2], [(M.x1 - M.x0) / 2 + 0.15, 0.25, (M.z1 - M.z0) / 2 + 0.15]);
	for (let i = 0; i < 40; i++) {
		const x = r.in(M.x0, M.x1);
		if (Math.abs(x + 2.7) < 0.45) continue;
		creep(plinth, [x, 0.45, M.z1 + 0.15], [r() < 0.5 ? -1 : 1, 0, 0], 5 + Math.floor(r() * 6), (p) => p[1] > 0.32 && p[0] > M.x0 && p[0] < M.x1 && Math.abs(p[0] + 2.7) > 0.4, null, 0.35);
	}

	// Strands that hang free from an edge they are tied to, leaf under leaf from the very top: the catwalk's front
	// beam (short, so the cabinets' faces show), the drum's belly, the arch of the root. Each with what it can reach.
	const solids = ivySolids();
	const strands: Strand[] = [];
	const hang = (top: V3, len: number, out: V3) => {
		const segs = Math.max(3, Math.min(16, Math.round(len / 0.07)));
		const ground = slabAt(top[0], top[2]) ? FLOOR : heightAt(top[0], top[2]);
		const all = [...solids, { k: 'floor', y: ground } as Collider];
		const hit: number[] = [];
		const rest = (i: number): V3 => [top[0] + out[0] * ROPE.room, top[1] - (len * i) / segs, top[2] + out[2] * ROPE.room];
		// (What it can reach: all within its length of its top. Swinging, it stays inside that ball.)
		for (let c = 0; c < all.length; c++) if (colliderDist(all[c], ...top) < len + ROPE.room + 0.02) hit.push(c);
		// Not one whose stem would hang through something as it rests.
		for (let i = 1; i <= segs; i++) if (nearest(all, hit, ...rest(i)) < ROPE.room * 0.6) return;
		// (Its ground joins the list where it can reach it: at the index it was given.)
		if (hit.includes(solids.length)) solids.push(all[solids.length]);
		strands.push({ top, len, segs, out, hit });
	};
	for (const [a, b] of runs) {
		for (let x = a + 0.04; x < b - 0.02; x += r.in(0.07, 0.16)) {
			const len = Math.min(0.6, 0.12 + 0.75 * noise2(x * 2.1, 9) ** 2 * r.in(0.5, 1));
			hang([x, cw.y + 0.05 + IVY_STEM, cw.z1 + 0.035], len, [0, 0, 1]);
		}
	}
	// (The drum's belly shows only past the boiler's end: further left the boiler and the firebox stand before it.)
	for (let i = 0; i < 40; i++) {
		const x = r.in(BOILER.x1 + 0.25, R.x1);
		hang([x, R.y + 0.15, R.z + Math.sqrt(R.r * R.r - 0.15 * 0.15) + IVY_STEM], 0.35 + 1.4 * Math.pow(noise2(x * 1.4, 2), 1.5), [0, 0, 1]);
	}
	for (let i = 0; i < 26; i++) {
		const u = r.in(0.3, 0.95);
		const p = spline(ROOTS[0].pts, u);
		hang([p[0], p[1] - ROOTS[0].r * (1 - 0.7 * u) - IVY_STEM, p[2]], r.in(0.3, 1.1), norm([0.3, 0, 0.9]));
	}
	return { creepers, strands, solids };
}

/** Circles nothing grows in: under the things that stand on the ground off the slabs. */
export const KEEP: [number, number, number][] = SOLIDS.filter((k) => k.r !== undefined && k.name !== 'rock' && k.name !== 'lump' && k.name !== 'root' && k.name !== 'tree').map((k): [number, number, number] => [k.x, k.z, k.r as number]).concat([[SIGN.x, SIGN.z, 0.75]]);
export const grows = (x: number, z: number): boolean => {
	if (slabAt(x, z, -0.02) || inMachine(x, z, 0.2) || inMud(x, z, 1.1)) return false;
	for (const [kx, kz, kr] of KEEP) if ((x - kx) ** 2 + (z - kz) ** 2 < kr * kr) return false;
	return true;
};
/** How many footprints the ground keeps at once (behave.ts `Sim.print`, the shader's `printsAt`): the oldest goes. */
export const PRINTS = 64;
/** The robot's boot print (shaders.wgsl.ts `printsAt`): set `out` m outward of the foot, so the two lines stand clearly apart. */
export const ROBOT_PRINT = { out: 0.05 };
/**
 * The fox's paw print: `scale` times life size, so its single-file line reads at the home view, and at least `gap` m
 * from the one before, so the line is a neat row of separate prints, not a smear.
 */
export const FOX_PRINT = { scale: 2, gap: 0.26 };
/**
 * How well the ground at (x, z) takes a footprint, 0..1: the mud and the bare earth round it best, the trodden way as
 * far as it is bare, bare ground where nothing grows, the slabs a little (the dust on them); not the grass. Wet or
 * dry is the shader's to say, at the moment it is seen.
 */
export function printTake(x: number, z: number): number {
	if (inMachine(x, z, 0.05)) return 0;
	if (slabAt(x, z, 0.02)) return 0.75;
	if (inMud(x, z, 1.3)) return 1;
	if (!grows(x, z)) return 0.8;
	const p = pathAt(x, z);
	return p > 0.35 ? p : 0;
}

/** The ivy's own seed: what else is laid does not move a stem of it. */
export const IVY_SEED = 120577;
export function buildWorld(mb: Mesh, r: Rng): { crowns: Crown[]; ivy: IvyPlan } {
	const crowns: Crown[] = [];
	land(mb);
	slabs(mb, r);
	machine(mb, r);
	cabinets(mb, r);
	terminal(mb, r);
	props(mb, r);
	cables(mb);
	finds(mb);
	wood(mb, r, crowns);
	// The ivy's creeping stems are part of the machine (they never move); its leaves and hanging strands are plants.ts's.
	const plan = ivy(rng(IVY_SEED));
	for (const c of plan.creepers) mb.tube(c.pts, IVY_STEM, 3, { col: C.bark, mat: MAT.wood, thin: true, noline: true });
	return { crowns, ivy: plan };
}

/**
 * The robot's works as drawn (`WORKS`): the scrap heap where it stands, and each part of what it builds on its own
 * bone, in the part's own frame (projects.ts places the bone; a part not there yet is shrunk to nothing). Few big soft
 * shapes, each detail once: the post a rusted pipe on a foot plate with a flange on top; the tray a plank with one
 * rail along its back; the tin a can with a red band; the seeds a low mound; the spinner's mast a rusted rod, its
 * vane three round pale cups on arms about a rust hub, one of them cream, to see it turn.
 */
function worksMesh(mb: Mesh) {
	const f = WORKS.feeder;
	mb.with({ bone: BONE.feederPost }, () => {
		mb.lathe([[f.foot, 0], [f.foot, 0.012], [f.r + 0.006, 0.02], [f.r, 0.03], [f.r, f.len - 0.012], [f.r + 0.014, f.len - 0.01], [f.r + 0.014, f.len], [0, f.len]], 10, { col: C.rust, mat: MAT.iron, param: 180 });
	});
	mb.with({ bone: BONE.feederTray }, () => {
		const t = f.tray;
		mb.box([0, t.t / 2, 0], [2 * t.hx, t.t, 2 * t.hz], { col: C.wood, mat: MAT.wood });
		mb.box([0, t.t + 0.012, -t.hz + 0.01], [2 * t.hx, 0.024, 0.02], { col: C.woodDark, mat: MAT.wood });
	});
	mb.with({ bone: BONE.feederTin }, () => {
		const n = f.tin;
		mb.lathe([[0, 0], [n.r, 0], [n.r, n.h], [n.r - 0.005, n.h], [n.r - 0.005, 0.01], [0, 0.01]], 12, { col: C.ironPale, mat: MAT.iron, param: 60 });
		mb.lathe([[n.r + 0.002, 0.025], [n.r + 0.002, 0.06]], 12, { col: C.verm, noline: true });
	});
	mb.with({ bone: BONE.feederSeeds }, () => {
		mb.blob([0.07, 0.016, 0.045], (d) => 1 + 0.15 * noise2(d[0] * 9, d[2] * 9), { col: C.beigeDark, sit: true, rings: 4, seg: 10 });
	});
	// The spinner: the mast up its own y from its foot; the vane about its hub, which turns about its y, the cups
	// out along the arms, each open to the side it turns from.
	const sp = WORKS.spinner;
	mb.with({ bone: BONE.spinMast }, () => {
		mb.lathe([[sp.r + 0.004, 0], [sp.r, 0.02], [sp.r, sp.len], [0, sp.len]], 8, { col: C.rust, mat: MAT.iron, param: 150 });
	});
	mb.with({ bone: BONE.spinVane }, () => {
		const v = sp.vane;
		mb.blob([0.035, 0.03, 0.035], () => 1, { col: C.rust, mat: MAT.iron });
		for (let i = 0; i < 3; i++)
			mb.at(rotY((i * 2 * Math.PI) / 3), () => {
				mb.box([v.r / 2, 0, 0], [v.r, 0.012, 0.012], { col: C.rustDark, mat: MAT.iron });
				mb.at(translate(v.r, 0, 0), () => mb.blob([v.cup * 0.8, v.cup * 0.8, v.cup], () => 1, { col: i === 0 ? C.cream : C.ironPale, mat: MAT.iron }));
			});
	});
	// The squirrel baffle: an old inverted metal pan (`y = 0` at its rolled rim, rising to its crown at `b.h`) with a
	// weathered rust rim band, a sawn-off iron handle stub on one side, and a split clamp collar with bolt lug around
	// the feeder post's bore (`+x` toward the robot at `STANDS.build`).
	const b = WORKS.baffle;
	mb.with({ bone: BONE.bafflePan }, () => {
		const bore = f.r + 0.004;
		const r = b.r;
		const h = b.h;
		mb.lathe(
			[
				[r + 0.008, 0.003],
				[r + 0.008, 0.01],
				[r, 0.014],
				[r * 0.93, h * 0.36],
				[r * 0.77, h * 0.68],
				[r * 0.5, h * 0.92],
				[bore + 0.012, h],
				[bore, h],
				[bore, 0.016],
				[r * 0.88, 0.012],
				[r, 0.002],
			],
			16,
			{ col: C.ironPale, mat: MAT.iron, param: 70 },
		);
		mb.lathe([[r + 0.009, 0.004], [r + 0.009, 0.012]], 16, { col: C.rust, mat: MAT.iron, noline: true });
		// Split clamp collar hugging the post under the crown, and its bolted ear toward +x.
		mb.lathe([[bore + 0.012, 0.012], [bore + 0.012, 0.012 + b.collar], [bore, 0.012 + b.collar], [bore, 0.012]], 10, { col: C.rustDark, mat: MAT.iron, param: 170 });
		mb.box([bore + 0.022, 0.028, 0], [0.028, 0.022, 0.016], { col: C.rustDark, mat: MAT.iron });
		mb.box([bore + 0.028, 0.028, 0.013], [0.012, 0.012, 0.012], { col: C.ironDark, mat: MAT.iron, noline: true });
		// Short broken pan-handle stub riveted to the side rim.
		mb.at(chain(translate(0, 0.014, r - 0.004), rotX(-0.18)), () => {
			mb.box([0, 0, 0.022], [0.022, 0.008, 0.044], { col: C.rustDark, mat: MAT.iron });
		});
	});
	// The nest roof: a flanged iron post, a forged cantilever bracket bolted to its top, and a pitched corrugated-tin
	// and timber-batten roof awning reaching out over the fox's nest.
	const rf = WORKS.roof;
	mb.with({ bone: BONE.roofPost }, () => {
		mb.lathe([[rf.foot, 0], [rf.foot, 0.014], [rf.r + 0.008, 0.024], [rf.r, 0.036], [rf.r, rf.len - 0.014], [rf.r + 0.015, rf.len - 0.012], [rf.r + 0.015, rf.len], [0, rf.len]], 10, { col: C.rust, mat: MAT.iron, param: 170 });
	});
	mb.with({ bone: BONE.roofBrace }, () => {
		const b = rf.brace;
		const tipY = b.len * Math.tan(rf.pitch) - 0.014;
		mb.lathe([[rf.r + 0.016, -0.025], [rf.r + 0.016, 0.01], [0, 0.01], [0, -0.025]], 10, { col: C.ironDark, mat: MAT.iron, param: 140 });
		mb.tube([[0, -0.012, 0], [b.len, tipY, 0]], 0.015, 6, { col: C.rustDark, mat: MAT.iron });
		mb.tube([[0, -b.drop, 0], [b.len * 0.84, tipY * 0.84 - 0.004, 0]], 0.013, 6, { col: C.rust, mat: MAT.iron });
		mb.box([b.len * 0.45, tipY * 0.45 - 0.006, 0], [0.024, 0.018, 0.24], { col: C.woodDark, mat: MAT.wood });
	});
	mb.with({ bone: BONE.roofSheet }, () => {
		const s = rf.sheet;
		const len = s.x1 - s.x0;
		const wid = s.z1 - s.z0;
		const cx = (s.x0 + s.x1) / 2;
		const cz = (s.z0 + s.z1) / 2;
		// Two timber battens underneath, a salvaged corrugated iron sheet across them, and rusted trim along the eaves.
		for (const bx of [s.x0 + 0.12, s.x1 - 0.14]) mb.box([bx, 0.008, cz], [0.036, 0.016, wid - 0.04], { col: C.wood, mat: MAT.wood });
		mb.box([cx, 0.018, cz], [len, 0.012, wid], { col: C.ironPale, mat: MAT.iron, param: 90 });
		for (let i = 0; i < 6; i++) {
			const rz = s.z0 + 0.05 + (i / 5) * (wid - 0.1);
			mb.box([cx, 0.025, rz], [len - 0.01, 0.007, 0.022], { col: i % 2 === 0 ? C.rust : C.iron, mat: MAT.iron, param: 140 });
		}
		mb.box([s.x0 + 0.01, 0.019, cz], [0.022, 0.018, wid + 0.01], { col: C.rustDark, mat: MAT.iron });
		mb.box([s.x1 - 0.01, 0.019, cz], [0.022, 0.018, wid + 0.01], { col: C.rustDark, mat: MAT.iron });
	});
	// The heap: a low mound of earth and moss with a pipe end, a wheel stood on edge, a plank and an old tin in it.
	const h = WORKS.heap;
	mb.at(translate(h.x, heightAt(h.x, h.z), h.z), () => {
		mb.blob(HEAP.mound.r, HEAP.mound.bump, { col: C.bark, mat: MAT.ground, sit: true });
		const { pipe, wheel, plank, tin } = HEAP;
		mb.at(pipe.at, () => mb.lathe([[pipe.r, 0], [pipe.r, pipe.len], [pipe.r - 0.015, pipe.len], [pipe.r - 0.015, 0]], 10, { col: C.rustDark, mat: MAT.iron, param: 220 }));
		mb.at(wheel.at, () => mb.lathe([[wheel.r - 0.02, -wheel.t], [wheel.r, 0], [wheel.r - 0.02, wheel.t], [wheel.hub, wheel.t], [wheel.hub, -wheel.t]], 14, { col: C.ironDark, mat: MAT.iron, param: 120 }));
		mb.at(plank.at, () => mb.box([0, 0, 0], plank.size, { col: C.woodDark, mat: MAT.wood }));
		mb.at(tin.at, () => mb.lathe([[0, 0], [tin.r, 0], [tin.r, tin.h], [tin.r - 0.005, tin.h], [tin.r - 0.005, 0.01], [0, 0.01]], 10, { col: C.rust, mat: MAT.iron, param: 200 }));
	});
}

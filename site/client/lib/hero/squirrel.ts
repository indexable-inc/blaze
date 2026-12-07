/**
 * The red squirrel of "First fire": a rust-orange body, a cream belly, a big plume of a tail held in an S over its
 * back, tufted ears. It comes in from the wood off the picture's left by day (never at night, never in the rain),
 * runs in quick stop-start dashes, sits up on its haunches to look round, flicks its tail; it buries a nut (a dig, the
 * nut put in, a pat) and on a later visit digs one up; it goes up the catwalk's ladder and along the rail, or up the
 * crate stack, and eats there sat up, the crumbs falling. It is wary of the robot (less so the more often it has met
 * it) and never perches on it; from the fox it bolts up out of reach and scolds.
 *
 * Self-contained, as birds.ts is: its look (`squirrelMesh`, actors.ts builds it), its life (`Squirrel`, plain data
 * in the Sim: goals, and the legs they were planned into), and its pose (`squirrelPose`, `squirrelBones`), a closed
 * form of the legs and the second, so story.ts and sky.ts `ambient` pose it on either clock (the Frame carries the
 * legs, `Frame.squirrel`).
 *
 * Its own frame, as the fox's: forward +x, up +y, right +z; the origin on what it stands on, between its hind feet.
 */
import { Math } from './dmath';
import { BONE, C, CATWALK, CRATES, FLOOR, PLACES, SOLIDS, WALK, drawnGroundAt, slabAt } from './world';
import { type M4, type Rng, type V3, TAU, about, fbm2, add, chain, clamp, cross, dot, hex, len, lerp, mul, mulS, norm, rng, rotAxis, rotY, rotZ, scale, smooth, sub, translate, xform } from './math';
import type { Mesh } from './mesh';
import { Grid, type P2, clear } from './nav';
import { FEEDER, type Works, baffleStands, feederStands } from './projects';

// ---------------------------------------------------------------- the body's parts (its own frame, as built)

/** The hips: the hind legs swing and the body rears up about them. */
export const HIP: V3 = [0, 0.07, 0];
/** The fore legs' top. */
const SHOULDER: V3 = [0.15, 0.085, 0];
/** The head turns and nods about the neck. */
const NECK: V3 = [0.19, 0.13, 0];
/** The mouth: where a nut is held (in the head's frame as built). */
const MOUTH: V3 = [0.262, 0.128, 0];
/** Where the fore paws hold a nut (the fore legs' frame as built). */
const PAWS: V3 = [0.2, 0.035, 0];
/** The tail's root and its two bends, and its tip: an S up over the back. */
const TAIL: readonly V3[] = [[-0.07, 0.1, 0], [-0.165, 0.2, 0], [-0.12, 0.32, 0], [-0.2, 0.4, 0]];
/** Where its cheeks are (as built): the head fills out about here as it stuffs them. */
const CHEEK: V3 = [0.235, 0.14, 0];
/** The eye, for a look at it. */
export const SQ_EYE: V3 = [0.235, 0.16, 0];

const FUR = hex('#c2632d');
const FUR_DARK = hex('#9a4724');
const TAIL_FUR = hex('#b8592a');
const BELLY = hex('#efe2c4');
const NUT = hex('#7c5030');
const NUT_CAP = hex('#a07a4c');

/** An egg (radii `r`) painted in bands of colour from the bottom up (`heights` in -1..1), as actors.ts paints a bird. */
function egg(mb: Mesh, r: V3, heights: number[], colours: V3[], sides = 12) {
	for (let band = 0; band < colours.length; band++) {
		const ps: V3[] = [];
		const ns: V3[] = [];
		const tris: number[] = [];
		const rings = 3;
		for (let k = 0; k <= rings; k++) {
			const h = lerp(heights[band], heights[band + 1], k / rings);
			const rad = Math.sqrt(Math.max(0, 1 - h * h));
			for (let i = 0; i < sides; i++) {
				const a = (i * TAU) / sides;
				const x = rad * Math.cos(a);
				const z = rad * Math.sin(a);
				ps.push([r[0] * x, r[1] * h, r[2] * z]);
				ns.push(norm([x / r[0], h / r[1], z / r[2]]));
			}
		}
		for (let k = 0; k < rings; k++)
			for (let i = 0; i < sides; i++) {
				const a = k * sides + i;
				const b = k * sides + ((i + 1) % sides);
				tris.push(a, a + sides, b + sides, a, b + sides, b);
			}
		mb.with({ col: colours[band] }, () => mb.smooth(ps, ns, tris));
	}
}
/** An ellipsoid from `a` to `b` (its long axis), `r` across. */
/** Points over `plume`'s skin (the same egg): its ends and rings along it. */
function plumeSkin(a: V3, b: V3, r: number, over: number): V3[] {
	const d = sub(b, a);
	const y = norm(d);
	const ref: V3 = Math.abs(y[2]) > 0.9 ? [1, 0, 0] : [0, 0, 1];
	const x = norm(cross(y, ref));
	const z = cross(x, y);
	const c = mulS(add(a, b), 0.5);
	const h = len(d) / 2 + over;
	const out: V3[] = [add(c, mulS(y, h)), add(c, mulS(y, -h))];
	for (const u of [-0.9, -0.6, 0, 0.6, 0.9])
		for (let i = 0; i < 8; i++) {
			const fi = (i / 8) * 2 * Math.PI;
			const sq = Math.sqrt(1 - u * u);
			out.push(add(add(c, mulS(y, h * u)), add(mulS(x, r * sq * Math.cos(fi)), mulS(z, 0.82 * r * sq * Math.sin(fi)))));
		}
	return out;
}

function plume(mb: Mesh, a: V3, b: V3, r: number, over: number) {
	const d = sub(b, a);
	const l = len(d);
	const y = norm(d);
	const ref: V3 = Math.abs(y[2]) > 0.9 ? [1, 0, 0] : [0, 0, 1];
	const x = norm(cross(y, ref));
	const z = cross(x, y);
	const m = new Float32Array(16);
	const c = mulS(add(a, b), 0.5);
	m.set([x[0], x[1], x[2], 0, y[0], y[1], y[2], 0, z[0], z[1], z[2], 0, c[0], c[1], c[2], 1]);
	mb.at(m, () => mb.blob([r, l / 2 + over, r * 0.82], () => 1, { rings: 7, seg: 10 }));
}

/**
 * The squirrel as built (actors.ts `buildActors`), at the origin in its own frame, each part on its bone: the
 * haunches and hind feet, the body (an egg, cream below), the fore legs, the head (cream cheeks, dark eyes, ear tufts),
 * three plumes of tail, the nut, and three crumbs falling.
 */
export function squirrelMesh(mb: Mesh) {
	mb.group(() => {
		mb.with({ bone: BONE.sqBody }, () => mb.at(chain(translate(0.075, 0.098, 0), rotZ(-0.1)), () => egg(mb, [0.12, 0.068, 0.062], [-1, -0.42, 1], [BELLY, FUR])));
		mb.with({ bone: BONE.sqHind, col: FUR }, () => {
			for (const s of [-1, 1]) {
				mb.at(translate(0.005, 0.068, s * 0.034), () => mb.blob([0.058, 0.052, 0.03], () => 1, { rings: 6, seg: 9 }));
				mb.at(translate(0.035, 0.012, s * 0.04), () => mb.blob([0.05, 0.012, 0.016], () => 1, { col: FUR_DARK, rings: 4, seg: 7 }));
			}
		});
		mb.with({ bone: BONE.sqFore, col: FUR }, () => {
			for (const s of [-1, 1]) {
				mb.rod([SHOULDER[0], SHOULDER[1], s * 0.026], [0.185, 0.02, s * 0.026], 0.013, 0.009, 6);
				mb.at(translate(0.195, 0.012, s * 0.026), () => mb.blob([0.016, 0.01, 0.012], () => 1, { col: FUR_DARK, rings: 4, seg: 6 }));
			}
		});
	});
	mb.with({ bone: BONE.sqHead }, () =>
		mb.group(() => {
			mb.at(chain(translate(0.218, 0.148, 0), rotZ(-0.25)), () => egg(mb, [0.05, 0.04, 0.038], [-1, -0.2, 1], [BELLY, FUR]));
			mb.at(translate(0.262, 0.136, 0), () => mb.blob([0.018, 0.015, 0.016], () => 1, { col: FUR, rings: 4, seg: 7 }));
			mb.at(translate(0.279, 0.139, 0), () => mb.blob([0.006, 0.006, 0.007], () => 1, { col: C.sumi, rings: 3, seg: 5, noline: true }));
			for (const s of [-1, 1]) {
				mb.at(translate(0.238, 0.162, s * 0.031), () => mb.blob([0.009, 0.01, 0.007], () => 1, { col: C.sumi, rings: 3, seg: 6, noline: true }));
				// An ear, and the tuft on its tip.
				mb.at(chain(translate(0.205, 0.178, s * 0.02), rotY(0), about([0, 0, 0], chain(rotZ(-0.2), rotAxis([1, 0, 0], -s * 0.28)))), () => {
					mb.lathe([[0.014, 0], [0.011, 0.025], [0.004, 0.045], [0, 0.05]], 7, { col: FUR, squash: 0.6 });
					mb.at(translate(0, 0.036, 0), () => mb.lathe([[0.006, 0], [0.003, 0.02], [0, 0.03]], 5, { col: FUR_DARK, squash: 0.7, noline: true }));
				});
			}
		}),
	);
	mb.group(() => {
		const bones = [BONE.sqTailA, BONE.sqTailB, BONE.sqTailC];
		const r = [0.042, 0.058, 0.054];
		for (let i = 0; i < 3; i++) mb.with({ bone: bones[i], col: TAIL_FUR }, () => plume(mb, TAIL[i], TAIL[i + 1], r[i], i === 0 ? 0.02 : 0.03));
	});
	mb.with({ bone: BONE.sqNut }, () => {
		mb.blob([0.017, 0.02, 0.017], () => 1, { col: NUT, rings: 5, seg: 8 });
		mb.at(translate(0, 0.012, 0), () => mb.blob([0.014, 0.008, 0.014], () => 1, { col: NUT_CAP, rings: 3, seg: 7, noline: true }));
	});
	mb.with({ bone: BONE.sqCrumbs, col: lerp3c(NUT_CAP, BELLY, 0.3), noline: true }, () => {
		for (let k = 0; k < 3; k++) mb.at(translate(0.004 * (k - 1), -k / 3, 0.003 * k), () => mb.blob([0.007, 0.007, 0.006], () => 1, { rings: 3, seg: 5 }));
	});
}
const lerp3c = (a: V3, b: V3, t: number): V3 => [lerp(a[0], b[0], t), lerp(a[1], b[1], t), lerp(a[2], b[2], t)];

// ---------------------------------------------------------------- where it goes

/** Off the picture's left, in the wood: where it comes in from and goes back to. */
const ENTRIES: readonly P2[] = [
	[-9.7, 0.6],
	[-9.9, -0.5],
	[-9.4, 2.4],
];
/** The catwalk's ladder (world.ts `cabinets`): the front upright, its outer face, and the rail's top over its end. */
/**
 * The ladder's front upright (world.ts, the catwalk), stood a hair in front of the cabinet's face: it goes up and down
 * its front, its back to the eye (`back`), from and to the ground at `foot`, before it.
 */
const LADDER = { x: CATWALK.x1 + 0.14, z: CATWALK.z1 - 0.1 + 0.055, top: CATWALK.y + 0.9, foot: [CATWALK.x1 + 0.1, CATWALK.z1 + 0.24] as P2, back: [0, 0, 1] as V3 };
/** The machine's two lamps that stand on the catwalk's rail (world.ts `PLACES.lamps`): it keeps off them, between. */
const RAIL_LAMPS = PLACES.lamps.filter((l) => l[1] > CATWALK.y + 1 && Math.abs(l[2] - CATWALK.z1) < 0.1).map((l) => l[0]);
/** How far its hind feet keep from a rail lamp's middle: the lamp's half width and its head's reach ahead of them. */
const LAMP_KEEP = 0.09 + 0.27;
const RAIL = { y: CATWALK.y + 1.0 + 0.028, z: CATWALK.z1, x0: Math.max(CATWALK.x0 + 0.14, ...RAIL_LAMPS.filter((x) => x < -1).map((x) => x + LAMP_KEEP)), x1: Math.min(CATWALK.x1 - 0.15, ...RAIL_LAMPS.filter((x) => x > -1).map((x) => x - LAMP_KEEP)) };
const RAIL_POSTS = [0, 1, 2, 3, 4].map((k) => CATWALK.x0 + (k * (CATWALK.x1 - CATWALK.x0)) / 4);
/** The deck under the rail: where crumbs land. */
const DECK = CATWALK.y + 0.05;
/** A point of a crate in the world, from its own (x along its width, z along its depth). */
const onCrate = (c: (typeof CRATES)[number], u: number, v: number): P2 => [c.x + u * Math.cos(c.yaw) + v * Math.sin(c.yaw), c.z - u * Math.sin(c.yaw) + v * Math.cos(c.yaw)];
const inCrate = (c: (typeof CRATES)[number], x: number, z: number, m = 0) => {
	const dx = x - c.x;
	const dz = z - c.z;
	return Math.abs(dx * Math.cos(c.yaw) - dz * Math.sin(c.yaw)) < c.w / 2 - m && Math.abs(dx * Math.sin(c.yaw) + dz * Math.cos(c.yaw)) < c.d / 2 - m;
};
/** The crate stack: the lower crate's top where the upper leaves it bare (its corner toward the eye), the upper's top. */
const LOW = CRATES[0];
const HIGH = CRATES[1];
const LOW_TOP = FLOOR + LOW.up + LOW.h + 0.005;
const HIGH_TOP = FLOOR + HIGH.up + HIGH.h + 0.005;
const STACK = {
	step: onCrate(LOW, 0.33, 0.31),
	top: onCrate(HIGH, 0.12, 0.13),
	ground: onCrate(LOW, 0.78, 0.66),
};
/**
 * The bird feeder (projects.ts `FEEDER`): where it springs onto the post from (`foot`, before it on the eye's side) and
 * drops back to (`off`); on the post (`on`), facing up it with its back to the eye, its head under the tray; hung by
 * its fore paws from the tray's front lip (`lip`), its body down the front; and sat up on the tray (`sit`), on the eye's
 * side of the seed, side on to the eye and facing into the seed, its tail up behind it over the tray's right end.
 */
const POST = {
	foot: [FEEDER.x, FEEDER.z + 0.38] as P2,
	off: [FEEDER.x + 0.24, FEEDER.z + 0.34] as P2,
	on: [FEEDER.x, FEEDER.top - 0.34, FEEDER.z + 0.045] as V3,
	/** Under the baffle dome's overhanging rim: angled up toward the slick metal underside so paws/head stop short of it and the tail stays high off the stone. */
	underBaffle: [FEEDER.x, 0.22, FEEDER.z + 0.19] as V3,
	slipF: norm([0, 0.78, -0.62]),
	slipU: norm([0, 0.62, 0.78]),
	back: [0, 0, 1] as V3,
	lip: [FEEDER.x + 0.04, FEEDER.platform.y - 0.17, FEEDER.z + FEEDER.platform.hz + 0.045] as V3,
	sit: [FEEDER.x + 0.075, FEEDER.platform.y, FEEDER.z + 0.03] as V3,
	sitF: norm([-1, 0, 0.3]),
};
/** How likely a visit (after the first two) is the feeder's raid, when it stands with seed on it. */
const FEEDER_ODDS = 0.4;
/** Whether the feeder stands with seed on it (projects.ts). */
const feederOpen = (w: SqWorld) => feederStands(w) && w.works.fill >= 1;
/** The height of what is under (x, z): the ground, a crate's top, the deck. */
function floorUnder(x: number, z: number): number {
	let y = drawnGroundAt(x, z);
	if (inCrate(LOW, x, z)) y = Math.max(y, LOW_TOP);
	if (inCrate(HIGH, x, z)) y = Math.max(y, HIGH_TOP);
	if (x > CATWALK.x0 && x < CATWALK.x1 && z > CATWALK.z0 && z < CATWALK.z1) y = Math.max(y, DECK);
	return y;
}
const g3 = (x: number, z: number): V3 => [x, drawnGroundAt(x, z), z];

/** The squirrel's ground: as the walkers', and the wood off the left edge it comes through; never behind the machine. */
const BOUNDS = { x0: -10.6, x1: WALK.x1, z0: WALK.z0, z1: WALK.z1, out: WALK.out.filter((o) => o.x0 > -10) };
let grid: Grid | null = null;
const theGrid = () => (grid ??= new Grid(0.09, 0.03, SOLIDS, BOUNDS));
/** Whether a straight dash from p to q keeps clear of every solid. */
function straight(p: P2, q: P2): boolean {
	const n = Math.max(1, Math.ceil(Math.hypot(q[0] - p[0], q[1] - p[1]) / 0.08));
	for (let i = 0; i <= n; i++) if (!clear(lerp(p[0], q[0], i / n), lerp(p[1], q[1], i / n), 0.1, SOLIDS, BOUNDS)) return false;
	return true;
}
function wayTo(p: P2, q: P2): P2[] {
	if (straight(p, q)) return [p, q];
	const w = theGrid().path(p, q);
	return w && w.length >= 2 ? [p, ...w.slice(1, -1), q] : [p, q];
}

/** The part of the clearing it keeps to on a visit, where the picture shows it (the pad's left and middle, the dark side's edge). */
const SEEN = { x0: -6.2, x1: 0.2, z0: -0.6, z1: 3.6 };
/**
 * Where it digs: stood on a slab's edge (where the grass does not hide it), facing the earth beside (`h`, a heading),
 * the hole a hand ahead of it in the soil; the edges toward the eye first. A grid of them, fixed.
 */
export const DIGS: readonly { at: P2; h: number }[] = (() => {
	const out: { at: P2; h: number }[] = [];
	for (let x = SEEN.x0; x <= SEEN.x1; x += 0.1)
		for (let z = SEEN.z0; z <= SEEN.z1; z += 0.1) {
			// (One a third of a metre at most.)
			if (out.some((o) => Math.hypot(o.at[0] - x, o.at[1] - z) < 0.33)) continue;
			// (Slab between it and the eye, which looks from +x, +z: no grass stands in front of it.)
			if (!slabAt(x, z, 0.1) || !slabAt(x + 0.22, z + 0.22, 0.02) || !clear(x, z, 0.3, SOLIDS, BOUNDS)) continue;
			let best = -Infinity;
			let h = 0;
			for (let k = 0; k < 8; k++) {
				const a = (k * TAU) / 8;
				const [dx, dz] = [Math.cos(a), -Math.sin(a)];
				const [hx, hz] = [x + 0.27 * dx, z + 0.27 * dz];
				if (slabAt(hx, hz, -0.05) || !clear(hx, hz, 0.12, SOLIDS, BOUNDS)) continue;
				// Side on to the eye, its digging seen in profile; where the grass is short (plants.ts: a tuft's height
				// and how many grow go with this `lush`).
				const lush = fbm2(hx * 0.7 + 5, hz * 0.7 + 40);
				const score = -Math.abs(dx + dz) - 3 * lush;
				if (score > best) [best, h] = [score, a];
			}
			if (best > -2.2) out.push({ at: [x, z], h });
		}
	return out;
})();
/** Where it forages: on the slabs where the picture shows it, clear of things (a seed in the cracks). */
export const FORAGE: readonly P2[] = (() => {
	const out: P2[] = [];
	for (let x = SEEN.x0; x <= SEEN.x1; x += 0.35)
		for (let z = SEEN.z0; z <= SEEN.z1; z += 0.35) if (slabAt(x, z, 0.08) && clear(x, z, 0.35, SOLIDS, BOUNDS)) out.push([x, z]);
	return out;
})();

// ---------------------------------------------------------------- its legs: what it does, planned ahead

/** What it does on a leg that stays put. */
export type SqAct = 'pause' | 'sit' | 'forage' | 'dig' | 'bury' | 'unearth' | 'eat' | 'scold' | 'freeze' | 'watch' | 'stuff' | 'slip';
/** Where it is: on the ground, on the catwalk's rail, on the crate stack's top, on the bird feeder, or gone (off the picture). */
export type SqWhere = 'ground' | 'rail' | 'crate' | 'feeder' | 'gone';
/**
 * One stretch of what it does, from second `t0` to `t1` (or `stop`, where it was cut short: it holds there):
 *   run    along `pts` on a surface whose up is `u` (on the ground, `ground`: its heights are the ground's then), the
 *          way it runs its facing; quick to start and to stop
 *   leap   from `pts[0]` to `pts[1]`, `h` over the straight line, turning from the frame it had to `f`, `u`; `roll`: a
 *          scramble round, not a spring: it turns to its new frame first, across as it turns, then goes up to it
 *   still  at `pts[0]`, facing `f`, doing `act`
 *   gone   off the picture
 * `pf`, `pu`: the frame it had coming in (a run or a still turns to its own in its first `TURN` seconds). `nut`: carried
 * (0 none, 1 in its mouth). `full`: its cheeks stuffed (at the feeder), set only once they are. `hole`: the place a dig, a
 * burying or an unearthing is at. `seed`: its own small variety.
 */
export type SqLeg = {
	kind: 'run' | 'leap' | 'still' | 'gone';
	t0: number;
	t1: number;
	stop?: number;
	pts: V3[];
	f: V3;
	u: V3;
	pf: V3;
	pu: V3;
	ground?: boolean;
	rail?: boolean;
	act?: SqAct;
	nut: 0 | 1;
	full?: 1;
	hole?: V3;
	h?: number;
	roll?: 1;
	seed: number;
	where: SqWhere;
};
const UP: V3 = [0, 1, 0];
const TURN = 0.12;
const fwd = (h: number): V3 => [Math.cos(h), 0, -Math.sin(h)];
const endOf = (l: SqLeg) => Math.min(l.t1, l.stop ?? Infinity);
/** What it carries after a leg: a nut buried or eaten is gone, one dug up is in its mouth (a leg cut short keeps what it had). */
const nutAfter = (l: SqLeg): 0 | 1 => (l.stop !== undefined ? l.nut : l.act === 'bury' || l.act === 'eat' ? 0 : l.act === 'unearth' ? 1 : l.nut);

/** A goal: what a visit is made of; each is planned into legs when the one before it is done. */
export type SqGoal =
	| { g: 'to'; x: number; z: number; h?: number; bolt?: boolean }
	| { g: 'up'; to: 'rail' | 'crate' | 'feeder'; x?: number; bolt?: boolean }
	| { g: 'do'; act: SqAct; dur: number }
	| { g: 'nut'; take: 0 | 1 }
	| { g: 'exit'; e?: P2; bolt?: boolean };

/**
 * The kinds of visit: bury a nut, the high road (up the ladder and along the rail, eating there), dig one up and eat it
 * on the crates, and the raid on the bird feeder once it stands with seed on it (up its post, over the tray's lip and sat up on
 * the tray's edge, its cheeks stuffed; the birds put off it, `Squirrel.atFeeder`).
 */
export type SqVisit = 'bury' | 'rail' | 'dig' | 'raid';

/**
 * What `--scene` may ask of it (behave.ts `askedScenes`; `Sim.stepSquirrel` takes them the step they are due): a visit
 * now, the next in turn or one of a kind (`squirrelRaid` waits for the feeder to stand with seed on it); `chase`, a visit to bury a nut and the fox after it at its first chance
 * (behave.ts `Fox.chaseWanted`).
 */
export const SQ_ASKS = { squirrel: null, squirrelBury: 'bury', squirrelRail: 'rail', squirrelDig: 'dig', squirrelRaid: 'raid', chase: 'bury' } as const satisfies Record<string, SqVisit | null>;
export type SqAsk = keyof typeof SQ_ASKS;
export const isSqAsk = (name: string): name is SqAsk => Object.hasOwn(SQ_ASKS, name);

/** What the Sim gives it to see by (behave.ts `Sim`, structurally). */
export type SqWorld = {
	time: number;
	d: number;
	isNight: boolean;
	raining: boolean;
	storm: boolean;
	/** The fox; `chaseOn`, after it (behave.ts `Fox.chasePart`). */
	fox: { awake: boolean; chaseOn: boolean; mover: { x: number; z: number; v: number; h: number } };
	robot: { mover: { x: number; z: number; v: number; h: number } };
	/** What the robot has built (projects.ts): the bird feeder, whether it stands with seed on it. */
	works: Works;
	/** Where what it makes heard goes (behave.ts `Sim.emit`: the events ear.ts plays). */
	emit(e: SqHeard): void;
};

/**
 * What of it is heard (sound.ts plays each from its recordings, static/sound/squirrel.wav, or noise for the metal pan), each from where it is:
 *   chatter  a few soft chucks: as it freezes at the robot coming, and now and then as it sits up to look round
 *   scold    a burst of its rattle with each flick of its tail, as it scolds from out of reach (`SCOLD_BEAT`)
 *   crack    the nut's shell cracked between its teeth as it starts to eat, the bits of it crunched after
 *   baffle   a dull hollow iron knock and claw scrapes as it hits the underside of the baffle pan and slips off
 */
export type SqSound = 'chatter' | 'scold' | 'crack' | 'baffle';
export type SqHeard = { kind: 'squirrel'; what: SqSound; x: number; y: number; z: number; time: number; strength: number; dur: number };
/** The scold's beat: a burst of chatter and a flick of the tail every `every` seconds, each `on` long. */
const SCOLD_BEAT = { every: 0.55, on: 0.33 } as const;
/** How often a sit is chattered through (by the leg's seed): now and then. */
const SIT_CHATTER = 0.12;

/** The instants a leg makes heard, in its own order: what, when, how long. */
function heardOf(l: SqLeg): { what: SqSound; at: number; dur: number }[] {
	if (l.kind !== 'still') return [];
	const end = endOf(l);
	const out: { what: SqSound; at: number; dur: number }[] = [];
	if (l.act === 'scold') for (let at = l.t0; at < end - 0.1; at += SCOLD_BEAT.every) out.push({ what: 'scold', at, dur: SCOLD_BEAT.on });
	// (The shell cracks as the crumbs begin to fall: `squirrelPose`'s eat.)
	if (l.act === 'eat') out.push({ what: 'crack', at: l.t0 + 0.08 * (l.t1 - l.t0), dur: 0 });
	if (l.act === 'slip') out.push({ what: 'baffle', at: l.t0 + 0.04, dur: end - l.t0 });
	if (l.act === 'freeze' || (l.act === 'sit' && l.seed < SIT_CHATTER)) out.push({ what: 'chatter', at: l.t0 + 0.3, dur: 0 });
	return out.filter((h) => h.at < end);
}

/** The day it comes by: from a second after dawn (behave.ts `DAWN`, 58.5) till the evening (the dark from 27). */
const DAY_FROM = 59.5;
const DAY_TO = 25;
const DAY_LEN = 72;
/** Seconds of daylight left at second-of-day `d` (0 at night). */
const lightLeft = (d: number) => (d >= DAY_FROM ? DAY_LEN - d + DAY_TO : d < DAY_TO ? DAY_TO - d : 0);
/** Seconds from second-of-day `d` to the next morning it may come. */
const toMorning = (d: number) => (d < DAY_FROM ? DAY_FROM - d : DAY_LEN - d + DAY_FROM);

/** Its speeds (m/s): a dash, a bolt, a climb, along the rail. */
const SPEED = { dash: 2.1, bolt: 3.4, climb: 1.5, rail: 1.7 };
/** How near the fox may come (m) before it bolts; the robot (scaled by how wary it still is), before it freezes. */
export const SQ_FLEE = 2.2;
/** It bolts up out of reach where it gets to its foot this many seconds before a threat coming at `UP_FIRST_V` (m/s, the fox's chase: foxacts.ts `CHASE.speed`) could. */
const UP_FIRST = 0.3;
const UP_FIRST_V = 2;
/** The fox after it (`SqWorld.fox.chaseOn`) and on the move: it is off the moment it sees it, as far off as this. */
const SQ_CHASED = 6;
/** A bolt's way keeps this far (m) from the threat, or four fifths of how far it is now if that is less. */
const SQ_PASS = 1.2;
/** Up out of reach after a bolt, it does not come down while the fox (awake) is nearer than this. */
const SQ_SAFE = 3.5;
/** Nearer than this the fox is too near, coming or not. */
const SQ_NEAR = 1.3;
const ROBOT_WARY = 2.6;

/**
 * The squirrel's life, plain data in the Sim (state.ts records it): the visit's goals still to do, the legs planned
 * (from a little before now on), the nuts it has buried, how wary of the robot it still is.
 */
export class Squirrel {
	r: Rng;
	legs: SqLeg[] = [];
	goals: SqGoal[] = [];
	/** The goal being done now (put back in front if it is cut short and must be done again). */
	doing: SqGoal | null = null;
	/** When it next comes (seconds), and how many times it has. */
	next: number;
	visits = 0;
	/** A visit asked for (`squirrel@second`). */
	asked = Infinity;
	/** The nuts it has buried: where it stood and which way it faced (the hole a hand ahead). */
	caches: { at: P2; h: number }[] = [];
	/** How wary of the robot it is: 1 at first, less each visit it sees it and comes to no harm. */
	wary = 1;
	/** The second it last startled at the robot; that it bolted (from what, to where it waits). */
	startled = -Infinity;
	fled = false;
	/** This visit was asked for (a scene, a rehearsal): the dusk does not send it home. */
	bidden = false;
	/** The second up to which what it makes heard has been told (`tell`). */
	told = -Infinity;
	/** A planned leg's frame and place at its end, for the next to start from. */
	constructor(seed: number) {
		this.r = rng(seed * 86028121 + 71);
		// The first morning, a little after the light.
		this.next = DAY_FROM + 4 + this.r() * 26;
	}
	/** Whether its last leg is gone (it has left, or never came). */
	get gone(): boolean {
		return !this.legs.length || this.legs[this.legs.length - 1].kind === 'gone';
	}
	get last(): SqLeg | null {
		return this.legs.length ? this.legs[this.legs.length - 1] : null;
	}
	/** Whether it is in the picture at `t`. */
	here(t: number): boolean {
		const l = legAt(this.legs, t);
		return !!l && l.kind !== 'gone';
	}
	/** Where it is at `t`, and on what. */
	at(t: number): { p: V3; where: SqWhere } {
		const l = legAt(this.legs, t);
		if (!l) return { p: [ENTRIES[0][0], 0, ENTRIES[0][1]], where: 'gone' };
		return { p: rootAt(l, t).p, where: l.kind === 'still' || l.kind === 'gone' ? l.where : l.kind === 'run' && l.ground ? 'ground' : l.where };
	}
	get onGround() {
		return this.legs.length > 0 && this.at(this.legs[this.legs.length - 1].t0).where === 'ground';
	}
	/** Whether it is on the bird feeder at `t` (up its post or hung under its tray): projects.ts `worksStep` puts the birds off it then. */
	atFeeder(t: number): boolean {
		return this.at(t).where === 'feeder';
	}
	/** Asks for a visit now (scripts' `--scene squirrel@second`, the check's rehearsal), of a kind or the next in turn. */
	ask(at: number, kind?: SqVisit) {
		this.asked = at;
		this.askedKind = kind ?? null;
	}
	askedKind: SqVisit | null = null;

	/** One step of the Sim (after the birds). */
	step(w: SqWorld) {
		const t = w.time;
		this.tell(w);
		// (What is past and done is let go, but for the leg it is on.)
		while (this.legs.length > 1 && endOf(this.legs[0]) < t - 2 && endOf(this.legs[1]) < t) this.legs.shift();
		const gone = !this.legs.length || this.legs[this.legs.length - 1].kind === 'gone';
		if (gone && (this.last?.t0 ?? -Infinity) <= t) {
			if (this.goals.length || this.doing) {
				this.goals = [];
				this.doing = null;
			}
			const asked = t >= this.asked;
			if (!asked && (t < this.next || w.isNight || w.raining || w.storm)) return;
			// (The feeder raided only once it stands with seed on it: one asked for before then waits for it.)
			const feeder = feederOpen(w);
			if (asked && this.askedKind === 'raid' && !feeder) return;
			const kind: SqVisit = this.askedKind ?? (this.visits === 0 ? 'bury' : this.visits === 1 ? 'rail' : feeder && this.r() < FEEDER_ODDS ? 'raid' : this.caches.length && this.r() < 0.45 ? 'dig' : this.r() < 0.5 ? 'rail' : 'bury');
			// It looks out from the wood's edge first, at each place it might come in by: a way in clear of the fox
			// awake, or it waits a little.
			const fox: P2 = [w.fox.mover.x, w.fox.mover.z];
			const k0 = Math.floor(this.r() * ENTRIES.length);
			let e = ENTRIES[k0];
			let plan = this.visitOf(kind, w, e);
			for (let k = 0; k < ENTRIES.length; k++) {
				e = ENTRIES[(k0 + k) % ENTRIES.length];
				plan = this.visitOf(kind, w, e);
				const first = plan.find((g) => g.g === 'to');
				if (asked || !w.fox.awake || first?.g !== 'to' || wayDist(e, [first.x, first.z], fox) >= SQ_FLEE) break;
				if (k === ENTRIES.length - 1) {
					this.next = t + 3 + this.r() * 5;
					return;
				}
			}
			// (In the morning it always may; later in the day only with about the light for it: the dusk sends it home.)
			if (!asked && w.d < DAY_FROM && lightLeft(w.d) < 0.6 * this.plannedSecs(plan)) {
				this.next = t + toMorning(w.d) + this.r() * 8;
				return;
			}
			this.asked = Infinity;
			this.askedKind = null;
			this.visits++;
			this.fled = false;
			this.bidden = asked;
			const p = g3(e[0], e[1]);
			const h = Math.atan2(-(0.8 - e[1]), 3);
			// (The last visit's legs go: none is posed again.)
			this.legs = [{ kind: 'still', t0: t, t1: t + 0.01, pts: [p], f: fwd(h), u: UP, pf: fwd(h), pu: UP, act: 'pause', nut: kind === 'bury' || (kind === 'rail' && this.r() < 0.7) ? 1 : 0, seed: this.r(), where: 'ground' }];
			this.goals = plan;
		}
		// (On its way out too it minds the fox: the legs to the wood's edge are planned, but it is not gone yet.)
		if (!this.legs.length || this.at(t).where === 'gone') return;
		this.threats(w);
		// The next goal, when the legs planned run out.
		let guard = 0;
		while (endOf(this.last as SqLeg) <= t + 0.05 && guard++ < 8) {
			// (Up out of reach with the fox still about below, its scold done: it stays up there and watches it, `SQ_SAFE`.)
			const at = this.at(t);
			if (this.fled && this.goals[0]?.g !== 'do' && at.where !== 'ground' && at.where !== 'gone' && w.fox.awake && Math.hypot(w.fox.mover.x - at.p[0], w.fox.mover.z - at.p[2]) < SQ_SAFE) {
				this.doing = { g: 'do', act: 'watch', dur: 2 + this.r() * 2 };
				this.plan(t, this.doing, w);
				continue;
			}
			const next = this.goals.shift();
			// (Home by a way clear of the fox awake, `wayOut`.)
			const out = (g: SqGoal): SqGoal => (g.g === 'exit' && !g.e && w.fox.awake ? { g: 'exit', e: wayOut([at.p[0], at.p[2]], [w.fox.mover.x, w.fox.mover.z]) } : g);
			if (!next) {
				this.doing = null;
				if (!this.gone) this.plan(t, out({ g: 'exit' }), w);
				break;
			}
			const g = out(next);
			this.doing = g;
			this.plan(t, g, w);
		}
		// Rain sends it home, and the dusk.
		if ((w.raining || w.storm || (w.isNight && !this.bidden)) && this.doing?.g !== 'exit' && !this.gone) {
			this.cut(t);
			this.doing = null;
			this.goals = [{ g: 'exit' }];
		}
	}
	/**
	 * Tells what it makes heard from the last step's second up to this one's (`heardOf` each leg's instants), so each is
	 * told once, at its own second, and none a leg cut short never got to.
	 */
	private tell(w: SqWorld) {
		const from = this.told;
		this.told = w.time;
		for (const l of this.legs)
			for (const h of heardOf(l)) {
				if (h.at < from || h.at >= w.time) continue;
				const p = rootAt(l, h.at).p;
				w.emit({ kind: 'squirrel', what: h.what, x: p[0], y: p[1], z: p[2], time: h.at, strength: 1, dur: h.dur });
			}
	}
	/** The fox near: up out of reach (or out of the picture), and a scold from there. The robot near: it freezes, sits up, and goes on, or bolts if it comes on. */
	private threats(w: SqWorld) {
		const t = w.time;
		const now = this.at(t);
		if (now.where === 'gone') return;
		const [x, , z] = now.p;
		const fox = w.fox.mover;
		const fd = Math.hypot(fox.x - x, fox.z - z);
		// (Coming its way: moving, and headed within a right angle of it.)
		const coming = (m: { x: number; z: number; v: number; h: number }) => m.v > 0.15 && Math.cos(m.h) * (x - m.x) - Math.sin(m.h) * (z - m.z) > 0;
		const bolting = !!(this.doing && 'bolt' in this.doing && this.doing.bolt);
		if (w.fox.awake && now.where === 'ground' && !bolting && (fd < SQ_NEAR || (fd < SQ_FLEE && coming(fox)) || (w.fox.chaseOn && fox.v > 0.15 && fd < SQ_CHASED))) {
			this.bolt([fox.x, fox.z], t);
			return;
		}
		const rob = w.robot.mover;
		const rd = Math.hypot(rob.x - x, rob.z - z);
		const reach = ROBOT_WARY * this.wary * (coming(rob) ? 1 : 0.5);
		if (now.where === 'ground' && rd < reach && t - this.startled > 8 && !this.fled) {
			this.startled = t;
			this.wary = Math.max(0.45, this.wary * 0.85);
			this.cut(t);
			const again = this.doing && this.doing.g !== 'do' ? [this.doing] : [];
			this.goals = [{ g: 'do', act: 'freeze', dur: 0.7 + this.r() * 0.5 }, { g: 'do', act: 'sit', dur: 1.2 + this.r() * 0.8 }, ...again, ...this.goals];
			this.doing = null;
			return;
		}
		// (Still it comes on: away.)
		if (now.where === 'ground' && coming(rob) && rd < this.wary + 0.3 && t - this.startled > 1.6 && t - this.startled < 8 && !this.fled) this.bolt([rob.x, rob.z], t);
	}
	/**
	 * Away from a threat at `from`: up out of reach (the crates, the ladder to the rail), the nearer of the two it gets to
	 * well before the threat could (`UP_FIRST`); only where it would not, off into the wood. Never by a way that takes it
	 * past the threat (`SQ_PASS`): into the wood the nearest way that does not, or the one that keeps furthest from it.
	 */
	bolt(from: P2, t: number) {
		const { p } = this.at(t);
		const ups: { goal: SqGoal; at: P2 }[] = [
			{ goal: { g: 'up', to: 'crate', bolt: true }, at: STACK.ground },
			{ goal: { g: 'up', to: 'rail', bolt: true }, at: LADDER.foot },
		];
		const mine = (r: { at: P2 }) => Math.hypot(r.at[0] - p[0], r.at[1] - p[2]);
		const here: P2 = [p[0], p[2]];
		const clear = (at: P2) => wayDist(here, at, from) > Math.min(SQ_PASS, 0.8 * Math.hypot(from[0] - p[0], from[1] - p[2]));
		const first = ups.filter((r) => mine(r) / SPEED.bolt + UP_FIRST < Math.hypot(r.at[0] - from[0], r.at[1] - from[1]) / UP_FIRST_V && clear(r.at));
		const e = wayOut(here, from);
		const best = first.length ? first.reduce((a, b) => (mine(b) < mine(a) ? b : a)) : { goal: { g: 'exit', e, bolt: true } as SqGoal, at: e };
		this.cut(t);
		this.fled = true;
		const scold: SqGoal[] = best.goal.g === 'up' ? [{ g: 'do', act: 'scold', dur: 3.5 + this.r() * 1.5 }, { g: 'do', act: 'watch', dur: 6 + this.r() * 4 }] : [];
		this.goals = [best.goal, ...scold, { g: 'exit' }];
		this.doing = null;
	}
	/** Ends what it is doing at `t`: the leg it is on holds there, the rest are dropped. */
	cut(t: number) {
		const i = this.legs.findLastIndex((l) => l.t0 <= t);
		const l = this.legs[i];
		// (A leap is seen through: it lands. One already over is cut at its end.)
		if (!l || l.kind === 'leap' || endOf(l) <= t) {
			this.legs = this.legs.slice(0, i + 1);
			return;
		}
		this.legs = [...this.legs.slice(0, i), { ...l, stop: t }];
	}

	/** The goals of a visit of `kind` (from wherever it comes in). */
	private visitOf(kind: SqVisit, w: SqWorld, from: P2): SqGoal[] {
		const r = this.r;
		// (A place away from the two, as far as it can tell from the wood's edge: a few tries.)
		const away = <T>(list: readonly T[], at: (c: T) => P2): T => {
			let best = list[0];
			let room = -1;
			for (let k = 0; k < 6; k++) {
				const c = list[Math.floor(r() * list.length)];
				const m = Math.min(wayDist(from, at(c), [w.fox.mover.x, w.fox.mover.z]), wayDist(from, at(c), [w.robot.mover.x, w.robot.mover.z]));
				if (m > 3.2) return c;
				if (m > room) [best, room] = [c, m];
			}
			return best;
		};
		const dig = () => away(DIGS, (c) => c.at);
		const forage = () => away(FORAGE, (c) => c);
		if (kind === 'bury') {
			const d = dig();
			const [x2, z2] = forage();
			return [
				{ g: 'to', x: d.at[0], z: d.at[1], h: d.h },
				{ g: 'do', act: 'forage', dur: 1.2 + r() * 0.8 },
				{ g: 'do', act: 'bury', dur: 3.4 },
				{ g: 'do', act: 'sit', dur: 1.4 + r() },
				{ g: 'to', x: x2, z: z2 },
				{ g: 'do', act: 'forage', dur: 2 + r() * 1.5 },
				{ g: 'do', act: 'sit', dur: 1 + r() },
				{ g: 'exit' },
			];
		}
		if (kind === 'rail') {
			const [x, z] = forage();
			const along = lerp(RAIL.x0 + 0.3, RAIL.x1 - 0.5, r());
			return [
				{ g: 'to', x, z },
				{ g: 'do', act: 'forage', dur: 1 + r() },
				{ g: 'up', to: 'rail', x: along },
				{ g: 'do', act: 'sit', dur: 1.2 },
				{ g: 'do', act: 'eat', dur: 6 + r() * 2 },
				{ g: 'do', act: 'sit', dur: 1.5 + r() },
				{ g: 'exit' },
			];
		}
		if (kind === 'raid') {
			const [x, z] = forage();
			if (baffleStands(w)) {
				return [
					{ g: 'to', x, z },
					{ g: 'do', act: 'forage', dur: 1 + r() },
					{ g: 'up', to: 'feeder' },
					{ g: 'do', act: 'scold', dur: 1.5 + r() * 0.6 },
					{ g: 'exit' },
				];
			}
			return [
				{ g: 'to', x, z },
				{ g: 'do', act: 'forage', dur: 1 + r() },
				{ g: 'up', to: 'feeder' },
				{ g: 'do', act: 'stuff', dur: 7 + r() * 3 },
				{ g: 'exit' },
			];
		}
		const d = this.caches.length ? this.caches[Math.floor(r() * this.caches.length)] : dig();
		return [
			{ g: 'to', x: d.at[0], z: d.at[1], h: d.h },
			{ g: 'do', act: 'forage', dur: 1.4 + r() },
			{ g: 'do', act: 'unearth', dur: 2.6 },
			{ g: 'up', to: 'crate' },
			{ g: 'do', act: 'eat', dur: 6 + r() * 2 },
			{ g: 'do', act: 'sit', dur: 1 + r() },
			{ g: 'exit' },
		];
	}
	/** About how long a visit's goals take (for the daylight left). */
	private plannedSecs(goals: SqGoal[]): number {
		let s = 0;
		for (const g of goals) s += g.g === 'do' ? g.dur : g.g === 'up' ? 5 : g.g === 'exit' ? 5 : g.g === 'to' ? 3 : 0;
		return s;
	}

	// ---- planning a goal into legs, from where the last leg leaves it ----

	private plan(now: number, g: SqGoal, w: SqWorld) {
		const P = new Planner(this, Math.max(now, endOf(this.last as SqLeg)));
		if (g.g === 'to') {
			P.down(!!g.bolt);
			P.dash([g.x, g.z], !!g.bolt);
			if (g.h !== undefined) P.face(g.h);
		} else if (g.g === 'exit') {
			P.down(this.fled);
			const e = g.e ?? ENTRIES.reduce((a, b) => (Math.hypot(b[0] - P.p[0], b[1] - P.p[2]) < Math.hypot(a[0] - P.p[0], a[1] - P.p[2]) ? b : a));
			P.dash(e, this.fled);
			// (And comes again after a while: sooner the first few times.)
			this.next = P.t + (this.visits < 3 ? 18 + this.r() * 22 : 25 + this.r() * 45);
			P.gone();
		} else if (g.g === 'up') {
			if (P.where !== g.to) P.down(!!g.bolt);
			if (g.to === 'rail') {
				if (P.where !== 'rail') {
					P.dash(LADDER.foot, !!g.bolt);
					P.climbLadder(!!g.bolt);
				}
				const x = g.x ?? (g.bolt ? lerp(RAIL.x0 + 0.4, RAIL.x1 - 0.4, this.r()) : P.p[0]);
				P.railTo(x, !!g.bolt);
			} else if (g.to === 'feeder') {
				if (P.where !== 'feeder') {
					P.dash(POST.foot, !!g.bolt);
					if (baffleStands(w)) {
						P.hitBaffle();
						if (this.goals[0]?.g === 'do' && this.goals[0].act === 'stuff') this.goals[0] = { g: 'do', act: 'scold', dur: 1.5 + this.r() * 0.6 };
					} else P.upFeeder();
				}
			} else if (P.where !== 'crate') {
				P.dash(STACK.ground, !!g.bolt);
				P.upStack();
			}
		} else if (g.g === 'nut') P.nut = g.take;
		else P.act(g.act, g.dur);
		this.legs.push(...P.out);
	}
}

/** Plans legs on from the end of the last one: where it is, which way it faces, what it carries. */
class Planner {
	out: SqLeg[] = [];
	t: number;
	p: V3;
	f: V3;
	u: V3;
	where: SqWhere;
	nut: 0 | 1;
	full: boolean;
	constructor(
		readonly sq: Squirrel,
		t: number,
	) {
		const l = sq.last as SqLeg;
		this.t = t;
		const end = rootAt(l, endOf(l));
		this.p = end.p;
		this.f = end.f;
		this.u = end.u;
		this.where = l.kind === 'run' && l.ground ? 'ground' : l.where;
		this.nut = nutAfter(l);
		this.full = !!l.full || (l.act === 'stuff' && l.stop === undefined);
	}
	private push(l: Omit<SqLeg, 'pf' | 'pu' | 'nut' | 'seed'> & { nut?: 0 | 1 }) {
		const leg: SqLeg = { pf: this.f, pu: this.u, nut: this.nut, seed: this.sq.r(), ...(this.full ? { full: 1 as const } : {}), ...l };
		this.out.push(leg);
		this.t = leg.t1;
		const e = rootAt(leg, leg.t1);
		this.p = e.p;
		this.f = e.f;
		this.u = e.u;
		this.where = leg.where;
	}
	/** Along the ground to `q`: in dashes of a metre or so with a pause between (a look round, now and then sat up), or a bolt all the way. */
	dash(q: P2, bolt: boolean) {
		const way = wayTo([this.p[0], this.p[2]], q);
		const r = this.sq.r;
		const total = way.reduce((s, w, i) => (i ? s + Math.hypot(w[0] - way[i - 1][0], w[1] - way[i - 1][1]) : 0), 0);
		if (total < 0.02) return;
		this.turnClear(cutWay(way, 0, Math.min(total, 0.15)).at(-1) as P2);
		let done = 0;
		while (done < total - 0.01) {
			const left = total - done;
			const step = bolt || left < 1.9 ? left : 0.6 + r() * 0.9;
			const pts = cutWay(way, done, done + step).map(([x, z]): V3 => [x, 0, z]);
			const v = bolt ? SPEED.bolt : SPEED.dash * (0.85 + 0.3 * r());
			this.push({ kind: 'run', t0: this.t, t1: this.t + step / v + 0.12, pts, f: this.f, u: UP, ground: true, where: 'ground' });
			done += step;
			if (bolt || done >= total - 0.01) break;
			// (Not where its head would be in something, at a corner of its way round a crate, nor across a slab's edge: it
			// runs on. The way is the one it set out on, so it stops only where it may stand as it is.)
			if (!bodyClear(this.p, this.f) || !level(this.p, this.f)) continue;
			const k = r();
			this.act(k < 0.22 ? 'sit' : 'pause', k < 0.22 ? 0.8 + r() * 0.8 : 0.25 + r() * 0.45);
		}
	}
	/**
	 * Off from where it stands the other way (more than a right angle round: a bolt back from where it was going): round
	 * by the side where all of it keeps clear of things. Its turns are about its hind feet (`rootAt`), and the short way
	 * round may swing its head into a crate it was running by: then half the long way round first, standing.
	 */
	private turnClear(to: P2) {
		if (this.where !== 'ground') return;
		const dir: V3 = [to[0] - this.p[0], 0, to[1] - this.p[2]];
		if (len(dir) < 1e-3) return;
		const d = norm(dir);
		const f = norm([this.f[0], 0, this.f[2]]);
		const c = dot(f, d);
		if (c > -0.2) return;
		const h0 = Math.atan2(-f[2], f[0]);
		const ang = Math.acos(clamp(c, -1, 1));
		const y = cross(f, d)[1];
		const s0 = Math.abs(y) < 1e-4 ? 1 : Math.sign(y);
		// (How near things as high as its head (`HEAD_HIGH`) its head comes as it goes round: the nearer, the worse.)
		const room = (sense: number, a: number) => {
			let m = Infinity;
			for (let k = 1; k <= 8; k++) {
				const h = fwd(h0 + (sense * k * a) / 8);
				for (const o of [0.2, 0.26, 0.32]) for (let r = 0.02; r <= 0.16 && r < m; r += 0.02) if (!clear(this.p[0] + h[0] * o, this.p[2] + h[2] * o, r, HEAD_HIGH, BOUNDS)) m = r;
			}
			return m;
		};
		if (room(s0, ang) >= room(-s0, TAU - ang)) return;
		this.push({ kind: 'still', t0: this.t, t1: this.t + 0.2, pts: [this.p], f: fwd(h0 - (s0 * (TAU - ang)) / 2), u: this.u, act: 'pause', where: this.where });
	}
	/**
	 * Stopped on the ground across a slab's edge (its feet on two levels: `level`), it shuffles to the nearest place
	 * all on one, ahead of it first, then to a side, straight there and with all of it clear of the solids there (the
	 * stones left of broken slabs lie by their edges): what it then does it does standing square.
	 */
	settle() {
		if (this.where !== 'ground' || level(this.p, this.f)) return;
		const ff = norm([this.f[0], 0, this.f[2]]);
		for (const d of [0.07, 0.14, -0.07, 0.21, -0.14, 0.28, -0.21])
			for (const w of [0, 0.08, -0.08, 0.16, -0.16]) {
				const q: V3 = [this.p[0] + ff[0] * d - ff[2] * w, 0, this.p[2] + ff[2] * d + ff[0] * w];
				if (!level(q, ff) || !straight([this.p[0], this.p[2]], [q[0], q[2]])) continue;
				// (All of it clear where it stops, and as it goes, facing the way it goes.)
				const dir = norm([q[0] - this.p[0], 0, q[2] - this.p[2]]);
				if (!bodyClear(q, ff) || !bodyClear(this.p, dir) || !bodyClear(q, dir)) continue;
				this.push({ kind: 'run', t0: this.t, t1: this.t + Math.hypot(d, w) / SPEED.dash + 0.1, pts: [[this.p[0], 0, this.p[2]], q], f: this.f, u: UP, ground: true, where: 'ground' });
				return;
			}
	}
	/** Turns to face heading `h` where it is. */
	face(h: number) {
		this.settle();
		this.push({ kind: 'still', t0: this.t, t1: this.t + 0.3, pts: [this.p], f: fwd(h), u: this.u, act: 'pause', where: this.where });
	}
	/** Stays at what it is on, doing `act`. */
	act(act: SqAct, dur: number) {
		this.settle();
		// (Its head in something where it stopped: it turns, the least it must, to where all of it is clear.)
		if (this.where === 'ground' && !bodyClear(this.p, this.f)) {
			const h0 = Math.atan2(-this.f[2], this.f[0]);
			const turns = [1, 2, 3, 4, 5, 6, 7, 8].flatMap((i) => [(i * Math.PI) / 8, (-i * Math.PI) / 8]);
			const h = turns.map((d) => h0 + d).find((h) => bodyClear(this.p, fwd(h)));
			if (h !== undefined) this.push({ kind: 'still', t0: this.t, t1: this.t + 0.3, pts: [this.p], f: fwd(h), u: this.u, act: 'pause', where: this.where });
		}
		const hole = act === 'bury' || act === 'unearth' || act === 'dig' ? add(this.p, mulS(this.f, 0.27)) : undefined;
		if (hole) hole[1] = drawnGroundAt(hole[0], hole[2]);
		// (Nothing to eat, it sits up and looks round instead.)
		if (act === 'eat' && !this.nut) act = 'sit';
		this.push({ kind: 'still', t0: this.t, t1: this.t + dur, pts: [this.p], f: this.f, u: this.u, act, hole, where: this.where });
		if (act === 'bury') this.sq.caches.push({ at: [this.p[0], this.p[2]], h: Math.atan2(-this.f[2], this.f[0]) });
		if (act === 'unearth') {
			const i = this.sq.caches.findIndex((c) => Math.hypot(c.at[0] - this.p[0], c.at[1] - this.p[2]) < 0.3);
			if (i >= 0) this.sq.caches.splice(i, 1);
		}
		// (What it carries after: the nut buried or eaten is gone, one dug up is in its mouth.)
		this.nut = act === 'bury' || act === 'eat' ? 0 : act === 'unearth' ? 1 : this.nut;
		this.full ||= act === 'stuff';
	}
	/** A leap to `to`, landing in the frame `f`, `u`, `h` over the straight line, `dur` long. */
	leap(to: V3, f: V3, u: V3, h: number, dur: number, where: SqWhere, roll = false) {
		// (Onto the ground: where it will stand, across the joints, so the landing and the standing meet.)
		if (where === 'ground') to = [to[0], groundUnder(to, f), to[2]];
		this.push({ kind: 'leap', t0: this.t, t1: this.t + dur, pts: [this.p, to], f, u, h, where, ...(roll ? { roll: 1 as const } : {}) });
	}
	/** From a perch down to the ground (nothing, if it is on it). */
	down(bolt: boolean) {
		if (this.where === 'rail') {
			this.railTo(RAIL.x1 - 0.02, bolt);
			// Onto the ladder's upright head first, down it, and off at its foot.
			// (High, over the lamp on the rail's end.)
			this.leap([LADDER.x, LADDER.top - 0.04, LADDER.z], [0, -1, 0], LADDER.back, 0.6, 0.48, 'rail');
			const v = (bolt ? 1.3 : 1) * SPEED.climb;
			const y0 = FLOOR + 0.32;
			this.push({ kind: 'run', t0: this.t, t1: this.t + (this.p[1] - y0) / v + 0.15, pts: [this.p, [LADDER.x, y0, LADDER.z]], f: [0, -1, 0], u: LADDER.back, where: 'rail' });
			const foot = g3(LADDER.foot[0], LADDER.foot[1]);
			this.leap(foot, norm([0.3, 0, 1]), UP, 0.05, 0.28, 'ground');
		} else if (this.where === 'feeder') {
			// (A drop off the tray, up over its lip and out on the eye's side, clear of the post's foot.)
			this.leap(g3(POST.off[0], POST.off[1]), norm([0.5, 0, 0.85]), UP, 0.12, 0.5, 'ground');
		} else if (this.where === 'crate') {
			const s = STACK.step;
			this.leap([s[0], LOW_TOP, s[1]], norm([s[0] - this.p[0], 0, s[1] - this.p[2]]), UP, 0.08, 0.32, 'crate');
			const gr = g3(STACK.ground[0], STACK.ground[1]);
			this.leap(gr, norm([gr[0] - this.p[0], 0, gr[2] - this.p[2]]), UP, 0.22, 0.38, 'ground');
		}
	}
	/** From the ladder's foot up its front upright and onto the rail's end. */
	climbLadder(bolt: boolean) {
		const v = (bolt ? 1.4 : 1) * SPEED.climb;
		// (High enough that its tail, hanging below it, is clear of the ground.)
		const start: V3 = [LADDER.x, FLOOR + 0.42, LADDER.z];
		this.leap(start, [0, 1, 0], LADDER.back, 0.06, 0.26, 'rail');
		const top: V3 = [LADDER.x, LADDER.top - 0.04, LADDER.z];
		this.push({ kind: 'run', t0: this.t, t1: this.t + (top[1] - start[1]) / v + 0.15, pts: [start, top], f: [0, 1, 0], u: LADDER.back, where: 'rail' });
		// (Up over the end post's top.)
		this.leap([RAIL.x1 - 0.02, RAIL.y + railHop(RAIL.x1 - 0.02), RAIL.z], [-1, 0, 0], UP, 0.7, 0.5, 'rail');
	}
	/** Along the rail to `x`, hopping over its posts' tops. */
	railTo(x: number, bolt: boolean) {
		// (It stops between posts, never on one.)
		let to = clamp(x, RAIL.x0, RAIL.x1);
		const near = RAIL_POSTS.reduce((a, b) => (Math.abs(b - to) < Math.abs(a - to) ? b : a));
		if (Math.abs(near - to) < 0.36) to = clamp(near + Math.sign(to - near || 1) * 0.36, RAIL.x0, RAIL.x1);
		const d = Math.abs(to - this.p[0]);
		if (d < 0.02) return;
		const v = (bolt ? 1.5 : 1) * SPEED.rail;
		this.push({ kind: 'run', t0: this.t, t1: this.t + d / v + 0.14, pts: [this.p, [to, RAIL.y, RAIL.z]], f: [Math.sign(to - this.p[0]), 0, 0], u: UP, rail: true, where: 'rail' });
	}
	/**
	 * Up the feeder: a spring from the ground onto its post (`POST`, its back to the eye, round it in its arms) as high as
	 * its head goes under the tray; out from under it to hang from the tray's front lip (a roll: out first, then up); and
	 * up over the lip onto the tray, where it sits up by the seed.
	 */
	upFeeder() {
		// (Facing the post first: the spring is straight up its front.)
		this.face(Math.PI / 2);
		this.leap(POST.on, [0, 1, 0], POST.back, 0.05, 0.36, 'feeder');
		this.leap(POST.lip, [0, 1, 0], POST.back, 0, 0.45, 'feeder', true);
		this.leap(POST.sit, POST.sitF, UP, 0.1, 0.4, 'feeder');
	}
	/**
	 * Foiled by the baffle: springs up the post into the underside of the slick metal pan, scrambles in place (`slip`),
	 * and slides back down to the stone (`POST.off`), turning to face the post before scolding and retreating.
	 */
	hitBaffle() {
		this.face(Math.PI / 2);
		this.leap(POST.underBaffle, POST.slipF, POST.slipU, 0.03, 0.28, 'feeder');
		this.push({ kind: 'still', t0: this.t, t1: this.t + 0.48, pts: [POST.underBaffle], f: POST.slipF, u: POST.slipU, act: 'slip', where: 'feeder' });
		this.leap(g3(POST.foot[0], POST.foot[1]), [0, 0, -1], UP, 0.03, 0.34, 'ground');
	}
	/** Up the crate stack: onto the lower crate's bare corner, then the upper's top. */
	upStack() {
		const s = STACK.step;
		// (High, to clear the crate's edge.)
		this.leap([s[0], LOW_TOP, s[1]], norm([s[0] - this.p[0], 0, s[1] - this.p[2]]), UP, 0.32, 0.38, 'crate');
		const top = STACK.top;
		// (Sat on the top facing the eye, its front over the edge: what it drops falls clear.)
		this.leap([top[0], HIGH_TOP, top[1]], fwd(-Math.PI / 4 + 0.2), UP, 0.1, 0.32, 'crate');
	}
	gone() {
		this.push({ kind: 'gone', t0: this.t, t1: Infinity, pts: [this.p], f: this.f, u: this.u, where: 'gone', nut: 0 });
	}
}

/**
 * The way into the wood from `here` with a threat at `from`: the nearest whose way keeps clear of it (`SQ_PASS`, or four
 * fifths of how far it is now if that is less), or the one that keeps furthest from it.
 */
function wayOut(here: P2, from: P2): P2 {
	const clear = (at: P2) => wayDist(here, at, from) > Math.min(SQ_PASS, 0.8 * Math.hypot(from[0] - here[0], from[1] - here[1]));
	const ways = ENTRIES.filter(clear);
	const near = (a: P2, b: P2) => (Math.hypot(b[0] - here[0], b[1] - here[1]) < Math.hypot(a[0] - here[0], a[1] - here[1]) ? b : a);
	return ways.length ? ways.reduce(near) : ENTRIES.reduce((a, b) => (wayDist(here, b, from) > wayDist(here, a, from) ? b : a));
}
/** How near the way from `a` to `b` (round things, as it would run it) comes to `q`. */
function wayDist(a: P2, b: P2, q: P2): number {
	const w = wayTo(a, b);
	let m = Infinity;
	for (let i = 1; i < w.length; i++) m = Math.min(m, segDist(w[i - 1], w[i], q));
	return m;
}
/** How far `q` is from the segment `a`..`b`. */
function segDist(a: P2, b: P2, q: P2): number {
	const dx = b[0] - a[0];
	const dz = b[1] - a[1];
	const k = clamp(((q[0] - a[0]) * dx + (q[1] - a[1]) * dz) / (dx * dx + dz * dz || 1));
	return Math.hypot(a[0] + dx * k - q[0], a[1] + dz * k - q[1]);
}
/** The stretch of `way` from `a` to `b` metres along it. */
function cutWay(way: readonly P2[], a: number, b: number): P2[] {
	const out: P2[] = [];
	let s = 0;
	const at = (i: number, d: number): P2 => {
		const [x0, z0] = way[i - 1];
		const [x1, z1] = way[i];
		const l = Math.hypot(x1 - x0, z1 - z0) || 1;
		return [x0 + ((x1 - x0) * d) / l, z0 + ((z1 - z0) * d) / l];
	};
	for (let i = 1; i < way.length; i++) {
		const l = Math.hypot(way[i][0] - way[i - 1][0], way[i][1] - way[i - 1][1]);
		if (s + l >= a && !out.length) out.push(at(i, a - s));
		if (s + l >= b) {
			out.push(at(i, b - s));
			return out;
		}
		if (out.length) out.push(way[i]);
		s += l;
	}
	if (!out.length) out.push(way[way.length - 1]);
	out.push(way[way.length - 1]);
	return out;
}

// ---------------------------------------------------------------- where it is on a leg (closed form)

/** The leg it is on at `t` (the last begun), or null before the first. */
export function legAt(legs: readonly SqLeg[], t: number): SqLeg | null {
	for (let i = legs.length - 1; i >= 0; i--) if (legs[i].t0 <= t) return legs[i];
	return null;
}
/** How far along a run of `L` metres it is `tau` seconds into it, over `T` seconds: quick up to speed, steady, quick to a stop. */
function runS(L: number, T: number, tau: number): { s: number; v: number } {
	const r = Math.min(0.16, T / 2);
	const v = L / (T - r);
	if (tau <= 0) return { s: 0, v: 0 };
	if (tau >= T) return { s: L, v: 0 };
	if (tau < r) return { s: (v * tau * tau) / (2 * r), v: (v * tau) / r };
	if (tau > T - r) return { s: L - (v * (T - tau) ** 2) / (2 * r), v: (v * (T - tau)) / r };
	return { s: v * (tau - r / 2), v };
}
function polyLen(pts: readonly V3[]): number {
	let L = 0;
	for (let i = 1; i < pts.length; i++) L += len(sub(pts[i], pts[i - 1]));
	return L;
}
function polyAt(pts: readonly V3[], s: number): V3 {
	for (let i = 1; i < pts.length; i++) {
		const l = len(sub(pts[i], pts[i - 1]));
		if (s <= l || i === pts.length - 1) return add(pts[i - 1], mulS(sub(pts[i], pts[i - 1]), l > 1e-9 ? clamp(s / l) : 1));
		s -= l;
	}
	return pts[0];
}
/** Turns `a` toward `b` by `w` (0..1) of the angle between them. */
function turnToward(a: V3, b: V3, w: number): V3 {
	const c = clamp(dot(a, b), -1, 1);
	const ang = Math.acos(c);
	if (ang < 1e-4 || w >= 1) return b;
	let k = cross(a, b);
	if (len(k) < 1e-4) k = Math.abs(a[1]) < 0.9 ? [0, 1, 0] : [1, 0, 0];
	return norm(xform(rotAxis(norm(k), ang * w), a));
}
/**
 * Where its root is on leg `l` at `t`, which way it faces and which way is up off what it is on, how fast it goes, and
 * how far it has run (for the bounding gait's phase).
 */
export function rootAt(l: SqLeg, t: number): { p: V3; f: V3; u: V3; v: number; dist: number; air: number } {
	const te = Math.min(t, endOf(l));
	const tau = te - l.t0;
	if (l.kind === 'leap') {
		const k = clamp(tau / (l.t1 - l.t0));
		const a = l.pts[0];
		const b = l.pts[1];
		if (l.roll) {
			// (Out from what it clings to before it turns: its haunches swing in as it does.)
			const ex = smooth(0, 0.35, k);
			const w = smooth(0.1, 0.6, k);
			// (Up as it turns: its head comes down as it goes over, and its tail, under it, up off the ground.)
			const p: V3 = [lerp(a[0], b[0], ex), lerp(a[1], b[1], smooth(0.02, 0.55, k)), lerp(a[2], b[2], ex)];
			return { p, f: norm(turnToward(l.pf, l.f, w)), u: norm(turnToward(l.pu, l.u, w)), v: len(sub(b, a)) / (l.t1 - l.t0), dist: 0, air: 0 };
		}
		const e = k * k * (3 - 2 * k) * 0.35 + k * 0.65;
		// (Up, it rises first and comes over onto what it lands on, out over the edge it springs from slowly at first;
		// down, it goes out first and drops.)
		const up = b[1] > a[1];
		const ey = up ? 1 - (1 - e) * (1 - e) : e * e;
		const ex = up && b[1] - a[1] > 0.1 ? Math.pow(e, 1.6) : e;
		const p: V3 = [lerp(a[0], b[0], ex), lerp(a[1], b[1], ey) + 4 * (l.h ?? 0.1) * e * (1 - e), lerp(a[2], b[2], ex)];
		const w = smooth(0, 0.85, k);
		return { p, f: norm(turnToward(l.pf, l.f, w)), u: norm(turnToward(l.pu, l.u, w)), v: len(sub(b, a)) / (l.t1 - l.t0), dist: 0, air: Math.sin(Math.PI * k) };
	}
	if (l.kind === 'run') {
		const L = polyLen(l.pts);
		const { s, v } = runS(L, l.t1 - l.t0, tau);
		const p = polyAt(l.pts, s);
		const ahead = sub(polyAt(l.pts, Math.min(L, s + 0.06)), polyAt(l.pts, Math.max(0, s - 0.06)));
		let dir = len(ahead) > 1e-5 ? norm(ahead) : l.pf;
		if (l.ground) {
			dir = norm([dir[0], 0, dir[2]]);
			p[1] = groundUnder(p, dir);
		}
		if (l.rail) p[1] = RAIL.y + railHop(p[0]);
		const w = smooth(0, TURN, tau);
		return { p, f: turnToward(l.pf, dir, w), u: turnToward(l.pu, l.u, w), v, dist: s, air: 0 };
	}
	const p: V3 = [...l.pts[0]];
	if (l.kind === 'still' && l.where === 'ground') p[1] = groundUnder(p, l.f);
	const w = smooth(0, TURN, tau);
	return { p, f: turnToward(l.pf, l.f, w), u: turnToward(l.pu, l.u, w), v: 0, dist: 0, air: 0 };
}
/** The undersides of its paws and hind feet (squirrelMesh's), each side: what reaches the ground first. */
const ring = (c: V3, rx: number, ry: number, n = 12): V3[] => Array.from({ length: n }, (_, k): V3 => [c[0] + rx * Math.cos((k * TAU) / n), c[1] + ry * Math.sin((k * TAU) / n), c[2]]);
// (Each foot across its width too: a slab's edge can run under one side of it. The hind feet a little longer and the haunches
// a little rounder than drawn, as hull.ts takes them; and closer round, a slab's edge being sharp.)
const SOLES = {
	// (Its tail's first plume as squirrelMesh builds it, all round: pitched, the lowest of it may be any side or its end.)
	tail: plumeSkin(TAIL[0], TAIL[1], 0.042, 0.02),
	fore: [-1, 1].flatMap((s) => [-0.012, 0, 0.012].flatMap((w) => ring([0.195, 0.012, s * 0.026 + w], 0.016, 0.01))),
	// (The body's underside, squirrelMesh's egg, and a little under it for its fur's give: over a slab's edge as it
	// runs, it goes over it.)
	belly: [-0.02, 0.03, 0.075, 0.12, 0.17, 0.19].flatMap((x) => [-0.03, 0, 0.03].map((z): V3 => [x, 0.098 - 0.068 * Math.sqrt(Math.max(0, 1 - ((x - 0.075) / 0.12) ** 2)) - 0.012, z])),
	hind: [-1, 1].flatMap((s) => [...[-0.016, 0, 0.016].flatMap((w) => ring([0.035, 0.012, s * 0.04 + w], 0.05 + 0.008, 0.012, 24)), ...[-0.03, 0, 0.03].flatMap((w) => ring([0.005, 0.068, s * 0.034 + w], 0.058 + 0.008, 0.052 + 0.008, 24))]),
};
/** What stands as high as its head going along (a crate, a post; not the low stones of broken slabs). */
const HEAD_HIGH = SOLIDS.filter((s) => (s.h ?? Infinity) > 0.15);
/** Where along it (m from its hind feet, forward) it is a body: kept clear of the solids where it stops (`Planner.settle`). */
const BODY_ALONG = [-0.12, 0, 0.12, 0.24, 0.32];
/** Whether all of it, at `p` facing `f`, is clear of the solids (`BODY_ALONG`), its head turned as it looks round too. */
function bodyClear(p: V3, f: V3): boolean {
	const ff = norm([f[0], 0, f[2]]);
	return BODY_ALONG.every((o) => clear(p[0] + ff[0] * o, p[2] + ff[2] * o, 0.12, SOLIDS, BOUNDS));
}
/** How far apart the ground's heights under its feet may be for it to stand square (m): a slope, not a slab's edge (some 6 cm). */
const LEVEL = 0.025;
/** Whether the ground under it, facing `f` at `p` (hind feet to the hole its fore paws dig), is all of one level. */
function level(p: V3, f: V3): boolean {
	const ff = norm([f[0], 0, f[2]]);
	let lo = Infinity;
	let hi = -Infinity;
	for (const o of [-0.12, -0.06, 0, 0.06, 0.12, 0.18, 0.24, 0.3])
		for (const w of [-0.07, 0, 0.07]) {
			const y = drawnGroundAt(p[0] + ff[0] * o - ff[2] * w, p[2] + ff[2] * o + ff[0] * w);
			lo = Math.min(lo, y);
			hi = Math.max(hi, y);
		}
	return hi - lo < LEVEL;
}
/** The ground under it, facing `f` at `p`: the highest under its length, so it stands across a joint of the slabs, not in it. */
function groundUnder(p: V3, f: V3, along = [-0.1, -0.05, 0, 0.05, 0.1, 0.16]): number {
	const ff = norm([f[0], 0, f[2]]);
	let y = -Infinity;
	// (Its feet are a hand apart across: under each side too.)
	for (const o of along) for (const w of [-0.045, 0, 0.045]) y = Math.max(y, drawnGroundAt(p[0] + ff[0] * o - ff[2] * w, p[2] + ff[2] * o + ff[0] * w));
	return y;
}
const lerp3v = (a: V3, b: V3, t: number): V3 => [lerp(a[0], b[0], t), lerp(a[1], b[1], t), lerp(a[2], b[2], t)];
/** Over a rail post's top it goes higher, all of it (paws to haunches): the posts' caps stand a little over the rail. */
const railHop = (x: number) => {
	let h = 0;
	for (const px of RAIL_POSTS) h = Math.max(h, 0.05 * (1 - smooth(0.24, 0.34, Math.abs(x - px))));
	return h;
};

// ---------------------------------------------------------------- its pose

/** How it holds itself at a moment: the joints' angles, what it holds, whether it is there at all. */
export type SqPose = {
	on: boolean;
	root: M4;
	/** Reared up on its haunches (rad, nose up about the hips), and crouched low (m). */
	rear: number;
	crouch: number;
	/** The bound: the body's arch, the fore and hind legs' swing (rad, + forward). */
	arch: number;
	fore: number;
	hind: number;
	/** The fore paws brought up to the mouth (0..1). */
	paws: number;
	/** The head: turned (+ left), and pitched (+ up) over what the body does. */
	yaw: number;
	pitch: number;
	/** The tail's three bends (rad), and its sway to the side. */
	tail: [number, number, number];
	sway: number;
	/** The nut: none, in its mouth, in its paws, or in the ground at `nutAt` (`nutIn` how far down, 0..1). */
	nut: 0 | 1 | 2 | 3;
	nutAt: V3;
	nutSize: number;
	/** Crumbs falling from its paws (0 none), and how far down they fall. */
	crumbs: number;
	/** Its cheeks stuffed (0..1): the head fuller across. */
	cheeks: number;
	drop: number;
	/** What it stands on (its feet should be on it): the height of the surface under its hind feet, or null in the air or on a climb. */
	stand: number | null;
};
const NONE: SqPose = { on: false, root: new Float32Array(16), rear: 0, crouch: 0, arch: 0, fore: 0, hind: 0, paws: 0, yaw: 0, pitch: 0, tail: [0, 0, 0], sway: 0, nut: 0, nutAt: [0, 0, 0], nutSize: 1, crumbs: 0, cheeks: 0, drop: 0, stand: null };
/** The world frame of a root at `p` facing `f` with `u` up. */
function frameAt(p: V3, f: V3, u: V3): M4 {
	const y = norm(u);
	let x = sub(f, mulS(y, dot(f, y)));
	x = len(x) > 1e-5 ? norm(x) : norm(cross(y, [0, 0, 1]));
	const z = cross(x, y);
	const m = new Float32Array(16);
	m.set([x[0], x[1], x[2], 0, y[0], y[1], y[2], 0, z[0], z[1], z[2], 0, p[0], p[1], p[2], 1]);
	return m;
}
/** Its tail held up in an S (rest), and a flick: a quick wave from root to tip. */
const flick = (s: number) => (s > 0 && s < 0.36 ? Math.sin((s / 0.36) * TAU) * Math.sin((Math.PI * s) / 0.36) : 0);

/** How it is at second `t` on `legs` (from the Sim, or a Frame's copy). */
export function squirrelPose(legs: readonly SqLeg[], t: number): SqPose {
	const l = legAt(legs, t);
	if (!l || l.kind === 'gone') return NONE;
	const R = rootAt(l, t);
	const tau = Math.min(t, endOf(l)) - l.t0;
	const T = l.t1 - l.t0;
	const sd = l.seed * 97.3;
	const pose: SqPose = { ...NONE, on: true, tail: [0, 0, 0], nutAt: [0, 0, 0] };
	let p = R.p;
	let f = R.f;
	let u = R.u;
	// The ground's slope under it, from its hind feet to its fore paws.
	if ((l.kind === 'run' && l.ground) || (l.kind === 'still' && l.where === 'ground')) {
		const ff = norm([f[0], 0, f[2]]);
		// (Each the highest under that end, so a joint of the slabs under a foot does not tip it.)
		const gb = groundUnder(p, ff, [-0.1, -0.05, 0, 0.04]);
		const gf = groundUnder(p, ff, [0.12, 0.16, 0.2, 0.24]);
		// (Its hips on what is under its hind feet; tipped to what is under its fore paws.)
		p = [p[0], gb, p[2]];
		f = norm([ff[0], clamp((gf - gb) / 0.22, -0.6, 0.6), ff[2]]);
		// (Its back tipped with it: up is square to the slope.)
		u = norm(cross(norm(cross(f, UP)), f));
		pose.stand = gb;
	}
	pose.nut = l.nut ? 1 : 0;
	pose.cheeks = l.full ? 1 : 0;
	// The tail at rest: up over the back in an S.
	const rest: [number, number, number] = [0, 0, 0];
	const swayT = 0.12 * Math.sin(t * 1.3 + sd);
	if (l.kind === 'run') {
		const speed = clamp(R.v / 2.6);
		const ph = (R.dist / 0.34) * TAU;
		const b = Math.sin(ph);
		const climb = Math.abs(l.f[1]) > 0.5;
		const lift = (climb ? 0.012 : 0.045) * speed * Math.max(0, Math.sin(ph + 0.6));
		p = add(p, mulS(u, lift));
		pose.arch = (climb ? 0.1 : 0.22) * speed * b;
		pose.fore = (climb ? 0.42 : 0.75) * speed * Math.sin(ph + 0.5);
		pose.hind = (climb ? -0.48 : -0.85) * speed * Math.sin(ph - 0.7);
		pose.pitch = (climb ? -0.04 : -0.1) * speed;
		// Streaming behind, rippling.
		pose.tail = [0.5 * speed + 0.1 * Math.sin(ph - 1), -0.5 * speed + 0.25 * speed * Math.sin(ph - 2), -0.25 * speed + 0.3 * speed * Math.sin(ph - 2.8)];
		pose.crouch = 0.01 * speed;
		pose.stand = null;
	} else if (l.kind === 'leap') {
		const k = clamp(tau / T);
		const stretch = Math.sin(Math.PI * k);
		const drop = l.pts[1][1] < l.pts[0][1] - 0.05;
		if (drop) {
			// Descending: hind legs trail smoothly and tuck before landing; forepaws reach down to brace softly.
			const easeIn = smooth(0.52, 0.92, k);
			const brace = easeIn * (1 - smooth(0.92, 1, k));
			pose.fore = 0.38 * stretch * (1 - 0.7 * easeIn) - 0.1 * brace;
			pose.hind = -0.62 * stretch * (1 - 0.45 * smooth(0.6, 0.95, k));
			pose.arch = -0.1 * stretch + 0.08 * brace;
			pose.crouch = 0.012 * brace;
			pose.tail = [0.65 * stretch, -0.25 * stretch, -0.15 * stretch];
		} else {
			pose.fore = 0.9 * stretch;
			pose.hind = -1.0 * stretch;
			pose.arch = -0.15 * stretch;
			pose.tail = [0.9 * stretch, -0.3 * stretch, -0.2 * stretch];
		}
		pose.stand = null;
	} else {
		const k = T > 0 ? clamp(tau / T) : 1;
		const act = l.act ?? 'pause';
		const look = (a: number) => a * Math.sin(t * 1.1 + sd) + 0.25 * a * Math.sin(t * 2.7 + sd * 2);
		// A flick of the tail now and then: one early in a pause, and every couple of seconds.
		const fk = flick(tau - 0.1) + flick(((tau + sd) % 2.3) - 1.5);
		pose.tail = [rest[0] + 0.18 * fk, rest[1] - 0.35 * fk, rest[2] + 0.5 * fk];
		pose.sway = swayT;
		const up = smooth(0, 0.22, tau) * (1 - smooth(T - 0.2, T, tau));
		if (act === 'pause') {
			pose.yaw = look(0.5);
			pose.pitch = 0.1;
		} else if (act === 'sit' || act === 'watch') {
			pose.rear = 1.15 * up;
			pose.paws = 0.35 * up;
			pose.yaw = look(0.7);
			pose.pitch = 0.1;
		} else if (act === 'freeze') {
			pose.crouch = 0.02 * up;
			pose.pitch = 0.15;
			pose.tail = [0.35 * up, -0.1, 0];
			pose.sway = 0;
		} else if (act === 'forage') {
			pose.crouch = 0.008 * up;
			pose.pitch = (-0.68 + 0.07 * Math.sin(t * 11)) * up;
			pose.yaw = 0.32 * up * Math.sin(t * 2.1 + sd);
			pose.fore = (0.04 + 0.04 * Math.sin(t * 5)) * up;
		} else if (act === 'dig' || act === 'bury' || act === 'unearth') {
			// Bury: dig (to 0.3), the nut put in (to 0.45), patted down (to the end). Unearth: dig (to 0.75), the nut taken up.
			const digTo = act === 'unearth' ? 0.75 : act === 'bury' ? 0.3 : 1;
			const digging = k < digTo;
			pose.pitch = -0.8 * up;
			// (Scraping at the earth, not into it.)
			if (digging) pose.fore = 0.35 + 0.35 * Math.sin(tau * 24 + sd);
			else if (act === 'bury' && k < 0.45) pose.fore = 0.35;
			else if (act === 'bury') pose.fore = 0.4 + 0.25 * Math.max(0, Math.sin(tau * 13));
			else pose.fore = 0.3;
			const hole = l.hole ?? p;
			if (act === 'bury') {
				// From its mouth into the hole at 0.4; down as it is patted.
				pose.nut = k < 0.38 ? 1 : 3;
				pose.nutAt = [hole[0], hole[1] - 0.01 - 0.03 * smooth(0.45, 0.9, k), hole[2]];
			} else if (act === 'unearth') {
				pose.nut = k < 0.6 ? 0 : k < 0.86 ? 3 : 1;
				pose.nutAt = [hole[0], hole[1] - 0.04 + 0.05 * smooth(0.6, 0.78, k), hole[2]];
			}
		} else if (act === 'eat') {
			pose.rear = 1.2 * up;
			pose.paws = up;
			pose.pitch = (-0.2 + 0.07 * Math.sin(t * 17)) * up;
			pose.yaw = 0.15 * up * Math.sin(t * 0.7 + sd);
			pose.nut = 2;
			pose.nutSize = 1 - 0.55 * k;
			pose.crumbs = smooth(0.08, 0.15, k) * (1 - smooth(0.9, 0.97, k));
			pose.tail = [0.06 * up, -0.14 * up, 0.12 * up + 0.2 * fk];
		} else if (act === 'stuff') {
			// Sat on the feeder's tray at the seed: down into it for a pawful, then up on its haunches to stuff it in, paws
			// at its mouth, chewing, what it drops falling; over and over, its cheeks filling. Its tail up behind it.
			const c = ((tau + 0.4 * sd) % 1.7) / 1.7;
			const sat = smooth(0.18, 0.34, c) * (1 - smooth(0.84, 0.98, c));
			pose.rear = (0.08 + 1.08 * sat) * up;
			pose.crouch = 0.01 * (1 - sat) * up;
			pose.paws = sat * up;
			pose.pitch = (-0.68 + 0.48 * sat + 0.07 * sat * Math.sin(t * 17)) * up;
			pose.yaw = 0.12 * up * Math.sin(t * 0.8 + sd);
			pose.fore = (0.02 + 0.04 * Math.sin(t * 12)) * (1 - sat) * up;
			pose.cheeks = smooth(0.1, 0.85, k);
			pose.crumbs = sat * smooth(0.05, 0.12, k) * (1 - smooth(0.88, 0.95, k));
			pose.tail = [0.06 * up, -0.14 * up, 0.12 * up + 0.2 * fk];
		} else if (act === 'scold') {
			// Chattering in bursts, the tail flicked with each.
			const burst = (tau % 0.55) / 0.55;
			const on = burst < 0.6 ? Math.sin((burst / 0.6) * Math.PI) : 0;
			pose.rear = 0.3 * up;
			pose.pitch = 0.25 + 0.12 * on;
			pose.yaw = 0.2 * Math.sin(t * 0.9 + sd);
			pose.arch = 0.08 * on;
			pose.tail = [0.25 * on, -0.6 * on, 0.8 * on];
		} else if (act === 'slip') {
			// Scrambling against the slick underside of the metal baffle pan, losing grip before dropping back to the stone.
			const scram = smooth(0, 0.08, tau) * (1 - smooth(T - 0.08, T, tau));
			pose.fore = 0.35 * scram * Math.sin(tau * 26);
			pose.hind = -0.3 * scram * Math.sin(tau * 26 + 1.2);
			pose.arch = 0.14 * scram * Math.sin(tau * 20);
			pose.pitch = 0.28 * scram + 0.06 * scram * Math.sin(tau * 22);
			pose.tail = [-0.35 * scram + 0.15 * scram * Math.sin(tau * 24), -0.25 * scram, 0.25 * scram * Math.cos(tau * 24)];
		}
	}
	pose.root = frameAt(p, f, u);
	// Its tail clear of what is under it: raised at its root as far as it needs (a spring up from the ground swings it
	// down under it).
	if (l.kind === 'run' || l.kind === 'leap' || (l.kind === 'still' && l.where === 'ground')) {
		for (let k = 0; k < 14; k++) {
			const a = squirrelMats(pose).a;
			let dip = 0;
			for (const q of SOLES.tail) {
				const w = xform(a, q);
				dip = Math.max(dip, drawnGroundAt(w[0], w[2]) + 0.01 - w[1]);
			}
			if (dip <= 0) break;
			pose.tail[0] -= 0.12;
		}
	}
	// Running, it rides on its legs: whichever foot (or its belly, over a slab's edge) reaches lowest is on the ground,
	// and the body over it. Still on the ground, its hind feet and belly likewise (its fore paws dig).
	const still = l.kind === 'still' && l.where === 'ground';
	if ((l.kind === 'run' && l.ground) || still) {
		const m = squirrelMats(pose);
		let dip = 0;
		for (const [mat, pts] of still ? ([[m.hind, SOLES.hind], [m.body, SOLES.belly]] as const) : ([[m.fore, SOLES.fore], [m.hind, SOLES.hind], [m.body, SOLES.belly]] as const))
			for (const q of pts) {
				const w = xform(mat, q);
				dip = Math.max(dip, drawnGroundAt(w[0], w[2]) - w[1]);
			}
		if (dip > 0) pose.root = frameAt(add(p, [0, dip, 0]), f, u);
	}
	if (pose.crumbs > 0) {
		const paws = xform(squirrelMats(pose).fore, PAWS);
		pose.drop = Math.max(0.05, paws[1] - floorUnder(paws[0], paws[2]));
	}
	return pose;
}

/** Each part's matrix (built frame to world) for a pose. */
function squirrelMats(o: SqPose) {
	const root = mul(o.root, translate(0, -o.crouch, 0));
	// (Reared up, it sits a little higher on its haunches: its tail's root rests on the ground, not in it.)
	const body = chain(root, translate(0, 0.03 * Math.min(1, o.rear), 0), about(HIP, rotZ(o.rear)), about([0.07, 0.1, 0], rotZ(o.arch)));
	// (Crouched, the body goes down over its feet; they stay on what they stand on, the fore paws too unless reared.
	// While low/dipping down to forage or eat, forelegs counter-rotate against small body pitch so paws stay grounded;
	// only once reared upright do the forepaws tuck cleanly up to the mouth.)
	const upright = smooth(0.25, 0.95, o.rear);
	const hind = chain(o.root, about(HIP, rotZ(o.hind)));
	const fore = chain(body, translate(0, o.crouch * (1 - Math.min(1, o.rear)), 0), about(SHOULDER, rotZ(o.fore - o.rear * (1 - upright) + o.paws * upright * 1.12)));
	// (Its cheeks stuffed: the head fuller across, about its cheeks.)
	const head = chain(body, about(NECK, chain(rotY(o.yaw), rotZ(o.pitch - 0.85 * o.rear))), about(CHEEK, scale(1, 1 + 0.06 * o.cheeks, 1 + 0.3 * o.cheeks)));
	// (The tail stays up its back as the body rears.)
	const a = chain(body, about(TAIL[0], chain(rotZ(-o.rear * 0.9 + o.tail[0]), rotAxis([1, 0, 0], o.sway))));
	const b = chain(a, about(TAIL[1], rotZ(o.tail[1])));
	const c = chain(b, about(TAIL[2], rotZ(o.tail[2])));
	return { body, hind, fore, head, a, b, c };
}

const ZERO = new Float32Array(16);
/** Sets the squirrel's bones in `bones` for second `t` on `legs`: zero (nothing drawn) while it is away. */
export function squirrelBones(bones: M4[], legs: readonly SqLeg[] | undefined, t: number) {
	const o = squirrelPose(legs ?? [], t);
	const ids = [BONE.sqBody, BONE.sqHead, BONE.sqTailA, BONE.sqTailB, BONE.sqTailC, BONE.sqFore, BONE.sqHind, BONE.sqNut, BONE.sqCrumbs];
	if (!o.on) {
		for (const b of ids) bones[b] = ZERO;
		return;
	}
	const m = squirrelMats(o);
	bones[BONE.sqBody] = m.body;
	bones[BONE.sqHead] = m.head;
	bones[BONE.sqTailA] = m.a;
	bones[BONE.sqTailB] = m.b;
	bones[BONE.sqTailC] = m.c;
	bones[BONE.sqFore] = m.fore;
	bones[BONE.sqHind] = m.hind;
	const rot = (q: V3, s = 1) => {
		const r = new Float32Array(o.root);
		r[12] = q[0];
		r[13] = q[1];
		r[14] = q[2];
		return mul(r, scale(s));
	};
	bones[BONE.sqNut] =
		o.nut === 1 ? rot(xform(m.head, MOUTH), 0.9) : o.nut === 2 ? rot(xform(m.fore, PAWS), o.nutSize) : o.nut === 3 ? rot(o.nutAt) : ZERO;
	if (o.crumbs > 0) {
		const at = xform(m.fore, PAWS);
		const ph = ((t * 1.1) % (1 / 3)) * o.drop;
		bones[BONE.sqCrumbs] = chain(translate(at[0], at[1] - 0.02 - ph, at[2]), scale(o.crumbs, o.drop, o.crumbs));
	} else bones[BONE.sqCrumbs] = ZERO;
}

/** Where its eyes are at `t` (for a look at it: the fox's, a still's `follow`), or null while it is away. */
export function squirrelEye(legs: readonly SqLeg[], t: number): V3 | null {
	const o = squirrelPose(legs, t);
	return o.on ? xform(squirrelMats(o).head, SQ_EYE) : null;
}

/**
 * The squirrel's visits for the collide check's rehearsal (scripts/hero-collide-check.ts): each asked for at second 1,
 * from a fresh Sim; the raid's with the feeder built and its tray full (`feeder`).
 */
export const SQ_REHEARSAL: readonly { name: string; kind: SqVisit; secs: number; feeder?: true; baffle?: true }[] = [
	{ name: 'squirrel bury', kind: 'bury', secs: 45 },
	{ name: 'squirrel rail', kind: 'rail', secs: 50 },
	{ name: 'squirrel dig', kind: 'dig', secs: 45 },
	{ name: 'squirrel raid', kind: 'raid', secs: 45, feeder: true },
	{ name: 'squirrel baffle', kind: 'raid', secs: 45, feeder: true, baffle: true },
];

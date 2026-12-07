/**
 * The robot's works: things it builds for the place, one project after another (`PROJECTS`), each through the same
 * beats. It chooses (goes over to the place, and thinks); it gathers what is not laid out yet, one part at a time,
 * from the heap (world.ts `WORKS.heap`), rummaging and carrying the part back (a long part in both hands, crosswise; a
 * small one in the hand that took it), and lays each out at the place, where it stays between trips; it builds
 * (the post planted and tapped home, the tray set on it and bolted, the seeds poured); and then the place is used:
 * the birds come to the feeder (`stepWorks`).
 *
 * Plain data on the Sim (`Works`, `Sim.works`), so the opening's record holds it and each visit plays the same. A
 * beat is begun from `Robot.life` (`worksBeat`) only when the day has room for it before the fire story's
 * gathering, and some seconds after the last, so the robot's other doings go on between beats. A part is never left
 * in its hands: called away while it carries one, it first takes it to its place and lays it down (`worksCarry`).
 *
 * Each part is drawn on its own bone (world.ts `worksMesh`), placed here (`worksBones`). In the robot's hands it
 * follows the hands as posed (`Robot.update` calls `worksHeld`); the hands are sent to its grips (`worksArms`, from
 * `Robot.makePose`). What it is being moved to (a tray onto the post) is the act's script; the part, held, is where
 * the hand is, and at the moment it is let go it is where the script put it.
 */
import { Math } from './dmath';
import type { Robot, Sim } from './behave';
import { bodySolids, toLocal } from './body';
import { type M4, type V3, clamp, cross, dot, lerp3, mulS, norm, rotX, rotY, rotZ, scale, smooth, sub, translate, xform, chain } from './math';
import { headingOf, pathLength, turnTo } from './nav';
import { ARM_REACH, type Stand, TOES, TURNED, ahead, assertTurned, deriveLaySlots, deriveStand, turned } from './place';
import { isSqAsk } from './squirrel';
import { POLE, type Reach, type RobotPose, elbowAt, robotBody, robotBones } from './rig';
import { type VisitNo, birdAbout, robotVisitFlight } from './birds';
import { BONE, FLOOR, SOLIDS, WORKS, WORKS_ROOF_SOLID, drawnGroundAt, heapDepth, heightAt } from './world';

type Run<T = void> = Generator<void, T, void>;
const F = WORKS.feeder;
const H = WORKS.heap;
/** The post's top: where the tray sits. */
const TOP = FLOOR + F.len;
const SP = WORKS.spinner;
/** The ground at the spinner's foot (in the grass, off the stone), and its mast's top, where the vane sits. */
const SP_FOOT = drawnGroundAt(SP.x, SP.z);
const SP_TOP = SP_FOOT + SP.len;
const B = WORKS.baffle;
/** The squirrel baffle's crown and bottom rim height on the feeder post (above the ground). */
const BAFFLE_Y = FLOOR + B.y;
const BAFFLE_RIM = BAFFLE_Y - B.h;
const RF = WORKS.roof;
/** The nest roof's post top: where its cantilever bracket and awning sit. */
const RF_TOP = FLOOR + RF.len;

/**
 * The bird feeder as it stands when built, for whoever comes to it (the squirrel's raid, the birds): the post's
 * foot and radius, its top, the platform (half sizes and its top), `hang`, under the platform's edge on the
 * eye's side, where something hanging off it holds on, and the squirrel baffle's rim, crown and radius once clamped.
 */
export const FEEDER = {
	x: F.x,
	z: F.z,
	postR: F.r,
	top: TOP,
	platform: { hx: F.tray.hx, hz: F.tray.hz, y: TOP + F.tray.t },
	hang: [F.x + 0.05, TOP - 0.01, F.z + F.tray.hz] as V3,
	baffleY: BAFFLE_Y,
	baffleRim: BAFFLE_RIM,
	baffleR: B.r,
} as const;

export type { Stand };
const PLACE_SOLIDS = [...bodySolids(SOLIDS), WORKS_ROOF_SOLID];
/**
 * Where the robot stands at the works, derived from each work site's geometry and the shared placement constraints
 * (`place.ts`: `TURNED`, `hidesFire`, solid clearance, `BOW_SPEC`, `BACK_SPEC`) once at module load (< 1 ms):
 * - `build` / `lay`: at the bird feeder, right hand at the post (`ARM_REACH.ideal`, `ARM_REACH.right`) and `lay` turned
 *   +25 deg clear of bowing into the feeder;
 * - `heap`: behind the scrap heap facing it square to the eye;
 * - `plant` / `plantLay`: at the wind spinner in the grass, same reach as the feeder;
 * - `roofBuild` / `roofLay`: at the nest roof post, derived out of the fire's mirror image and clear of stove/lumps;
 * - `roofFit`: square to the awning's near edge to lift and seat it in both hands.
 */
const BUILD = deriveStand({ name: 'build', site: [F.x, F.z], dist: [ARM_REACH.min, ARM_REACH.max], right: ARM_REACH.right, turn: [-20, 10], preferTurn: -20, preferDist: ARM_REACH.ideal, layTurn: 25 }, PLACE_SOLIDS);
const PLANT = deriveStand({ name: 'plant', site: [SP.x, SP.z], dist: [ARM_REACH.min, ARM_REACH.max], right: ARM_REACH.right, turn: [-20, 10], preferTurn: -20, preferDist: ARM_REACH.ideal, layTurn: 25 }, PLACE_SOLIDS);
const HEAP_STAND = deriveStand({ name: 'heap', site: [H.x, H.z], dist: 0.6 * Math.SQRT2, right: 0, turn: 0 }, PLACE_SOLIDS);
const ROOF_BUILD = deriveStand({ name: 'roofBuild', site: [RF.x, RF.z], dist: [0.68, 0.72], right: [0.24, 0.3], turn: [-20, 15], preferTurn: 5, preferDist: 0.717, preferRight: 0.243, layTurn: 25 }, PLACE_SOLIDS);
const ROOF_FIT = deriveStand(
	{
		name: 'roofFit',
		site: [RF.x + 0.26 * Math.cos(RF.yaw) + 0.22 * Math.sin(RF.yaw), RF.z - 0.26 * Math.sin(RF.yaw) + 0.22 * Math.cos(RF.yaw)],
		dist: [0.42, 0.5],
		right: 0,
		turn: [-10, 20],
		preferTurn: 10,
		preferDist: 0.44,
	},
	PLACE_SOLIDS,
);
export const STANDS = {
	build: BUILD,
	lay: { x: BUILD.x, z: BUILD.z, face: turned(25) },
	heap: HEAP_STAND,
	plant: PLANT,
	plantLay: { x: PLANT.x, z: PLANT.z, face: turned(25) },
	roofBuild: ROOF_BUILD,
	roofFit: ROOF_FIT,
	roofLay: { x: ROOF_BUILD.x, z: ROOF_BUILD.z, face: turned(25) },
} as const;
// (A stand moved off `TURNED` would play its acts at a facing nothing checks: refused at load.)
for (const [name, s] of Object.entries(STANDS)) assertTurned(name, s, 'projects.ts');

/** A frame from its x and y axes (made square to y) and its origin. */
function frame(x: V3, y: V3, p: V3): M4 {
	const yy = norm(y);
	const xx = norm(sub(x, mulS(yy, dot(x, yy))));
	const zz = cross(xx, yy);
	return Float32Array.of(xx[0], xx[1], xx[2], 0, yy[0], yy[1], yy[2], 0, zz[0], zz[1], zz[2], 0, p[0], p[1], p[2], 1);
}
const axisOf = (m: M4, k: number): V3 => [m[4 * k], m[4 * k + 1], m[4 * k + 2]];
const posOf = (m: M4): V3 => [m[12], m[13], m[14]];
/** Part way from one frame to another (its axes and its origin in straight lines, made square again). */
function between(a: M4, b: M4, k: number): M4 {
	if (k <= 0) return a;
	if (k >= 1) return b;
	return frame(lerp3(axisOf(a, 0), axisOf(b, 0), k), lerp3(axisOf(a, 1), axisOf(b, 1), k), lerp3(posOf(a), posOf(b), k));
}
/** `m` moved so that its point `grip` (its own frame) is at `at`. */
function gripAt(m: M4, grip: V3, at: V3): M4 {
	const d = sub(at, xform(m, grip));
	const out = Float32Array.from(m);
	out[12] += d[0];
	out[13] += d[1];
	out[14] += d[2];
	return out;
}
/** Lying along heading `h`, its own y axis that way (its foot at `p`). */
const lying = (p: V3, h: number): M4 => chain(translate(p[0], p[1], p[2]), rotY(h), rotZ(-Math.PI / 2));
const upright = (p: V3, h: number, tip = 0): M4 => chain(translate(p[0], p[1], p[2]), rotY(h), rotZ(tip));

/**
 * The parts, every project's, in order. `hands`: 2, held crosswise in both (its own y axis from the left hand to the
 * right; `grips` the two places on it); 1, in one hand (`grips[0]` where the hand is on it). `from`: where it is at
 * first (the heap, or laid out at the place already: the opening shows the first project begun). `lay`: where it is
 * laid out at the place, from the stand `at`. `fit`: where it is, built.
 */
/**
 * A part: its bone, its project, how many hands carry it (a long one, `len` long, in both), where the hands hold it, where
 * it begins (`from`: on the heap if `onHeap`, fetched from there), where it is laid out (`lay`, from the stand `at`),
 * and where it is fitted (`fit`, from the stand `fitAt`).
 */
type Part = { name: string; bone: number; project: number; hands: 1 | 2; len: number; grips: readonly V3[]; from: M4; onHeap: boolean; lay: M4; at: keyof typeof STANDS; fitAt: keyof typeof STANDS; fit: M4 };
const heapY = heightAt(H.x, H.z);
const onGround = (p: V3, up: number): V3 => [p[0], drawnGroundAt(p[0], p[2]) + up, p[2]];
/** Highest drawn ground under a round part of radius `r` at `p`, plus a hairline so no rim ball clips a stone's relief. */
function onRimGround(p: V3, r: number): V3 {
	let y = drawnGroundAt(p[0], p[2]);
	for (let i = 0; i < 12; i++) {
		const a = (i * Math.PI) / 6;
		y = Math.max(y, drawnGroundAt(p[0] + r * Math.cos(a), p[2] + r * Math.sin(a)));
	}
	return [p[0], y + 0.004, p[2]];
}
/** Where the heap sits from its stand (`STANDS.heap`), flat. */
const HEAP_D = Math.hypot(H.x - STANDS.heap.x, H.z - STANDS.heap.z);
/** On the ground just off the heap's near side, toward its stand, `right` of the stand's line to it. */
const heapSide = (right: number): V3 => ahead(STANDS.heap, HEAP_D - H.r - 0.04, right, 0);
/** A long part lying in the grass from its foot at `p` (its height not read), `len` long and `r` round, turned `h`: as high as the ground is highest under it. */
function onGrass(p: V3, h: number, len: number, r: number): M4 {
	const flat0 = lying([p[0], 0, p[2]], h);
	let y = -Infinity;
	for (let s = 0; s <= len + 1e-9; s += len / 8) {
		const q = xform(flat0, [0, s, 0]);
		y = Math.max(y, drawnGroundAt(q[0], q[2]));
	}
	return lying([p[0], y + r, p[2]], h);
}
/**
 * The vane set down as it stands, a cup pointing along heading `h` (laid out: to the right of the robot that takes it up
 * there, as it carries it (`carried`), so that it turns not at all as it is laid down or taken up).
 */
const flat = (p: V3, h: number): M4 => chain(translate(p[0], p[1], p[2]), rotY(h));
const VANE_UP = SP.vane.cup + 0.005;
/** The vane as balls in its own frame (`worksBalls`): its hub, and its three cups on their arms. */
const VANE_BALLS: readonly { p: V3; r: number }[] = [
	{ p: [0, 0, 0], r: 0.035 },
	...[0, 1, 2].map((i) => ({ p: [SP.vane.r * Math.cos((i * 2 * Math.PI) / 3), 0, -SP.vane.r * Math.sin((i * 2 * Math.PI) / 3)] as V3, r: SP.vane.cup * 0.8 })),
];
/** The baffle pan as balls in its own frame (`worksBalls`): six round its rolled rim, its crown, and its clamp collar. */
const BAFFLE_BALLS: readonly { p: V3; r: number }[] = [
	{ p: [0, B.h - 0.018, 0], r: 0.022 },
	{ p: [0, 0.032, 0], r: F.r + 0.014 },
	...[0, 1, 2, 3, 4, 5].map((i) => ({ p: [(B.r - 0.015) * Math.cos((i * Math.PI) / 3), 0.018, -(B.r - 0.015) * Math.sin((i * Math.PI) / 3)] as V3, r: 0.018 })),
];
/** A part at `p` (its x and z) turned to `h`, let down onto the scrap heap until `balls` rest on it (world.ts `heapDepth`). */
function onHeapTop(p: V3, h: number, balls: readonly { p: V3; r: number }[] = VANE_BALLS): M4 {
	for (let y = heapY; y < heapY + 1; y += 0.002) {
		const m = flat([p[0], y, p[2]], h);
		if (balls.every((b) => heapDepth(xform(m, b.p), b.r) < -0.002)) return m;
	}
	throw new Error(`projects.ts: part finds no rest on the heap at (${p[0].toFixed(2)}, ${p[2].toFixed(2)})`);
}
/** The nest roof's bracket as balls in its own frame (`worksBalls`): collar, rafter arm and diagonal gusset. */
const BRACE_BALLS: readonly { p: V3; r: number }[] = (() => {
	const b = RF.brace;
	const tipY = b.len * Math.tan(RF.pitch) - 0.014;
	const out: { p: V3; r: number }[] = [{ p: [0, -0.008, 0], r: RF.r + 0.016 }];
	for (let t = 0.2; t <= 1.001; t += 0.2) out.push({ p: [t * b.len, -0.012 + (tipY + 0.012) * t, 0], r: 0.016 });
	for (let t = 0; t <= 0.85; t += 0.21) out.push({ p: [t * b.len, -b.drop + (tipY + b.drop) * t, 0], r: 0.014 });
	return out;
})();
/** The nest roof's awning sheet as balls in its own frame (`worksBalls`): a grid over its pitched sheet. */
const SHEET_BALLS: readonly { p: V3; r: number }[] = (() => {
	const s = RF.sheet;
	const out: { p: V3; r: number }[] = [];
	for (let ix = 0; ix < 5; ix++)
		for (let iz = 0; iz < 3; iz++)
			out.push({ p: [s.x0 + 0.06 + (ix / 4) * (s.x1 - s.x0 - 0.12), s.t / 2, s.z0 + 0.06 + (iz / 2) * (s.z1 - s.z0 - 0.12)], r: s.t / 2 });
	return out;
})();
/** A flat sheet lying on the ground at `p` turned `h`, high enough to clear the grass/ground under every ball. */
function sheetOnGround(p: V3, h: number): M4 {
	const flat0 = flat([p[0], 0, p[2]], h);
	let y = -Infinity;
	for (const b of SHEET_BALLS) {
		const q = xform(flat0, b.p);
		y = Math.max(y, drawnGroundAt(q[0], q[2]) + b.r - b.p[1] + 0.004);
	}
	return flat([p[0], y, p[2]], h);
}
/** The awning sheet resting on the heap's crown at `p` turned `h`, raised until every ball clears both heap and ground. */
function sheetOnHeap(p: V3, h: number): M4 {
	const base = drawnGroundAt(p[0], p[2]) + 0.04;
	for (let y = base; y < base + 1.0; y += 0.004) {
		const m = chain(translate(p[0], y, p[2]), rotY(h), rotX(0.14));
		if (SHEET_BALLS.every((b) => { const w = xform(m, b.p); return w[1] - b.r >= drawnGroundAt(w[0], w[2]) + 0.004 && heapDepth(w, b.r) < -0.004; })) return m;
	}
	return sheetOnGround(p, h);
}
/** The bracket at `p` (x, z) turned `h`, let down onto the heap or grass until every ball clears both. */
function braceAtRest(p: V3, h: number): M4 {
	const base = drawnGroundAt(p[0], p[2]) + RF.brace.drop + 0.016;
	for (let y = base; y < base + 0.6; y += 0.004) {
		const m = flat([p[0], y, p[2]], h);
		if (BRACE_BALLS.every((b) => { const w = xform(m, b.p); return w[1] - b.r >= drawnGroundAt(w[0], w[2]) + 0.001 && heapDepth(w, b.r) < -0.002; })) return m;
	}
	return flat([p[0], base, p[2]], h);
}
/** Constraint-derived lay slots before each project's lay stand (clear of solids, toes and sibling parts). */
const FEEDER_LAY = deriveLaySlots(
	STANDS.lay,
	[
		{ name: 'post', fwd: TOES + F.r, right: 0.57, r: F.r, len: F.len },
		{ name: 'tray', fwd: 0.75, right: 0.55, r: Math.hypot(F.tray.hx, F.tray.hz) },
		{ name: 'tin', fwd: 0.45, right: 0.1, r: F.tin.r, minFwd: 0.45 },
	] as const,
	PLACE_SOLIDS,
	FLOOR,
);
const SPINNER_LAY = deriveLaySlots(
	STANDS.plantLay,
	[
		{ name: 'mast', fwd: TOES + SP.r, right: 0.57, r: SP.r, len: SP.len },
		// (The vane's hub lies beside the mast's right half, its three arms straddling clear of it.)
		{ name: 'vane', fwd: 0.45, right: 0.45, r: 0.04, minFwd: 0.45 },
	] as const,
	PLACE_SOLIDS,
	0,
);
const BAFFLE_LAY = deriveLaySlots(STANDS.lay, [{ name: 'baffle', fwd: 0.6, right: 0.72, r: B.r }] as const, PLACE_SOLIDS, 0);
const ROOF_LAY = deriveLaySlots(
	STANDS.roofLay,
	[
		{ name: 'roofPost', fwd: TOES + RF.foot, right: -0.22, r: RF.foot, len: RF.len },
		// (The bracket collar sits clear behind the post; the flat sheet lies further past both.)
		{ name: 'roofBrace', fwd: 0.58, right: -0.32, r: 0.04 },
		{ name: 'roofSheet', fwd: 0.72, right: -0.58, r: 0.14 },
	] as const,
	PLACE_SOLIDS,
	FLOOR,
);
export const PARTS: readonly Part[] = [
	{
		name: 'post',
		bone: BONE.feederPost,
		project: 0,
		hands: 2,
		len: F.len,
		grips: [[0, 0.08, 0], [0, F.len - 0.08, 0]],
		// (Fetched from the heap before the page opens and laid out with the others, crosswise before its feet, its foot to
		// the left hand, as it is carried: lifted without a turn. Clear of its toes, TOES; to its right, where the terminal
		// does not hide it.)
		from: lying(ahead(STANDS.lay, FEEDER_LAY.post.fwd, FEEDER_LAY.post.right - F.len / 2, FLOOR + F.r), STANDS.lay.face - Math.PI / 2),
		onHeap: false,
		lay: lying(ahead(STANDS.lay, FEEDER_LAY.post.fwd, FEEDER_LAY.post.right - F.len / 2, FLOOR + F.r), STANDS.lay.face - Math.PI / 2),
		at: 'lay',
		fitAt: 'build',
		fit: upright([F.x, FLOOR, F.z], 0),
	},
	{
		name: 'tray',
		bone: BONE.feederTray,
		project: 0,
		hands: 1,
		len: 0,
		grips: [[0, -0.068, 0]],
		// (Out past the post laid down, its long side to it: in the bowed right hand's reach, clear of where the post is
		// planted.)
		from: upright(FEEDER_LAY.tray.pos, STANDS.lay.face + Math.PI / 2),
		onHeap: false,
		lay: upright(FEEDER_LAY.tray.pos, STANDS.lay.face + Math.PI / 2),
		at: 'lay',
		fitAt: 'build',
		fit: upright([F.x, TOP, F.z], 0),
	},
	{
		name: 'tin',
		bone: BONE.feederTin,
		project: 0,
		hands: 1,
		len: 0,
		grips: [[0, F.tin.h + 0.035, 0]],
		// (By the post's foot, nearer its middle, still the right hand's.)
		from: upright(FEEDER_LAY.tin.pos, 0.6),
		onHeap: false,
		lay: upright(FEEDER_LAY.tin.pos, 0.6),
		at: 'lay',
		fitAt: 'build',
		fit: upright([F.x - 0.1, TOP + F.tray.t, F.z - 0.045], 0.4),
	},
	{
		name: 'mast',
		bone: BONE.spinMast,
		project: 1,
		hands: 2,
		len: SP.len,
		grips: [[0, 0.08, 0], [0, SP.len - 0.08, 0]],
		// (On the ground by the heap's near side, crosswise to the robot rummaging there; laid out crosswise before its feet at the plant
		// stand, its middle off to its right, clear of where it is stood up.)
		from: onGrass(heapSide(-SP.len / 2), STANDS.heap.face - Math.PI / 2, SP.len, SP.r),
		onHeap: true,
		lay: onGrass(ahead(STANDS.plantLay, SPINNER_LAY.mast.fwd, SPINNER_LAY.mast.right - SP.len / 2, 0), STANDS.plantLay.face - Math.PI / 2, SP.len, SP.r),
		at: 'plantLay',
		fitAt: 'plant',
		fit: upright([SP.x, SP_FOOT, SP.z], 0),
	},
	{
		name: 'vane',
		bone: BONE.spinVane,
		project: 1,
		hands: 1,
		len: 0,
		// (By the top of its hub, the cups below the wrist and clear of the arm above it.)
		grips: [[0, 0.035, 0]],
		// (Sat on the heap's near slope, out of the way of the squirrel foraging on the ground about it, its cups turned
		// off the wheel stood on edge behind it; laid out past the mast's foot, to its right.)
		from: onHeapTop(ahead(STANDS.heap, HEAP_D - 0.14, 0, 0), STANDS.heap.face - Math.PI / 2 + Math.PI / 3),
		onHeap: true,
		lay: flat(onGround(SPINNER_LAY.vane.pos, VANE_UP), STANDS.plantLay.face - Math.PI / 2),
		at: 'plantLay',
		fitAt: 'plant',
		fit: upright([SP.x, SP_TOP + 0.03, SP.z], 0),
	},
	{
		name: 'baffle',
		bone: BONE.bafflePan,
		project: 2,
		hands: 1,
		len: 0,
		// (By its crown, the inverted dome hanging below the wrist and clear of the forearm.)
		grips: [[0, B.h + 0.025, 0]],
		// (Sat on the heap's near-right slope, clear of the vane and the mast; laid out by `lay` where the feeder tray
		// once rested before it was mounted; clamped round the feeder post with its bolt lug toward `build`.)
		from: onHeapTop(ahead(STANDS.heap, HEAP_D - 0.14, 0.24, 0), STANDS.heap.face, BAFFLE_BALLS),
		onHeap: true,
		lay: upright(onRimGround(BAFFLE_LAY.baffle.pos, B.r), STANDS.lay.face + Math.PI / 2),
		at: 'lay',
		fitAt: 'build',
		fit: upright([F.x, BAFFLE_RIM, F.z], headingOf(STANDS.build.x - F.x, STANDS.build.z - F.z)),
	},
	{
		name: 'roofPost',
		bone: BONE.roofPost,
		project: 3,
		hands: 2,
		len: RF.len,
		grips: [[0, 0.16, 0], [0, RF.len - 0.16, 0]],
		// (On the grass at the heap's near edge, clear of the spinner's mast and the robot's stride; laid out crosswise before its feet at roofLay.)
		from: onGrass(ahead(STANDS.heap, HEAP_D - H.r - 0.095, 0.08 - RF.len / 2, 0), STANDS.heap.face - Math.PI / 2, RF.len, RF.foot),
		onHeap: true,
		lay: lying(ahead(STANDS.roofLay, ROOF_LAY.roofPost.fwd, ROOF_LAY.roofPost.right - RF.len / 2, FLOOR + RF.foot), STANDS.roofLay.face - Math.PI / 2),
		at: 'roofLay',
		fitAt: 'roofBuild',
		fit: upright([RF.x, FLOOR, RF.z], 0),
	},
	{
		name: 'roofBrace',
		bone: BONE.roofBrace,
		project: 3,
		hands: 1,
		len: 0,
		grips: [[0, 0.012, 0]],
		// (Resting on the heap's far-right slope clear of the vane and baffle; laid out beside the post at roofLay.)
		from: braceAtRest(ahead(STANDS.heap, HEAP_D - 0.16, 0.34, 0), STANDS.heap.face + 0.2),
		onHeap: true,
		lay: braceAtRest(ROOF_LAY.roofBrace.pos, STANDS.roofLay.face + 0.3),
		at: 'roofLay',
		fitAt: 'roofBuild',
		fit: upright([RF.x, RF_TOP, RF.z], RF.yaw),
	},
	{
		name: 'roofSheet',
		bone: BONE.roofSheet,
		project: 3,
		hands: 2,
		len: 0,
		// (Both hands on the near edge, spaced 0.48 m apart: carried upright in front of the chest and pitched onto the post and bracket.)
		grips: [[0.16, 0.014, 0.18], [0.64, 0.014, 0.18]],
		// (Resting high on the heap's crown clear of the robot's feet and the foraging squirrel; laid flat past the post at roofLay.)
		from: sheetOnHeap(ahead(STANDS.heap, 0.8, -0.4, 0), STANDS.heap.face - Math.PI / 2),
		onHeap: true,
		lay: sheetOnGround(ROOF_LAY.roofSheet.pos, STANDS.roofLay.face - Math.PI / 2),
		at: 'roofLay',
		fitAt: 'roofFit',
		fit: chain(translate(RF.x, RF_TOP, RF.z), rotY(RF.yaw), rotZ(RF.pitch)),
	},
];
const POST = 0;
const TRAY = 1;
const TIN = 2;
const MAST = 3;
const VANE = 4;
const PAN = 5;
const ROOF_POST = 6;
const ROOF_BRACE = 7;
const ROOF_SHEET = 8;
/** The spinner's, squirrel baffle's, and nest roof's project indices. */
const SPINNER = 1;
const BAFFLE = 2;
const ROOF = 3;
/** Where the seeds lie on the tray, and the tin as it pours them (over the tray, tipped toward them). */
const SEEDS: V3 = [F.x + 0.03, TOP + F.tray.t, F.z + 0.02];
const POUR = upright([F.x - 0.02, TOP + 0.13, F.z + 0.04], 0, -1.9);

/**
 * The beats a project is built in. `choose`: over to its place, a think, and a nod (the feeder's: straight on to stand
 * its post up instead, if the morning has room); `fetch`: its part on the heap fetched (`onHeap`)
 * and laid out at its place; `assemble`: its parts fitted, as many as the morning has room for; `fill`: the feeder's
 * seeds poured.
 */
type BeatName = 'choose' | 'fetch' | 'assemble' | 'fill';
/**
 * Each project, and the beats it is built in, in order. The feeder's parts were fetched from the heap and laid out
 * before the page opens (the opening shows it begun): chosen, and the post stood up, the first morning; the tray set
 * on it and the seeds poured on the next dry one. Each beat fits in a morning (the stretch from dawn to the fire
 * story's gathering, 31 s to spare; the first, from the page's opening, 18 s); on most visits the second morning is
 * rained off, so the feeder stands with seed on it about two and a half minutes in, on the third.
 */
export const PROJECTS: readonly { name: string; beats: readonly BeatName[]; stand: keyof typeof STANDS; site: V3; own?: string }[] = [
	{ name: 'feeder', beats: ['choose', 'assemble', 'fill'], stand: 'lay', site: [F.x, TOP, F.z] },
	// The wind spinner: its place chosen, its mast and its vane fetched from the heap a morning each, and stood up.
	{ name: 'spinner', beats: ['choose', 'fetch', 'fetch', 'assemble'], stand: 'plantLay', site: [SP.x, SP_TOP, SP.z] },
	// The squirrel baffle: an old pan fetched from the heap and clamped round the feeder post to foil raiding squirrels.
	{ name: 'baffle', beats: ['choose', 'fetch', 'assemble'], stand: 'lay', site: [F.x, BAFFLE_Y, F.z], own: 'works-feeder' },
	// The nest roof: its place beside the fox's nest chosen, its post, cantilever bracket and awning sheet fetched from the heap and fitted.
	{ name: 'roof', beats: ['choose', 'fetch', 'fetch', 'fetch', 'assemble'], stand: 'roofLay', site: [RF.x, RF_TOP, RF.z] },
];

/** Where each part is: on the heap (or wherever it began), in the robot's hands, laid out at the place, fitted. */
export const AT = { start: 0, held: 1, laid: 2, fitted: 3 } as const;
/**
 * The works' state, on the Sim. `at`: each part's place (`AT`); `lift`: where the part in its hands was lifted from (`AT.start` or `AT.laid`). `held`: the part in the robot's hands, or -1, and
 * where it is drawn (from the hands as posed, `worksHeld`). `project`, `beat`: the next beat. `next`: the second the
 * next beat may begin from. `busy`: a beat is under way (no scene or spell starts then, `Sim.direct`). `fill`: how
 * full the tray is of seeds. `done`: when each project was finished (Infinity before). `asked`: a beat asked for at a
 * second (scripts' `--scene build@second`), begun at the first moment it may whatever the wait. `birdNext`: the
 * second from which each bird may next come down to the feeder; `feeding`: until when each is down at it; `no`: why
 * each did not at its last try (`FeedNo`; null before the feeder is ready), for scripts/hero-bird-check.ts.
 */
export type Works = { at: number[]; lift: number; held: number; hand: number; place: M4 | null; project: number; beat: number; next: number; busy: boolean; fill: number; done: number[]; asked: number; birdNext: number[]; feeding: number[]; no: (FeedNo | null)[]; vane: { spin: number; v: number; t: number } };
export function newWorks(): Works {
	return { at: PARTS.map(() => AT.start), lift: AT.start, held: -1, hand: 1, place: null, project: 0, beat: 0, next: 0, busy: false, fill: 0, done: PROJECTS.map(() => Infinity), asked: Infinity, birdNext: [0, 0], feeding: [-Infinity, -Infinity], no: [null, null], vane: { spin: 0, v: 0, t: 0 } };
}
/** Whether the feeder stands built (its post and tray fitted), for whatever comes to it (the birds, squirrel.ts's raid). */
export function feederStands(sim: { works: Works }): boolean {
	const w = sim.works;
	return w.at[POST] === AT.fitted && w.at[TRAY] === AT.fitted;
}
/** Whether the squirrel baffle is clamped round the feeder post (`squirrel.ts`: a raid hits the slick dome and slips off). */
export function baffleStands(sim: { works: Works }): boolean {
	return sim.works.at[PAN] === AT.fitted;
}
/** Whether the nest roof stands built (its post and awning sheet fitted), sheltering the fox's nest from rain and wind. */
export function roofStands(sim: { works: Works }): boolean {
	const w = sim.works;
	return w.at[ROOF_POST] === AT.fitted && w.at[ROOF_SHEET] === AT.fitted;
}
const placeOf = (w: Works, k: number): M4 => {
	const p = PARTS[k];
	const a = w.at[k];
	return a === AT.held && w.held === k && w.place ? w.place : a === AT.laid ? p.lay : a === AT.fitted ? (k === VANE ? chain(p.fit, rotY(w.vane.spin)) : p.fit) : p.from;
};

// ---------------------------------------------------------------- the acts

/**
 * The works' acts (behave.ts `ROBOT_ACTS`, and the cases `worksArms` poses): how long each is played. `rummage`:
 * both hands into the heap; `pickUp`, `layDown`: a part off the ground or the heap into the hands, and down again;
 * `plant`: the post stood up on its foot; `tap`: three taps of the fist on what it has fitted; `setOn`: the tray up
 * onto the post's top; `bolt`: a twist under the tray where it meets the post; `fill`: the seeds poured from the tin
 * and the tin set down on the tray. Each played only at the stands (`STANDS`), at `TURNED`.
 */
export const WORKS_ACTS = {
	rummage: { dur: 2.4, hands: 'both', turned: TURNED },
	pickUp: { dur: 1.5, hands: 'both', turned: TURNED },
	layDown: { dur: 1.4, hands: 'both', turned: TURNED },
	plant: { dur: 2.8, hands: 'both', turned: TURNED },
	tap: { dur: 2.4, hands: 'right', turned: TURNED },
	setOn: { dur: 2.4, hands: 'lead', turned: TURNED },
	bolt: { dur: 1.5, hands: 'right', turned: TURNED },
	fill: { dur: 3.6, hands: 'lead', turned: TURNED },
} as const satisfies Record<string, { dur: number; hands: 'lead' | 'right' | 'both' | 'none'; turned: readonly [number, number] }>;
export type WorksAct = keyof typeof WORKS_ACTS;
/** What `--scene` asks of the works (behave.ts `askedScenes`): `build@second`, the next beat at the first moment it may. */
export const WORKS_ASK = 'build';
export type WorksAsk = typeof WORKS_ASK;
const isWorksAct = (a: string): a is WorksAct => a in WORKS_ACTS;

/** How a held part is carried, in the body's frame: a rod crosswise before it in both hands, a sheet upright before its chest in both hands, a small part out at the hand's side. */
function carried(k: number, body: M4, side: number): M4 {
	const p = PARTS[k];
	if (p.hands === 2 && p.len > 0) return chain(body, translate(0.4, 0.36, -p.len / 2), rotX(Math.PI / 2));
	if (p.hands === 2) {
		// Flat roof sheet carried upright in front of the hands, tilted forward at the top to stay clear of the head.
		const mid = lerp3(p.grips[0], p.grips[1], 0.5);
		const orient = chain(rotY(-Math.PI / 2), rotX(Math.PI / 2 - 0.34));
		return chain(body, gripAt(orient, mid, [0.48, 0.32, 0]));
	}
	const hand: V3 = k === TRAY ? [0.44, 0.38, side * 0.33] : k === PAN ? [0.38, 0.38, side * 0.4] : [0.36, 0.34, side * 0.44];
	// (The vane with one cup straight out from its side; the roof bracket angled out-and-forward clear of the barrel.)
	const yaw = k === VANE ? -side * (Math.PI / 2) : k === ROOF_BRACE ? -side * 0.35 : 0;
	return chain(body, gripAt(rotY(yaw), p.grips[0], hand));
}

/**
 * Where the held part `k` is meant to be at this moment of act `a` (`u`, 0..1 through it), in the world: the act's
 * script. `rest`: where it lies when not in the hands (for picking up and laying down); `body`, the robot's body now.
 */
function scripted(w: Works, k: number, a: string, u: number, body: M4, side: number): { place: M4; let: number } {
	const p = PARTS[k];
	const carry = carried(k, body, side);
	const rest = w.at[k] === AT.held ? p.lay : placeOf(w, k);
	switch (a) {
		case 'pickUp': {
			// Down to it, the hands on it, lifted straight up off what it lies on (from 0.5), then up to the carry.
			const from = w.at[k] === AT.held ? (w.lift === AT.laid ? p.lay : p.from) : rest;
			const up = chain(translate(0, 0.1, 0), from);
			return { place: u < 0.66 ? between(from, up, smooth(0.5, 0.66, u)) : between(up, carry, smooth(0.66, 0.95, u)), let: 1 - smooth(0.25, 0.55, u) };
		}
		case 'layDown':
			return { place: between(carry, p.lay, smooth(0.05, 0.55, u)), let: smooth(0.52, 0.85, u) };
		case 'plant':
			return { place: between(carry, p.fit, smooth(0.1, 0.75, u)), let: smooth(0.72, 0.95, u) };
		case 'setOn': {
			// (The baffle slides in from the robot's side to clamp round the post beneath the tray; the rest set down from above.)
			const approach = k === PAN ? chain(translate(0.14 * TO_BUILD[0], 0, 0.14 * TO_BUILD[1]), p.fit) : chain(p.fit, translate(0, 0.08, 0));
			return { place: between(carry, between(approach, p.fit, smooth(0.4, 0.6, u)), smooth(0.05, 0.46, u)), let: smooth(0.58, 1, u) };
		}
		case 'fill':
			return { place: u < 0.6 ? between(carry, POUR, smooth(0.05, 0.3, u)) : between(POUR, p.fit, smooth(0.65, 0.92, u)), let: smooth(0.88, 0.95, u) };
		default:
			return { place: carry, let: 0 };
	}
}

/**
 * The hands' places for the works (`Robot.makePose` mixes them in by `k`), in the body's frame as rig.ts `Reach`es
 * written for the right arm; and how much it bows and crouches, and where it looks. Null when the works have nothing
 * for its hands: no works act and nothing held.
 */
/** From the post toward the stand at it, a unit step; and how far out that way the bolt is twisted (the post's side, and a hand's half). */
const TO_BUILD = ((dx: number, dz: number) => [dx / Math.hypot(dx, dz), dz / Math.hypot(dx, dz)] as const)(STANDS.build.x - F.x, STANDS.build.z - F.z);
const BOLT = F.r + 0.11;
/** From the spinner's mast toward the stand it is planted from, a unit step. */
const TO_PLANT = ((dx: number, dz: number) => [dx / Math.hypot(dx, dz), dz / Math.hypot(dx, dz)] as const)(STANDS.plant.x - SP.x, STANDS.plant.z - SP.z);
/** From the nest roof's post toward the stand it is built from, a unit step. */
const TO_ROOF = ((dx: number, dz: number) => [dx / Math.hypot(dx, dz), dz / Math.hypot(dx, dz)] as const)(STANDS.roofBuild.x - RF.x, STANDS.roofBuild.z - RF.z);
/** How fast the flick at a cup (the one toward the robot) sets the vane turning, turns a second. */
const FLICK_TURNS = 0.3;
/** How far from the post toward the stand the fist taps the tray: inside its near edge. */
const TAP = 0.07;
/** How long the works' hands take to come to an act and go from it (s). */
const EASE = 0.8;
/**
 * At the heap it crouches less: it stands on the yard's lower ground there, the pad's edge just before it, which a deep
 * crouch would put its barrel into.
 */
const HEAP_SQUAT = 0.45;
/** Where it digs in the heap: this far from its middle toward the robot, this high over the ground there, each hand this far to its side. */
const RUMMAGE = { in: H.r + 0.03, up: H.h + 0.1, wide: 0.3 } as const;
const atHeap = (p: { x: number; z: number }): boolean => Math.hypot(p.x - STANDS.heap.x, p.z - STANDS.heap.z) < 0.3;
/** Down to a part before its feet: a deep crouch and a deep bow, its short arms (rig.ts `RB.upper`, `RB.fore`) reaching the ground only so. */
const BOW = { lean: 0.55, squat: 0.5 } as const;
export type WorksArms = { L: Reach | null; R: Reach | null; k: number; lean: number; squat: number; look: V3 | null };
export function worksArms(r: Robot, a: string, at: number, dur: number): WorksArms | null {
	const w = r.sim.works;
	const k = w.held;
	if (k < 0 && !isWorksAct(a)) return null;
	const pose = r.pose as RobotPose | undefined;
	if (!pose) return null;
	const body = robotBody(pose);
	const u = clamp(at / Math.max(dur, 1e-3));
	const side = r.leadR ? 1 : -1;
	const toHand = (p: V3, s: number, pole: V3 = POLE): Reach => {
		const q = toLocal(body, p);
		return elbowAt(1, [clamp(q[0], 0.14, 0.64), clamp(q[1], 0.02, 0.85), clamp(q[2] * s, 0.22, 0.66)], pole);
	};
	// (Into the act and out of it: the hands come and go over `EASE` seconds each way; quicker, the arm's springs
	// overshoot on the way back from a reach out before it.)
	const ease = Math.min(EASE, dur * 0.45);
	const into = isWorksAct(a) ? smooth(0, ease, at) * (1 - smooth(dur - ease, dur, at)) : 1;
	let L: Reach | null = null;
	let R: Reach | null = null;
	let lean = 0;
	let squat = 0;
	let look: V3 | null = null;
	let mix = into;
	if (a === 'rummage') {
		// Both hands in the heap's near side, one and then the other, the head down to it. (At its near edge, by its top:
		// further in is past the reach of its short arms at the bow the low ground there allows, `HEAP_SQUAT`.)
		const c: V3 = [H.x + RUMMAGE.in * Math.cos(STANDS.heap.face + Math.PI), heapY + RUMMAGE.up, H.z - RUMMAGE.in * Math.sin(STANDS.heap.face + Math.PI)];
		// (Each hand on its own side of it, wide of the barrel it bows over: in before it, an arm goes into it.)
		const f = STANDS.heap.face;
		const dig = (ph: number, side: number): V3 => {
			const s = Math.sin(at * 7 + ph);
			const w = RUMMAGE.wide * side;
			return [c[0] + w * Math.sin(f) + 0.06 * s * into, c[1] + 0.05 * Math.max(0, s) * into, c[2] + w * Math.cos(f) + 0.05 * Math.cos(at * 7 + ph) * into];
		};
		const fw = (s: number): V3 => {
			const b = xform(body, [0.5, 0, s * RUMMAGE.wide]);
			return [b[0], pose.ground[0] + RUMMAGE.up, b[2]];
		};
		const near = Math.hypot(pose.x - STANDS.heap.x, pose.z - STANDS.heap.z) < 0.3;
		L = toHand(near ? dig(0, -1) : fw(-1), -1);
		R = toHand(near ? dig(Math.PI, 1) : fw(1), 1);
		lean = BOW.lean * into;
		squat = BOW.squat * HEAP_SQUAT * into;
		look = near ? c : fw(0);
	} else if (a === 'tap') {
		// Three taps of the fist on what it has fitted last (the tray if it is on, by its edge toward the robot, so that
		// the arm comes away clear of it; the post's top if not).
		// (On the spinner, the cup toward the robot, flicked to set it turning; on the baffle, its outer dome rim; on the nest roof, the awning's near edge.)
		const top: V3 =
			w.project === SPINNER
				? [SP.x + SP.vane.r * TO_PLANT[0], SP_TOP + 0.03, SP.z + SP.vane.r * TO_PLANT[1]]
				: w.project === BAFFLE
					? [F.x + B.r * 0.8 * TO_BUILD[0], BAFFLE_Y + 0.015, F.z + B.r * 0.8 * TO_BUILD[1]]
					: w.project === ROOF
						? [RF.x + TAP * TO_ROOF[0], RF_TOP + RF.sheet.t + 0.03, RF.z + TAP * TO_ROOF[1]]
						: w.at[TRAY] === AT.fitted
							? [F.x + TAP * TO_BUILD[0], TOP + F.tray.t + 0.035, F.z + TAP * TO_BUILD[1]]
							: [F.x, TOP + 0.04, F.z];
		const beat = u < 0.28 || u > 0.72 ? 0 : Math.abs(Math.sin(((u - 0.28) / 0.44) * 3 * Math.PI));
		const lift = w.project === BAFFLE ? 0.06 : 0.09;
		// (Its elbow out and down, as at the bolt: raised, it swings through on the way back to its side.)
		R = toHand([top[0], top[1] + lift * beat, top[2]], 1, [-0.2, -0.4, 1]);
		lean = 0.18 * into;
		look = top;
	} else if (a === 'bolt') {
		// Under the tray (or the baffle's collar, or the nest roof's bracket) where it meets the post, on its side toward the robot (its forearm short
		// of the post): a hand twisting the bolt round, a turn and back, twice.
		const to = w.project === ROOF ? TO_ROOF : TO_BUILD;
		const at0: V3 =
			w.project === ROOF
				? [RF.x + (RF.r + 0.11) * to[0], RF_TOP - 0.05, RF.z + (RF.r + 0.11) * to[1]]
				: [F.x + BOLT * to[0], w.project === BAFFLE ? BAFFLE_RIM + 0.025 : TOP - 0.05, F.z + BOLT * to[1]];
		const tw = Math.sin(u * 4 * Math.PI) * 0.02;
		R = toHand([at0[0] - tw * to[1], at0[1], at0[2] + tw * to[0]], 1, [-0.2, -0.4, 1]);
		lean = 0.25 * into;
		squat = (w.project === ROOF ? 0.1 : 0.3) * into;
		look = at0;
	}
	if (k >= 0) {
		const p = PARTS[k];
		const s = scripted(w, k, isWorksAct(a) ? a : '', u, body, w.held >= 0 && p.hands === 1 ? heldSide(r) : side);
		// (The hands on its grips as the script has it; let go by `let`, out of the act's last fifth back to their own.)
		const g0 = xform(s.place, p.grips[0]);
		if (p.hands === 2 && p.len > 0) {
			const g1 = xform(s.place, p.grips[1]);
			// (Planting it, the left hand lets go as it comes upright and the right holds it by its middle.)
			const plant = a === 'plant' ? smooth(0.3, 0.5, u) : 0;
			const mid = xform(s.place, [0, p.len * 0.62, 0]);
			// (Planting, the left lets go and comes down out at its side, wide of its barrel, not back in a step.)
			L = toHand(lerp3(g0, xform(body, [0.25, 0.12, -0.6]), a === 'plant' ? smooth(0.2, 0.55, u) : 0), -1);
			// (Its right elbow out and down while it stands the post up: up, the arm is written two ways a step apart.)
			R = toHand(lerp3(g1, mid, plant), 1, a === 'plant' ? [-0.2, -0.4, 1] : POLE);
			mix = isWorksAct(a) ? 1 - s.let : 1;
			if (a === 'plant') look = PROJECTS[p.project].site;
		} else if (p.hands === 2) {
			const g1 = xform(s.place, p.grips[1]);
			L = toHand(g0, -1);
			R = toHand(g1, 1);
			mix = isWorksAct(a) ? 1 - s.let : 1;
			if (a === 'setOn') look = PROJECTS[p.project].site;
		} else {
			const hs = heldSide(r);
			const hand = toHand(g0, hs);
			if (hs > 0) R = hand;
			else L = hand;
			mix = isWorksAct(a) ? 1 - s.let : 1;
			if (a === 'setOn' || a === 'fill') look = PROJECTS[p.project].site;
		}
		const low = Math.min(g0[1], p.hands === 2 ? xform(s.place, p.grips[1])[1] : Infinity) - pose.ground[0];
		// (A part low by its feet: it bows and crouches to it; carried, it leans back a little under it as it walks.)
		const bow = a === 'pickUp' || a === 'layDown' ? smooth(0.45, 0.15, low) * (1 - smooth(0.6, 0.98, a === 'pickUp' ? u : 1 - u)) : 0;
		lean += BOW.lean * bow - (isWorksAct(a) ? 0 : 0.04);
		squat += BOW.squat * bow * (atHeap(pose) ? HEAP_SQUAT : 1);
		if (a === 'pickUp' || a === 'layDown') look = g0;
	} else if (a === 'pickUp' || a === 'layDown' || a === 'plant' || a === 'setOn' || a === 'fill') {
		// (Rehearsed with nothing in its hands: the same reach, to the ground before it, or up before it.)
		const lowAct = a === 'pickUp' || a === 'layDown';
		const p = xform(body, [0.46, 0, 0]);
		const t: V3 = [p[0], lowAct ? pose.ground[0] + 0.06 : TOP, p[2]];
		R = toHand(t, side > 0 ? 1 : 1);
		if (side < 0) {
			L = toHand(t, -1);
			R = null;
		}
		const bow = lowAct ? Math.sin(Math.PI * u) : 0;
		lean = BOW.lean * bow;
		squat = BOW.squat * bow;
		look = t;
	}
	return { L, R, k: clamp(mix), lean, squat, look };
}
/** Which hand holds a one-handed part: the one it was picked up with (`Works.hand`: 1 its right, -1 its left). */
const heldSide = (r: Robot): number => r.sim.works.hand;

/**
 * Where the held part is drawn, from the hands as now posed (`Robot.update`, after its pose): a part in both hands
 * centred between them along the line from one to the other, one in one hand by its grip; and as the act lets it go,
 * where the act's script put it.
 */
export function worksHeld(r: Robot, bones: M4[]) {
	const w = r.sim.works;
	const k = w.held;
	if (k < 0) {
		w.place = null;
		return;
	}
	const p = PARTS[k];
	const pose = r.pose;
	const body = robotBody(pose);
	const a = isWorksAct(r.act) ? r.act : '';
	const u = clamp(r.actT / Math.max(r.actDur, 1e-3));
	const side = w.hand;
	const s = scripted(w, k, a, u, body, side);
	const hb = robotBones(pose, bones);
	let inHand: M4;
	if (p.hands === 2 && p.len > 0) {
		const plant = a === 'plant' ? smooth(0.3, 0.5, u) : 0;
		if (plant > 0) inHand = gripAt(s.place, [0, p.len * 0.62, 0], hb.handR);
		else {
			const along = sub(hb.handR, hb.handL);
			const mid = lerp3(hb.handL, hb.handR, 0.5);
			const y = norm(along);
			const foot = sub(mid, mulS(y, p.len / 2));
			inHand = frame(axisOf(s.place, 0), y, foot);
		}
	} else if (p.hands === 2) {
		inHand = gripAt(s.place, lerp3(p.grips[0], p.grips[1], 0.5), lerp3(hb.handL, hb.handR, 0.5));
	} else inHand = gripAt(s.place, p.grips[0], side > 0 ? hb.handR : hb.handL);
	// (Taken up or laid down, it goes where the script puts it, all the way between the carry and the ground, and the
	// hands go to it as far as they reach: its short arms do not reach the ground without a bow deeper than its barrel
	// clears, and a part drawn in hands short of it would go into its body. In the hands from the carry on; let go,
	// where the script put it.)
	const off = a === 'pickUp' ? 1 - smooth(0.88, 1, u) : a === 'layDown' ? Math.max(smooth(0, 0.1, u), s.let) : s.let;
	// (In its hands where they are about where the script has them; where they lag, its springs behind a quick move,
	// where the script has it: a part drawn in hands short of their place would go into its body.)
	const c: V3 = p.hands === 2 && p.len > 0 ? [0, p.len / 2, 0] : p.hands === 2 ? lerp3(p.grips[0], p.grips[1], 0.5) : p.grips[0];
	const trust = 1 - smooth(0.04, 0.1, Math.hypot(...sub(xform(inHand, c), xform(s.place, c))));
	w.place = between(between(s.place, inHand, trust), s.place, off);
}

// ---------------------------------------------------------------- the beats

/**
 * How long a walk is, about: from where it stands now (its way as it would plan it, round the fox if it lies in it),
 * or from `from`, at a speed asked of it (it makes `PACE` of that, with its starts, turns and stops, and a second
 * more to set off and settle); a long guess if there is no way.
 */
function walkFor(r: Robot, to: Stand, speed: number, from?: Stand): number {
	const m = r.mover;
	const a = from ?? m;
	// (There already: a turn on the spot.)
	if (Math.hypot(to.x - a.x, to.z - a.z) < 0.05) return 0.5;
	const p = from ? r.grid.path([from.x, from.z], [to.x, to.z]) : r.plan(to.x, to.z, true);
	return (p ? pathLength(p) : 2 * Math.hypot(to.x - a.x, to.z - a.z) + 3) / (speed * PACE) + 1;
}
const PACE = 0.85;
const WALK = 0.52;
/** How it walks to begin a project, the first morning's short stretch before it (`choose`): a little brisker. */
const KEEN = 0.62;
/** How it walks with a part: slower, its steps shorter. */
const CARRY = 0.45;

/**
 * How long the next piece of a beat takes from where the robot is now, about: begun only when the day has room for
 * it, and each further piece likewise (`room`), so that a beat the gathering would cut short stops between pieces
 * instead, and goes on the next morning.
 */
export function estimate(r: Robot, b: BeatName): number {
	const A = WORKS_ACTS;
	switch (b) {
		case 'choose':
			return walkFor(r, STANDS[PROJECTS[r.sim.works.project].stand], KEEN) + 2.8;
		case 'fetch': {
			// (Laid by the others already, cut short by the gathering on the way: nothing left to do.)
			const k = heapPart(r.sim.works);
			return k < 0 ? 0 : walkFor(r, STANDS.heap, WALK) + A.rummage.dur + A.pickUp.dur + walkFor(r, STANDS[PARTS[k].at], CARRY, STANDS.heap) + A.layDown.dur;
		}
		case 'assemble':
			if (r.sim.works.project === SPINNER) return (r.sim.works.at[MAST] === AT.fitted ? takeFor(r, VANE) + A.setOn.dur + A.tap.dur + LOOK : takeFor(r, MAST) + A.plant.dur) + SETTLE;
			if (r.sim.works.project === BAFFLE) return r.sim.works.at[PAN] === AT.fitted ? 0 : takeFor(r, PAN) + A.setOn.dur + A.bolt.dur + A.tap.dur + LOOK + SETTLE;
			if (r.sim.works.project === ROOF) {
				if (r.sim.works.at[ROOF_POST] !== AT.fitted) return takeFor(r, ROOF_POST) + A.plant.dur + SETTLE;
				if (r.sim.works.at[ROOF_BRACE] !== AT.fitted) return takeFor(r, ROOF_BRACE) + A.setOn.dur + A.bolt.dur + SETTLE;
				return takeFor(r, ROOF_SHEET) + A.setOn.dur + A.tap.dur + LOOK + SETTLE;
			}
			return r.sim.works.at[POST] === AT.fitted ? takeFor(r, TRAY) + A.setOn.dur + A.bolt.dur + A.tap.dur + SETTLE : takeFor(r, POST) + A.plant.dur + SETTLE;
		case 'fill':
			return r.sim.works.at[TIN] === AT.fitted ? 0 : takeFor(r, TIN) + A.fill.dur + SETTLE;
	}
}
/** The project under way's part still on the heap (`onHeap`, not yet fetched), or -1. */
const heapPart = (w: Works): number => PARTS.findIndex((p, k) => p.project === w.project && p.onHeap && w.at[k] === AT.start);
/** How long it takes to walk to laid part `k`, pick it up and carry it to where it is fitted, about. */
function takeFor(r: Robot, k: number): number {
	const at = STANDS[PARTS[k].at];
	return walkFor(r, at, WALK) + WORKS_ACTS.pickUp.dur + walkFor(r, STANDS[PARTS[k].fitAt], CARRY, at);
}
/** The look at the filled feeder and the nod (`beatBody` `fill`), when the morning has room. */
const LOOK = 2.2;
/** Whether the day has room for `sec` more seconds of work before the gathering (rehearsed, the story is kept off: always). */
function room(r: Robot, sec: number): boolean {
	return r.sim.rehearsing || sec <= r.sim.untilGather - SPARE;
}
/** Seconds between the end of one beat and the start of the next at the least (its other doings go on meanwhile), and the most more. */
const REST = [5, 12] as const;
/** The day must have this many seconds to spare after a beat, before the fire story's gathering. */
const SPARE = 2;

/**
 * A beat of the works to play now, if one is due and there is room for it (`Robot.life` asks when it is free, by
 * day and dry), or null.
 */
export function worksBeat(r: Robot): Run | null {
	const sim = r.sim;
	const w = sim.works;
	const b = worksDue(sim);
	if (!b) return null;
	if (sim.time >= w.asked) w.asked = Infinity;
	return beat(r, b);
}
/**
 * Whether a project is under way (begun, not finished): its next beat wants a morning, so the robot sleeps at its own
 * place, not by the fox (`Sim.direct`: a night's sleep together runs on into the morning).
 */
export function worksUnderWay(sim: Sim): boolean {
	const w = sim.works;
	return w.project < PROJECTS.length && w.beat > 0;
}
/**
 * The beat due now, if one is and the day has room for it (by day, in the dry, nothing in its hands, `next` passed
 * or a beat asked for): `Sim.direct` starts no scene meanwhile, so that the robot, free, begins it (`worksBeat`). The
 * works come first in a morning; the scenes have the rest of it.
 */
export function worksDue(sim: Sim): BeatName | null {
	const w = sim.works;
	const proj = PROJECTS[w.project];
	if (!proj || w.busy || w.held >= 0 || sim.rehearsing || sim.raining || sim.storm || sim.isNight) return null;
	// (Not in a scene, nor with the fox out on the machine (`Fox.outing`, from setting out till down again), nor before a
	// scene asked for (`--scene`, not the works' own, nor the squirrel's: no scene) has begun: the robot sees to the fox first.)
	if (sim.scene.name || sim.fox.mover.level !== 0 || sim.fox.outing || sim.asked.some((a) => a.name !== WORKS_ASK && !isSqAsk(a.name))) return null;
	if (sim.time < w.asked && sim.time < w.next) return null;
	const b = proj.beats[w.beat];
	return b && room(sim.robot, estimate(sim.robot, b)) ? b : null;
}

function* beat(r: Robot, b: BeatName): Run {
	const sim = r.sim;
	const w = sim.works;
	w.busy = true;
	r.count(`works ${b}`);
	const from = sim.time;
	const ok = yield* beatBody(r, b);
	if (ok) w.beat++;
	const proj = PROJECTS[w.project];
	// (The seeds put in straight after the tray, `beatBody` `assemble`: the filling is done as well.)
	if (proj && proj.beats[w.beat] === 'fill' && w.at[TIN] === AT.fitted) w.beat++;
	if (proj && w.beat >= proj.beats.length) {
		w.done[w.project] = sim.time;
		w.project++;
		w.beat = 0;
	}
	// (A beat found done already, a part laid by the others when the gathering cut it short: the next at once.)
	w.next = sim.time > from ? sim.time + REST[0] + (REST[1] - REST[0]) * r.r() : sim.time;
	w.busy = false;
}

/**
 * Project `n` from its start to its end, every beat one after another with no rest between (`Sim.rehearsing` keeps
 * the story off), then held still: what scripts/hero-collide-check.ts rehearses, run in place of the robot's life
 * (`Robot.interrupt`). A beat that cannot go on (its way shut) is tried again after a second.
 */
export function* worksRehearse(r: Robot, n = 0): Run {
	const w = r.sim.works;
	r.sim.rehearsing = true;
	while (w.project < n) {
		const done = w.project;
		PARTS.forEach((p, k) => {
			if (p.project === done) w.at[k] = AT.fitted;
		});
		if (done === 0) w.fill = 1;
		w.done[w.project++] = r.sim.time;
		w.beat = 0;
	}
	while (w.project === n) {
		const b = PROJECTS[n].beats[w.beat];
		const at = w.beat;
		yield* beat(r, b);
		if (w.project === n && w.beat === at) yield* r.wait(1);
	}
	r.sim.rehearsing = false;
	for (;;) yield;
}

/**
 * Which way to turn on the spot from heading `h0` to `h1` (1 or -1, as the heading counts) so that its right hand,
 * which carries the small parts out at its side, does not sweep round through the bearing `avoid` (what it has
 * built, at the build stand): the shorter such way; the shorter way if neither is clear.
 */
function wayRound(h0: number, h1: number, avoid: number): number {
	const TAU = 2 * Math.PI;
	const mod = (x: number) => ((x % TAU) + TAU) % TAU;
	let best = 0;
	let least = Infinity;
	for (const dir of [1, -1]) {
		const span = mod(dir * turnTo(h0, h1));
		const at = mod(dir * (avoid - (h0 - Math.PI / 2)));
		if (at > span && span < least) {
			best = dir;
			least = span;
		}
	}
	return best;
}
function* go(r: Robot, s: Stand, speed: number): Run<boolean> {
	const m = r.mover;
	if (Math.hypot(s.x - m.x, s.z - m.z) < 0.03) {
		// (Turning where it stands, at the works: round the way away from what it builds, `wayRound`.)
		const site = (PROJECTS[r.sim.works.project] ?? PROJECTS[0]).site;
		yield* r.rise();
		m.turn(s.face, wayRound(m.h, s.face, headingOf(site[0] - m.x, site[2] - m.z)));
		while (m.face !== null) yield;
		return true;
	}
	if (!r.open(s)) {
		yield* r.wait(1);
		if (!r.open(s)) return false;
	}
	return yield* r.goTo(s.x, s.z, s.face, speed);
}

/** Takes part `k` up from where it is (it stands at it). */
function* pickUp(r: Robot, k: number): Run {
	const w = r.sim.works;
	// (A small part in the hand on its side: the parts are laid out where the hand that works with them at the place
	// takes them up.)
	const at = posOf(placeOf(w, k));
	w.hand = PARTS[k].hands === 2 || (at[0] - r.mover.x) * Math.sin(r.mover.h) + (at[2] - r.mover.z) * Math.cos(r.mover.h) >= 0 ? 1 : -1;
	w.held = k;
	w.lift = w.at[k];
	w.at[k] = AT.held;
	yield* r.play('pickUp', WORKS_ACTS.pickUp.dur);
}
function* layDown(r: Robot, k: number): Run {
	const w = r.sim.works;
	yield* r.play('layDown', WORKS_ACTS.layDown.dur);
	w.at[k] = AT.laid;
	w.held = -1;
}
/** Plays a fitting act with the held part `k`; at its end the part is fitted. */
function* fit(r: Robot, k: number, act: WorksAct): Run {
	const w = r.sim.works;
	yield* r.play(act, WORKS_ACTS[act].dur);
	w.at[k] = AT.fitted;
	w.held = -1;
}

/** Takes the held part `k` to its place and lays it down there. */
function* bring(r: Robot, k: number): Run<boolean> {
	const s = STANDS[PARTS[k].at];
	if (!(yield* go(r, s, CARRY))) {
		yield* r.wait(1);
		if (!(yield* go(r, s, CARRY))) return false;
	}
	yield* layDown(r, k);
	return true;
}
/** Takes laid part `k` up and carries it to where it is fitted. */
function* take(r: Robot, k: number): Run<boolean> {
	if (!(yield* go(r, STANDS[PARTS[k].at], WALK))) return false;
	yield* pickUp(r, k);
	return yield* go(r, STANDS[PARTS[k].fitAt], CARRY);
}

/** A moment after it fits a part, for its hands to come back from it before it turns away. */
const SETTLE = 0.5;
function* beatBody(r: Robot, b: BeatName): Run<boolean> {
	const sim = r.sim;
	const w = sim.works;
	const proj = PROJECTS[w.project];
	const site = proj.site;
	switch (b) {
		case 'choose': {
			// Over to its parts laid out, keen (`KEEN`), an eye on where the feeder will stand as it goes (from where it is,
			// if the way is shut); a long look down over the parts, hands behind its back (`peer`: the hand to its chin, the
			// think, is an act of the keys, where the hands start before it; from its side the arm came up through its
			// barrel); and that is the plan: straight on to stand its post up, when the morning has room for it (the
			// feeder's), else a nod, and the next beat does.
			r.look(site, 2);
			if (!(yield* go(r, STANDS[proj.stand], KEEN))) yield* r.wait(2);
			r.look(w.project === 0 ? posOf(PARTS[POST].lay) : site, 1);
			yield* r.play('peer', 2);
			if (PARTS[POST].project === w.project && w.at[POST] !== AT.fitted && room(r, takeFor(r, POST) + WORKS_ACTS.plant.dur + SETTLE) && (yield* take(r, POST))) {
				yield* fit(r, POST, 'plant');
				yield* r.wait(SETTLE);
				return true;
			}
			r.look(site, 1.2);
			yield* r.play('nod', 0.8);
			return true;
		}
		case 'fetch': {
			// (Cut short with it in its hands, it laid it by the others: fetched.)
			const k = heapPart(w);
			if (k < 0) return true;
			if (!(yield* go(r, STANDS.heap, WALK))) return false;
			yield* r.play('rummage', WORKS_ACTS.rummage.dur);
			yield* pickUp(r, k);
			return yield* bring(r, k);
		}
		case 'assemble': {
			if (w.project === ROOF) {
				// The nest roof's post planted beside the nest; then the forged cantilever bracket set on and bolted; then the
				// pitched awning sheet lifted onto them, tapped home, and checked with a nod.
				if (w.at[ROOF_POST] !== AT.fitted) {
					if (!(yield* take(r, ROOF_POST))) return false;
					yield* fit(r, ROOF_POST, 'plant');
					yield* r.wait(SETTLE);
					if (!room(r, estimate(r, b))) return false;
				}
				if (w.at[ROOF_BRACE] !== AT.fitted) {
					if (!(yield* take(r, ROOF_BRACE))) return false;
					yield* fit(r, ROOF_BRACE, 'setOn');
					yield* r.play('bolt', WORKS_ACTS.bolt.dur);
					yield* r.wait(SETTLE);
					if (!room(r, estimate(r, b))) return false;
				}
				if (w.at[ROOF_SHEET] === AT.fitted) return true;
				if (!(yield* take(r, ROOF_SHEET))) return false;
				yield* fit(r, ROOF_SHEET, 'setOn');
				if (yield* go(r, STANDS.roofBuild, WALK)) yield* r.play('tap', WORKS_ACTS.tap.dur);
				yield* r.wait(SETTLE);
				if (!room(r, LOOK)) return true;
				r.look(site, 2);
				yield* r.wait(1.2);
				yield* r.play('nod', 0.8);
				return true;
			}
			if (w.project === BAFFLE) {
				// The old pan slid round the feeder post, its collar bolted tight, tapped to test it, and a nod.
				if (w.at[PAN] === AT.fitted) return true;
				if (!(yield* take(r, PAN))) return false;
				yield* fit(r, PAN, 'setOn');
				yield* r.play('bolt', WORKS_ACTS.bolt.dur);
				yield* r.play('tap', WORKS_ACTS.tap.dur);
				yield* r.wait(SETTLE);
				if (!room(r, LOOK)) return true;
				r.look(site, 2);
				yield* r.wait(1.2);
				yield* r.play('nod', 0.8);
				return true;
			}
			if (w.project === SPINNER) {
				// The mast stood up in the grass; then the vane set on its top and flicked to start it turning, and a look up at
				// it and a nod (the next morning, if this one has no room left after the mast).
				if (w.at[MAST] !== AT.fitted) {
					if (!(yield* take(r, MAST))) return false;
					yield* fit(r, MAST, 'plant');
					yield* r.wait(SETTLE);
					if (!room(r, estimate(r, b))) return false;
				}
				if (w.at[VANE] === AT.fitted) return true;
				if (!(yield* take(r, VANE))) return false;
				w.vane = { spin: 0, v: 0, t: sim.time };
				yield* fit(r, VANE, 'setOn');
				yield* r.play('tap', WORKS_ACTS.tap.dur);
				w.vane.v = Math.max(w.vane.v, FLICK_TURNS * 2 * Math.PI);
				yield* r.wait(SETTLE);
				if (!room(r, LOOK)) return true;
				r.look(site, 2);
				yield* r.wait(1.2);
				yield* r.play('nod', 0.8);
				return true;
			}
			// The post planted; then the tray set on it, bolted and tapped (the next morning, if this one has no room left).
			if (w.at[POST] !== AT.fitted) {
				if (!(yield* take(r, POST))) return false;
				yield* fit(r, POST, 'plant');
				yield* r.wait(SETTLE);
				if (!room(r, estimate(r, b))) return false;
			}
			// (Cut short by the gathering once the tray was on: it stands.)
			if (w.at[TRAY] === AT.fitted) return true;
			if (!(yield* take(r, TRAY))) return false;
			yield* fit(r, TRAY, 'setOn');
			yield* r.play('bolt', WORKS_ACTS.bolt.dur);
			yield* r.play('tap', WORKS_ACTS.tap.dur);
			yield* r.wait(SETTLE);
			// (The seeds straight after, standing at the post as it is, if the morning has room: the next beat finds them in.)
			if (room(r, estimate(r, 'fill'))) return yield* beatBody(r, 'fill');
			return true;
		}
		case 'fill': {
			// (Cut short by the gathering once the seeds were in: it is done.)
			if (w.at[TIN] === AT.fitted) return true;
			if (!(yield* take(r, TIN))) return false;
			yield* fit(r, TIN, 'fill');
			yield* r.wait(SETTLE);
			if (!room(r, LOOK)) return true;
			// A look at it, and a nod (no step back: the cabinets are at its back).
			r.look(site, 2);
			yield* r.wait(1.2);
			yield* r.play('nod', 0.8);
			return true;
		}
	}
}

/** Called away with a part in its hands (`Robot.life`, before anything else): it takes it to its place and lays it down. */
export function* worksCarry(r: Robot): Run {
	const w = r.sim.works;
	const k = w.held;
	w.busy = true;
	if (!(yield* bring(r, k))) {
		// (No way there now: down where it stands, and laid at its place, as a walker would come back for it.)
		yield* r.play('layDown', WORKS_ACTS.layDown.dur);
		w.at[k] = AT.laid;
		w.held = -1;
	}
	w.busy = false;
}


// ---------------------------------------------------------------- the birds at the feeder

/**
 * The birds and the feeder once it stands with seed on it: now and then one down from its perch to the tray for a
 * while of pecking (a `visit` `on` the feeder, birds.ts: no fox stalks it up there), if it is about (sat, or the grey
 * tit picking along the ivy) with time to come and go, its way clear of what stands, the fox and the robot not `near`
 * the post, the robot in no quiet spell (behave.ts `Robot.spellPart`: a crumb held out is the tit's first), and dry,
 * by day; `gap` seconds between, a range. Put up from it by the fox or by the robot walking, within `near`. The seeds never run
 * out.
 */
const FEED = { near: 1.3, stay: [6, 12] as const, gap: [20, 60] as const } as const;
/** Where each bird stands on the tray: the robin at its left front, the tit at its right; facing the seeds. */
const PERCH: readonly V3[] = [[F.x - 0.1, TOP + F.tray.t, F.z + 0.05], [F.x + 0.11, TOP + F.tray.t, F.z + 0.05]];
const frac = (x: number) => x - Math.floor(x);
/**
 * The spinner's vane once it stands: its cups turning with the wind's push there (`Sim.windOn`), `per` turns a second
 * for each unit of it, easing up and down (`ease`, s), and never faster than `cap` turns a second: in a storm's gusts
 * as in a fair one's, the one cream cup goes round slowly enough to follow (once in two and a half seconds at the
 * most), never a flicker.
 */
export const VANE_TURN = { per: 0.35, cap: 0.4, ease: 0.8 } as const;
function vaneStep(sim: Sim) {
	const v = sim.works.vane;
	// (The step, from the clock: behave.ts imports this file.)
	const dt = sim.time - v.t;
	v.t = sim.time;
	const wind = sim.windOn(SP.x, SP.z);
	const want = 2 * Math.PI * Math.min(VANE_TURN.cap, VANE_TURN.per * wind.push);
	v.v = Math.min(2 * Math.PI * VANE_TURN.cap, v.v + (want - v.v) * (1 - Math.exp(-dt / VANE_TURN.ease)));
	v.spin = (v.spin + v.v * dt) % (2 * Math.PI);
}
/** Each step (`Sim.step`): the spinner turning, the tray filling as the tin pours, the birds coming to it and put up from it. */
export function worksStep(sim: Sim) {
	const w = sim.works;
	const r = sim.robot;
	if (w.at[VANE] === AT.fitted) vaneStep(sim);
	if (r.act === 'fill' && w.held === TIN) w.fill = Math.max(w.fill, smooth(0.32, 0.62, r.actT / r.actDur));
	if (!feederStands(sim) || w.fill < 1 || sim.tick % 15 !== 7) return;
	const f = sim.fox.mover;
	const m = r.mover;
	const foxNear = Math.hypot(f.x - F.x, f.z - F.z) < FEED.near;
	const robNear = Math.hypot(m.x - F.x, m.z - F.z) < FEED.near && Math.abs(m.v) > 0.05;
	// (The squirrel up on it, raiding it (squirrel.ts `Squirrel.atFeeder`): the birds give way to it, and scold.)
	const sq = sim.squirrel.atFeeder(sim.time) ? sim.squirrel.at(sim.time).p : null;
	for (const i of [0, 1] as const) {
		const on = w.feeding[i];
		if (on > sim.time && (foxNear || robNear || sq)) {
			sim.moveBird(i, 'flush', { from: foxNear ? [f.x, 0, f.z] : sq ?? [m.x, 0, m.z] });
			w.feeding[i] = -Infinity;
		}
	}
	// (Nor while the robot holds a crumb out or is on its way to: the tit is wanted at its palm, not off at the tray.)
	const none: FeedNo | null = sim.raining || sim.storm ? 'wet' : sim.isNight ? 'night' : foxNear ? 'fox' : sq ? 'squirrel' : Math.hypot(m.x - F.x, m.z - F.z) < FEED.near ? 'robot' : sim.robotSpell || r.spellComing ? 'spell' : null;
	if (none) {
		w.no = [none, none];
		return;
	}
	for (const i of [0, 1] as const) {
		// (Waiting: `no` still says why, from its last try or visit.)
		if (sim.time < w.birdNext[i]) continue;
		const to = PERCH[i];
		const yaw = Math.atan2(-(F.z - to[2]), F.x + 0.01 - to[0]);
		const u = frac(Math.sin(sim.time * 12.9898 + i * 78.233) * 43758.5453);
		const stay = FEED.stay[0] + (FEED.stay[1] - FEED.stay[0]) * u;
		const no: { why: VisitNo } = { why: 'legs' };
		const dur = robotVisitFlight(i, sim.time, sim.wx.wetAt, sim.birdMoves, to, yaw, (p, room) => sim.visitRoom(p, room, false), 'feeder', no);
		// (About for the while of it, as for a crumb, birds.ts `birdAbout`: sat, or the grey tit picking along the ivy.)
		if (dur === null || !birdAbout(i, sim.time, dur + stay + 6, sim.wx.wetAt, sim.birdMoves)) {
			w.birdNext[i] = sim.time + 2;
			w.no[i] = dur === null ? no.why : 'away';
			continue;
		}
		sim.moveBird(i, 'visit', { to, yaw, stay, on: 'feeder' });
		w.feeding[i] = sim.time + dur + stay + 0.3;
		w.birdNext[i] = sim.time + dur + stay + FEED.gap[0] + (FEED.gap[1] - FEED.gap[0]) * u;
		w.birdNext[1 - i] = Math.max(w.birdNext[1 - i], sim.time + 4);
		w.no[i] = 'gap';
		return;
	}
}
/**
 * Why a bird is not down at the feeder at a try (`Works.no`): the weather (`wet`), `night`, the `fox` or the `robot`
 * near the post, the `squirrel` on the feeder, a quiet spell under way (`spell`), the gap after its last visit (`gap`), not about for the while of
 * the visit (`away`: off on its daily trip or due to go, birds.ts `birdAbout`), or its flight refused (birds.ts
 * `VisitNo`).
 */
export type FeedNo = 'wet' | 'night' | 'fox' | 'robot' | 'squirrel' | 'spell' | 'gap' | 'away' | VisitNo;

// ---------------------------------------------------------------- drawing

const NONE = scale(0, 0, 0);
/** Each part's bone (world.ts `worksMesh`): where it is, or nothing if it is not there yet; the seeds by how full the tray is. */
export function worksBones(sim: Sim, bones: M4[]) {
	const w = sim.works;
	PARTS.forEach((p, k) => {
		bones[p.bone] = placeOf(w, k);
	});
	bones[BONE.feederSeeds] = w.fill > 0 && w.at[TRAY] === AT.fitted ? chain(translate(SEEDS[0], SEEDS[1], SEEDS[2]), scale(w.fill, w.fill, w.fill)) : NONE;
}

/**
 * Where the robot would rather not walk (behave.ts `Walker.soft`, planned round when there is a way round): over a
 * part lying out on the stone (its feet's reach about each ball, `FOOTING`), and so near the standing feeder that an
 * arm swung on the walk takes it (`ARMS`). Neither shuts a stand: the nearest laid ball is a good half metre from the
 * stands, the post 0.68 m from the one it is planted from.
 */
export const FOOTING = 0.14;
export const ARMS = 0.5;
export const MAST_ARMS = 0.3;
export function worksSoft(sim: Sim, forFox = false): { x: number; z: number; r: number }[] {
	const w = sim.works;
	const out: { x: number; z: number; r: number }[] = [];
	if (!forFox && w.at[POST] === AT.fitted) out.push({ x: F.x, z: F.z, r: ARMS });
	// (The spinner's vane sits at robot arm/barrel height, so once fitted the robot clears its cup reach while the fox passes under it; the nest roof's post keeps MAST_ARMS.)
	if (w.at[MAST] === AT.fitted) out.push({ x: SP.x, z: SP.z, r: forFox ? MAST_ARMS : ARMS + (w.at[VANE] === AT.fitted ? SP.vane.r : 0) });
	if (!forFox && w.at[ROOF_POST] === AT.fitted) out.push({ x: RF.x, z: RF.z, r: MAST_ARMS });
	for (const b of worksBalls(sim)) {
		const k = PARTS.findIndex((p) => p.name === b.part);
		if (!forFox && k === TRAY && w.at[k] === AT.fitted) out.push({ x: b.p[0], z: b.p[2], r: b.r + 0.46 });
		if (!forFox && k === ROOF_SHEET && w.at[k] === AT.fitted) out.push({ x: b.p[0], z: b.p[2], r: b.r + 0.38 });
		if (PARTS[k].project === w.project && (w.at[k] === AT.laid || (w.at[k] === AT.start && !PARTS[k].onHeap))) out.push({ x: b.p[0], z: b.p[2], r: b.r + (forFox ? 0.36 : FOOTING) });
	}
	return out;
}
/** Low laid-out parts lying on the stone as 2D circles for `Fox.free` (`FOX_FEET`), so the fox's paws never tread on them. */
export function worksLaidPosts(sim: Sim): { x: number; z: number; r: number; top: number }[] {
	const w = sim.works;
	const out: { x: number; z: number; r: number; top: number }[] = [];
	for (let k = 0; k < PARTS.length; k++) {
		const p = PARTS[k];
		if (p.project !== w.project || !(w.at[k] === AT.laid || (w.at[k] === AT.start && !p.onHeap))) continue;
		const m = placeOf(w, k);
		if (p.name === 'post') {
			for (let y = 0.05; y < F.len; y += 0.06) {
				const q = xform(m, [0, y, 0]);
				out.push({ x: q[0], z: q[2], r: F.r + 0.04, top: q[1] + F.r + 0.1 });
			}
		} else if (p.name === 'tray') {
			const r = F.tray.t / 2;
			for (const x of [-0.12, 0, 0.12])
				for (const z of [-0.07, 0.07]) {
					const q = xform(m, [x, r, z]);
					out.push({ x: q[0], z: q[2], r: r + 0.04, top: q[1] + r + 0.1 });
				}
		} else if (p.name === 'mast') {
			for (let y = 0.05; y < SP.len; y += 0.06) {
				const q = xform(m, [0, y, 0]);
				out.push({ x: q[0], z: q[2], r: SP.r + 0.04, top: q[1] + SP.r + 0.1 });
			}
		} else if (p.name === 'vane') {
			for (const b of VANE_BALLS) {
				const q = xform(m, b.p);
				out.push({ x: q[0], z: q[2], r: b.r + 0.04, top: q[1] + b.r + 0.1 });
			}
		} else if (p.name === 'baffle') {
			for (const b of BAFFLE_BALLS) {
				const q = xform(m, b.p);
				out.push({ x: q[0], z: q[2], r: b.r + 0.04, top: q[1] + b.r + 0.1 });
			}
		} else if (p.name === 'roofPost') {
			for (let y = 0.06; y < RF.len; y += 0.07) {
				const q = xform(m, [0, y, 0]);
				out.push({ x: q[0], z: q[2], r: RF.r + 0.04, top: q[1] + RF.r + 0.1 });
			}
		} else if (p.name === 'roofBrace') {
			for (const b of BRACE_BALLS) {
				const q = xform(m, b.p);
				out.push({ x: q[0], z: q[2], r: b.r + 0.04, top: q[1] + b.r + 0.1 });
			}
		} else if (p.name === 'roofSheet') {
			for (const b of SHEET_BALLS) {
				const q = xform(m, b.p);
				out.push({ x: q[0], z: q[2], r: b.r + 0.04, top: q[1] + b.r + 0.1 });
			}
		} else {
			const r = Math.min(F.tin.r, F.tin.h / 2);
			const q = xform(m, [0, F.tin.h / 2, 0]);
			out.push({ x: q[0], z: q[2], r: r + 0.04, top: q[1] + r + 0.1 });
		}
	}
	return out;
}
/** The parts held or fitted as balls along them, for the collide check: [part, centre, radius]. */
export function worksBalls(sim: Sim): { part: string; p: V3; r: number; held: boolean }[] {
	const w = sim.works;
	const out: { part: string; p: V3; r: number; held: boolean }[] = [];
	PARTS.forEach((p, k) => {
		const m = placeOf(w, k);
		const held = w.at[k] === AT.held;
		if (p.name === 'post') for (let y = 0.05; y < F.len; y += 0.06) out.push({ part: p.name, p: xform(m, [0, y, 0]), r: F.r, held });
		else if (p.name === 'tray') for (const x of [-0.12, 0, 0.12]) for (const z of [-0.07, 0.07]) out.push({ part: p.name, p: xform(m, [x, F.tray.t / 2, z]), r: F.tray.t / 2, held });
		else if (p.name === 'mast') for (let y = 0.05; y < SP.len; y += 0.06) out.push({ part: p.name, p: xform(m, [0, y, 0]), r: SP.r, held });
		else if (p.name === 'vane') for (const b of VANE_BALLS) out.push({ part: p.name, p: xform(m, b.p), r: b.r, held });
		else if (p.name === 'baffle') for (const b of BAFFLE_BALLS) out.push({ part: p.name, p: xform(m, b.p), r: b.r, held });
		else if (p.name === 'roofPost') for (let y = 0.06; y < RF.len; y += 0.07) out.push({ part: p.name, p: xform(m, [0, y, 0]), r: RF.r, held });
		else if (p.name === 'roofBrace') for (const b of BRACE_BALLS) out.push({ part: p.name, p: xform(m, b.p), r: b.r, held });
		else if (p.name === 'roofSheet') for (const b of SHEET_BALLS) out.push({ part: p.name, p: xform(m, b.p), r: b.r, held });
		else out.push({ part: p.name, p: xform(m, [0, F.tin.h / 2, 0]), r: Math.min(F.tin.r, F.tin.h / 2), held });
	});
	return out;
}

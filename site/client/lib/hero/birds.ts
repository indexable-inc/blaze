/**
 * The clearing's two birds as they move: the robin on the hung wire (bird 0, `BONE.birdA`) and the grey tit on the
 * catwalk's rail (bird 1, `BONE.birdB`). One home for where a bird is and what its body, head, wings, tail and feet do
 * at a second, in closed form: the story's steps (story.ts `frameOf`, 12 a second) and the smooth clock (sky.ts
 * `ambient`, every frame drawn) both call `birdBones`, so a wingbeat is drawn at the screen's rate, not the story's.
 *
 * A bird's day is a list of legs (`Leg`): it sits at a spot until a leg starts, flies or hops it, and sits at the leg's
 * end. The daily trips (twice a day each leaves its perch for a while and comes back) are a function of the second
 * alone; what the Sim asks of a bird (`BirdMove`: the fox came too close, it reared up at a perched bird) is spliced
 * in from the Sim's list, so a frame is still a function of the Sim's state at that second.
 *
 * The wingbeat. Robins and tits beat at about 15 to 25 Hz, at or past what a 60 Hz screen can show, so the beat is
 * not a sine sampled by the frame (a 20 Hz sine sampled at 60 Hz is three arbitrary poses that drift and alias): it is
 * a set of key poses, one held for each 1/60 s (`KEY_HZ`), chosen by the frame's sixtieth of a second counted from the
 * leg's start. The robin's cycle is four keys (15 Hz): top and extended, bottom and extended (the fast downstroke,
 * one key), then the upstroke with the hand flexed back and the wing part folded, low and high. The tit's is three
 * (20 Hz): top, bottom, and one flexed upstroke key. A 30 Hz screen sees every other key: the robin's still alternates
 * extended-high with flexed-low (a beat); the tit's three come round in turn. The body bobs against the stroke (up as
 * the downstroke ends), and the head is held steady: it follows the neck's place, not the bob, the pitch or the bank.
 *
 * Bounding flight: a burst of whole wingbeats, then the wings tucked in a short ballistic dip, again and again. The
 * path's rise and fall follows those phases exactly: with the burst `Tf` and the dip `Tb` long, the bird falls under
 * gravity through the dip (vertical speed +V to -V, V = g Tb / 2) and the burst's lift turns -V back into +V, so a
 * period ends where it began (`bounce`). The tit bounds deeply (four beats, a sixth of a second tucked); the robin
 * flies flatter (four beats, a twelfth tucked).
 *
 * Takeoff: a crouch (and a turn to the way it will go), a jump, rapid deep beats with the tail down and fanned.
 * Landing: a swoop up to the perch, the body pitched up, the wings spread wide and twisted up as air brakes, the tail
 * fanned and down, the feet forward, a few quick braking beats, then the wings fold and the bird settles with a bob.
 * A turn in flight banks the body (the bank of a coordinated turn, from the path's own curvature and speed).
 */
import { Math } from './dmath';
import { type M4, type V3, about, add, chain, clamp, lerp, mul, rotX, rotY, rotZ, scale, smooth, sub, translate, xform } from './math';
import { poolAt } from './water';
import { BONE, CATWALK, PLACES, WALK, solidAt, soilAt } from './world';
import { BLOCK, BOUT_AT, CATCH_AT, ROUND, WORMS, type WetAt, type Worm, boutSpan, boutWorm, cycleAt, inBout, siteOf, wormOut, wormsNear } from './worms';

/** The rate of the drawn wingbeat's keys, per second: one key a frame on a 60 Hz screen. */
export const KEY_HZ = 60;
const G = 9.8;

/** Where a bird sits and which way it faces (its body's +x: `yaw` turns it about y, as `rotY` does). */
export type Spot = {
	at: V3;
	yaw: number;
	/** Feet on the ground (it stands up on its legs over them, `STAND`). */
	ground?: boolean;
	/** Clinging: tipped this far about its own z onto what it grips (a quarter turn, head down a post's side). */
	tilt?: number;
	/** On the robot (its aerial or palm), or the feeder's tray (projects.ts): on its feet there, not on the ground (no fox stalks it). */
	on?: 'robot' | 'feeder';
};
/**
 * What the Sim asks of a bird at second `at` (behave.ts `Sim.birdMoves`, newest last; story.ts hands them to the
 * frame). `flush`: up and away from a threat at `from` (the fox), to the safest spot it knows, where it scolds; it
 * comes home later. `hop`: a hop on its perch (to `to`, or a little along). `flutter`: up off its perch, a few beats
 * and back down (to `to`, or where it was). `visit`: down to the ground at `to` (a crumb by the robot), facing `yaw`,
 * pecking there `stay` seconds, and home. A move while the bird is in the air is ignored; one while it is on its feet
 * (running, at a worm, picking) cuts that short where it is.
 */
/**
 * What the Sim has a bird do at second `at`: `flush` (up and away from a threat at `from`, to a safe spot), `hop`,
 * `flutter`, `visit` (down to `to` for `stay` seconds of pecks, and home), `forage` (the robin: a bout on the
 * ground now, `stay` seconds, a minute if not said: for a stalk on demand), `perch` (onto `to`, sat `stay` seconds
 * looking round, and home). `on` `robot`: `to` is on the robot (its palm for a `visit`, its aerial for a
 * `perch`), and the Sim keeps it there as the robot sways (behave.ts `Sim.stepTrust`): the bird rides it.
 */
export type BirdMove = { bird: number; at: number; kind: 'flush' | 'hop' | 'flutter' | 'visit' | 'forage' | 'perch'; from?: V3; to?: V3; yaw?: number; stay?: number; on?: 'robot' | 'feeder' };
/**
 * One leg of a bird's day: from a spot to a spot, starting at `t0`, `dur` seconds long. On the ground or the ivy:
 * `run` (a dash on its legs), `eat` (the robin at its `worm`: `EAT`), `pick` (pecks at the ivy or a crumb). `cut`: the
 * Sim put it up at that second, at `stop`.
 */
export type Leg = {
	kind: 'fly' | 'hop' | 'flutter' | 'run' | 'eat' | 'pick';
	t0: number;
	dur: number;
	from: Spot;
	to: Spot;
	takeoff: boolean;
	landing: boolean;
	arc: number;
	bend: number;
	flush: boolean;
	cut?: number;
	stop?: Spot;
	worm?: Worm;
};

/**
 * A wing's pose: the arm's elevation (up is +), sweep (back is +) and twist (leading edge up is +), the whole wing's
 * pitch (its tip down is +), the hand's flex back and droop at the wrist, and its reach: how far the primaries are
 * fanned out past the wrist, 1 folded (stacked under one another, as actors.ts draws the hand) to `SPREAD` open.
 */
type Wing = { up: number; sweep: number; twist: number; pitch: number; flex: number; droop: number; reach: number };
/**
 * The open hand's reach: the spread wing then spans 1.63 times the bird's length (0.66 against 0.41, beak to tail tip,
 * measured on actors.ts's mesh), as a robin's or a tit's does, the hand 65% of the wing; drawn as built (1), the hand
 * alone, it spanned 1.33 times, a short paddle.
 */
const SPREAD = 1.6;
const wing = (up: number, sweep: number, twist: number, flex: number, droop: number, pitch = 0, reach = SPREAD): Wing => ({ up, sweep, twist, pitch, flex, droop, reach });
/**
 * Folded against the flank, as it sits: swept back along the body, turned past on edge so it lies on the upper flank
 * (the trailing edge out over the belly's curve), the whole wing tilted tip up and the hand drooped in at the wrist so the
 * primaries cross over the rump. Fitted (scratch foldfit) to lie just outside the body's egg everywhere, as the old
 * painted wing did (no more than 0.102 m out from the middle).
 */
const FOLD = wing(1.85, 1.65, 0, 0.1, -0.45, -0.2, 1);
/** A flick: the folded wing dropped a little out from the flank and back (with a hop, or a robin's fidget). */
const FLICK = wing(1.4, 1.45, 0, 0.1, -0.25, -0.1, 1.1);
const mixWing =(a: Wing, b: Wing, k: number): Wing => ({ up: lerp(a.up, b.up, k), sweep: lerp(a.sweep, b.sweep, k), twist: lerp(a.twist, b.twist, k), pitch: lerp(a.pitch, b.pitch, k), flex: lerp(a.flex, b.flex, k), droop: lerp(a.droop, b.droop, k), reach: lerp(a.reach, b.reach, k) });

type Kind = {
	/** The cruising wingbeat's keys, one each 1/60 s, and the body's bob at each (metres, up). */
	keys: Wing[];
	bob: number[];
	/** Takeoff's deeper beat, the same number of keys. */
	deep: Wing[];
	/** Whole beats in a burst, and the tucked dip after it, in keys. */
	beats: number;
	dip: number;
	/** Metres a second in level flight. */
	speed: number;
	/** How far off a grounded or perched bird lets a threat come (its flight-initiation distance, metres), calm and alert. */
	fid: [number, number];
};
const ROBIN: Kind = {
	keys: [wing(1.0, -0.05, 0.1, 0.05, -0.1), wing(-0.72, 0, -0.15, 0.05, 0.15), wing(-0.3, 0.35, 0.2, 1.2, 0.5, 0, 1.25), wing(0.55, 0.25, 0.25, 0.8, 0.35, 0, 1.35)],
	bob: [-0.005, 0.006, 0.003, -0.002],
	deep: [wing(1.35, -0.1, 0.15, 0, -0.15), wing(-1.05, 0.05, -0.2, 0.05, 0.2), wing(-0.5, 0.4, 0.25, 1.3, 0.55, 0, 1.25), wing(0.75, 0.3, 0.3, 0.9, 0.4, 0, 1.35)],
	beats: 4,
	dip: 5,
	speed: 6.5,
	fid: [2.2, 3.4],
};
const TIT: Kind = {
	keys: [wing(1.05, -0.05, 0.1, 0.05, -0.1), wing(-0.78, 0, -0.15, 0.05, 0.15), wing(0.2, 0.3, 0.25, 1.1, 0.45, 0, 1.3)],
	bob: [-0.005, 0.006, 0.001],
	deep: [wing(1.35, -0.1, 0.15, 0, -0.15), wing(-1.05, 0.05, -0.2, 0.05, 0.2), wing(0.15, 0.35, 0.3, 1.2, 0.5, 0, 1.3)],
	beats: 4,
	dip: 10,
	speed: 6,
	fid: [1.8, 3],
};
export const BIRD_KINDS = [ROBIN, TIT] as const;
/** The birds by name, in their order (a still's `follow`). */
export const BIRD_NAMES = ['robin', 'tit'] as const;
export type BirdName = (typeof BIRD_NAMES)[number];
/** The landing's braking beat: wings spread wide, forward and twisted up; two keys, two sixtieths each. */
const BRAKE = [wing(0.8, -0.4, 0.75, 0, -0.1), wing(0.05, -0.5, 0.95, 0.15, 0.1)];

/** The bones of each bird: body, head, then the arm and hand of the left (-z) and right (+z) wing, the tail, the feet. */
export const BIRD_BONES = [
	{ body: BONE.birdA, head: BONE.birdAHead, armL: BONE.birdAArmL, handL: BONE.birdAHandL, armR: BONE.birdAArmR, handR: BONE.birdAHandR, tail: BONE.birdATail, feet: BONE.birdAFeet },
	{ body: BONE.birdB, head: BONE.birdBHead, armL: BONE.birdBArmL, handL: BONE.birdBHandL, armR: BONE.birdBArmR, handR: BONE.birdBHandR, tail: BONE.birdBTail, feet: BONE.birdBFeet },
] as const;

// ---- the body's parts, in the bird's own frame (forward +x, up +y, right +z; the feet on the perch at the origin) ----
// actors.ts `bird` builds the mesh to these; the poses turn about them.
/** The shoulder of the wing on side `s` (-1 left, +1 right), and the wrist on its leading edge, with the wing spread. */
export const SHOULDER = (s: number): V3 => [0.04, 0.148, s * 0.08];
export const WRIST = (s: number): V3 => [0.04 + 0.012, 0.148, s * (0.08 + 0.088)];
/** The hand's tip as built (actors.ts `HAND`'s farthest point); its bone fans it out by the pose's reach. */
export const WING_TIP = (s: number): V3 => [0.04 - 0.027, 0.148, s * (0.08 + 0.19)];
/** Where the tail joins the body, and the hips. */
export const TAIL_ROOT: V3 = [-0.07, 0.095, 0];
export const HIP: V3 = [0.005, 0.036, 0];
/** The neck: the head turns about it, and it is the point the head holds steady in flight. */
export const NECK: V3 = [0.02, 0.17, 0];
/** The body's middle: it pitches and banks about it. */
const MID: V3 = [0, 0.1, 0];
/** The point between the eyes, for whoever looks at a bird (a still's `follow`, a fox's gaze). */
export const BIRD_EYE: V3 = [0.08, 0.19, 0];

/** The beak's tip, in the head's own frame as built (actors.ts: the head at (0.061, 0.178), its beak 0.058 long from 0.06 on). */
export const BEAK: V3 = [0.179, 0.175, 0];

// ---- where the birds go ----
/** Each bird's home: world.ts `PLACES.perches`. */
const home = (i: number): Spot => PLACES.perches[i] ?? { at: [0, 3, 0], yaw: 0 };
/**
 * Where each goes on its daily trip: off the picture, past the wood (bird 0 to the left, bird 1 to the right). Bird 0
 * passes over the tree at (-11.4, -6) high enough that its spread wing tips clear the crown (hero-bird-check).
 */
const AWAY: V3[] = [[-14.5, 8, -6.5], [12, 9, -8.5]];
/**
 * Where a frightened bird goes, high and clear of what walks: the wire, the catwalk's rail at its post, the lamp post's
 * tip (world.ts `props`: 3.4 m tall, leaning 0.11 rad to +x), the rail's other end. Feet on the surface: the rail's
 * top is 2.45 + 1 + its 0.028 radius. The safest is the one farthest from the threat (not the one it left, nor the other bird's home).
 */
export const SAFE: Spot[] = [
	{ at: [-3.72, 2.906, 0.891], yaw: 0.9 },
	{ at: [0.5, 3.48, -0.92], yaw: -0.4 },
	{ at: [-5.2 + 3.4 * Math.sin(0.11), 0.1 + 3.4 * Math.cos(0.11), 2.3], yaw: 0.3 },
	{ at: [-2.0, 3.478, -0.92], yaw: 0.2 },
];
/** The daily trip, in seconds of its round (worms.ts `ROUND`): out at 20, back at 29 (bird 1's round is 19 s on from bird 0's). */
const OUT_AT = 20;
const BACK_AT = 29;
/** Bird `i`'s round `c` starts at this second. */
const roundAt = (i: number, c: number) => c * ROUND - 19 * i;
/** The crouch before a takeoff, the deep beats after, the landing's braking, the fold after it: seconds. */
const CROUCH = 0.12;
const DEEP = 0.32;
const BRAKE_S = 0.36;
const FOLD_S = 0.1;
/** How long a flushed bird stays at its safe spot before it flies home; how long it scolds there once landed. */
const STAY = 11;
const SCOLD_S = 4.4;
/**
 * How high a bird with its feet on the ground (or clinging to a post) holds its body over its feet: its legs straight.
 * Sat on a wire the egg of its body hangs 12 mm below its feet; on the ground that would be in the earth.
 */
const STAND = 0.028;
const CLING = 0.022;

const yawOf = (d: V3) => Math.atan2(-d[2], d[0]);
const fwdOf = (yaw: number): V3 => [Math.cos(yaw), 0, -Math.sin(yaw)];
const flyDur = (a: V3, b: V3, kind: Kind) => 0.5 + Math.hypot(...sub(b, a)) / kind.speed;
const fly = (t0: number, from: Spot, to: Spot, kind: Kind, takeoff: boolean, landing: boolean, flush = false, bend = 0.6): Leg => ({
	kind: 'fly',
	t0,
	dur: flyDur(from.at, to.at, kind) + (takeoff ? CROUCH : 0) + (landing ? 0.35 : 0),
	from,
	to,
	takeoff,
	landing,
	arc: Math.min(1.4, 0.12 * Math.hypot(...sub(to.at, from.at))),
	bend,
	flush,
});
const hash = (n: number) => {
	const x = Math.sin(n * 127.1 + 311.7) * 43758.5453;
	return x - Math.floor(x);
};
/** Where a leg really ends: at its end, or where the Sim cut it short (a flush from the ground). */
const fin = (l: Leg) => l.cut ?? l.t0 + l.dur;
/** The spot a leg leaves its bird at. */
const endOf = (l: Leg) => l.stop ?? l.to;
/** Legs a bird walks, eats or picks on: on its feet, so a threat can still put it up from them. */
const afoot = (l: Leg) => l.kind === 'run' || l.kind === 'eat' || l.kind === 'pick';
/** Feet on something they grip (the ground, a post's side, a rail's underside), not round a perch's top. */
const planted = (s: Spot) => !!s.ground || s.tilt !== undefined;

// ---- on the ground ----
/** The ground under a foot at (x, z): the highest of it under the toes and the heel (on a slab's edge, the slab). */
export function floorAt(x: number, z: number): number {
	let y = soilAt(x, z);
	for (const [dx, dz] of [[0.03, 0], [-0.03, 0], [0, 0.03], [0, -0.03]]) y = Math.max(y, soilAt(x + dx, z + dz));
	return y;
}
/** Open ground a bird may stand and run on: walked ground, clear of what stands by `r`, out of the water at its fullest. */
export function openGround(x: number, z: number, r = 0.2): boolean {
	if (x < WALK.x0 || x > WALK.x1 || z < WALK.z0 || z > WALK.z1) return false;
	if (WALK.out.some((o) => x > o.x0 && x < o.x1 && z > o.z0 && z < o.z1)) return false;
	return !solidAt(x, z, r) && poolAt(x, z, 1) < -0.02 && !underDeck(x, z);
}
/** Under the catwalk's deck (a bird does not fly in under it). */
const underDeck = (x: number, z: number) => x > CATWALK.x0 - 0.3 && x < CATWALK.x1 + 0.3 && z > CATWALK.z0 - 0.3 && z < CATWALK.z1 + 0.35;
const groundSpot = (x: number, z: number, yaw: number): Spot => ({ at: [x, floorAt(x, z), z], yaw, ground: true });

// ---- the robin's worm ----
/**
 * The robin at a worm (an `eat` leg), second by second from its start: it cocks its head to look down with one eye,
 * stabs, has a tug-of-war with it (it leans back, the worm stretches out of its burrow), gulps it down and looks round.
 */
export const EAT = { cock: 0.55, stab: 0.14, tug: 1.5, gulp: 0.7, look: 0.8 } as const;
const EAT_S = EAT.cock + EAT.stab + EAT.tug + EAT.gulp + EAT.look;
/** When in an `eat` leg the beak closes on the worm, the worm comes free, and it is swallowed. */
const GRIP = EAT.cock + EAT.stab;
const FREE = GRIP + EAT.tug;
const GONE = FREE + EAT.gulp;
/** The stab: the body tipped forward over its feet (radians), the head turned down so the beak's tip is just over the ground. */
const STAB_LEAN = -0.6;
const TIP_Y = 0.012;
/** The beak's tip in the bird's own frame (feet at the origin, on the ground), for a lean and a head pitch. */
function tipAt(lean: number, hp: number): V3 {
	const neck = xform(chain(translate(0, STAND, 0), rotZ(lean)), NECK);
	return add(neck, xform(rotZ(hp), sub(BEAK, NECK)));
}
/** The head's pitch at the stab (solved once: the tip `TIP_Y` over the ground), and how far ahead of the feet the tip then is. */
const STAB_HP = (() => {
	let lo = -1.6;
	let hi = 0;
	for (let n = 0; n < 40; n++) {
		const m = (lo + hi) / 2;
		if (tipAt(STAB_LEAN, m)[1] > TIP_Y) hi = m;
		else lo = m;
	}
	return (lo + hi) / 2;
})();
export const REACH = tipAt(STAB_LEAN, STAB_HP)[0];
const RUN = 1.5;

/** A stab at a grub (an `eat` leg with no worm): the cock, the stab, the gulp and the look, no tug. */
const GRUB_S = EAT_S - EAT.tug;
const eatLeg = (t0: number, at: Spot, worm?: Worm): Leg => ({ kind: 'eat', t0, dur: worm ? EAT_S : GRUB_S, from: at, to: at, takeoff: false, landing: false, arc: 0, bend: 0, flush: false, worm });
/** A run from `a` to `b` (x, z) over open ground all the way. */
const openRun = (a: V3, b: V3) => {
	for (let k = 0; k <= 8; k++) if (!openGround(lerp(a[0], b[0], k / 8), lerp(a[2], b[2], k / 8))) return false;
	return true;
};

const approaches = new Map<string, { L: V3; S: V3; R: V3; yaw: number; side: V3 } | null>();
/**
 * How the robin comes at worm `w` in its round `c`: from `L`, open ground about a metre off, in runs to `S`, its
 * beak's reach from the place it takes the worm by (a little short of its head), clear of the worm's body; after it, a
 * run off to `R`. Null when there is no clear way in.
 */
function approachOf(c: number, w: Worm) {
	const key = `${c}:${w.k}:${w.j}`;
	const had = approaches.get(key);
	if (had !== undefined) return had;
	let got: { L: V3; S: V3; R: V3; yaw: number; side: V3 } | null = null;
	const d = fwdOf(w.yaw);
	const G: V3 = [w.at[0] + d[0] * w.len * 0.8, 0, w.at[2] + d[2] * w.len * 0.8];
	for (let n = 0; n < 10 && !got; n++) {
		const a = (hash(c * 7.1 + n * 1.3 + w.k) + n / 10) * 2 * Math.PI;
		const far = 0.9 + 0.35 * hash(c * 3.3 + n);
		const L: V3 = [G[0] + far * Math.cos(a), 0, G[2] + far * Math.sin(a)];
		const u = sub(G, L);
		const ul = Math.hypot(u[0], u[2]);
		const uh: V3 = [u[0] / ul, 0, u[2] / ul];
		const S: V3 = [G[0] - uh[0] * REACH, 0, G[2] - uh[2] * REACH];
		const along = clamp(((S[0] - w.at[0]) * d[0] + (S[2] - w.at[2]) * d[2]) / w.len);
		if (Math.hypot(S[0] - w.at[0] - d[0] * w.len * along, S[2] - w.at[2] - d[2] * w.len * along) < 0.07) continue;
		const side: V3 = [-uh[2], 0, uh[0]];
		const R: V3 = [S[0] - uh[0] * 0.35 + side[0] * 0.3, 0, S[2] - uh[2] * 0.35 + side[2] * 0.3];
		if (openRun(L, S) && openGround(R[0], R[2])) got = { L, S, R, yaw: yawOf(uh), side };
	}
	if (approaches.size > 500) approaches.clear();
	approaches.set(key, got);
	return got;
}

/**
 * The robin's search of the ground from `at`, from second `t` to about `until`: short runs (a few tens of
 * centimetres) and dead stops between, upright and looking, now and then a stab at a grub, this way and that within a
 * metre or so of `around`; then to `target` (x, z) if one is given, by `until`: in runs, or (when it is more than
 * a couple of metres off, or no run gets there) a flit, searching where it is till then. Pushes its legs onto `legs`
 * and says where and when it ends (null: it could not get to `target`).
 */
function search(legs: Leg[], t: number, at: Spot, until: number, around: V3, target: V3 | null, seed: number): { t: number; at: Spot } | null {
	const far = target !== null && Math.hypot(target[0] - at.at[0], target[2] - at.at[2]) > 1.8;
	if (far) {
		around = at.at;
		until -= 3;
	}
	let goal: V3 = around;
	let homing = false;
	for (let k = 0; k < 80 && t < until - 0.4; k++) {
		const h = (n: number) => hash(seed * 1.37 + k * 7.9 + n);
		const toT = target ? Math.hypot(target[0] - at.at[0], target[2] - at.at[2]) : 0;
		if (homing && toT < 0.02) break;
		// (Home on the target once the time left is short for the way left, at about a third of a metre a second.)
		homing ||= target !== null && !far && toT / 0.33 > (until - t) * 0.7;
		if (homing && target) goal = target;
		else if (k % 3 === 0 || Math.hypot(goal[0] - at.at[0], goal[2] - at.at[2]) < 0.1) {
			const a = h(1) * 2 * Math.PI;
			const r = 0.3 + 0.8 * h(2);
			goal = [around[0] + r * Math.cos(a), 0, around[2] + r * Math.sin(a)];
		}
		const g = Math.hypot(goal[0] - at.at[0], goal[2] - at.at[2]);
		const aim = Math.atan2(goal[2] - at.at[2], goal[0] - at.at[0]);
		let to: V3 | null = null;
		for (let n = 0; n < 9 && !to; n++) {
			const a = aim + (n % 2 ? 1 : -1) * Math.ceil(n / 2) * (homing ? 0.45 : 0.7);
			const step = n === 0 ? Math.min(g, homing ? 0.6 : 0.22 + 0.36 * h(n + 20)) : 0.3;
			const q: V3 = [at.at[0] + step * Math.cos(a), 0, at.at[2] + step * Math.sin(a)];
			if (step > 0.04 && openRun(at.at, q) && Math.hypot(q[0] - home(0).at[0], q[2] - home(0).at[2]) < 4.6) to = q;
		}
		if (!to) {
			goal = around;
			continue;
		}
		const r = runLeg(t, at, groundSpot(to[0], to[2], yawOf(sub(to, at.at))));
		legs.push(r);
		at = r.to;
		t = r.t0 + r.dur + 0.5 + 0.8 * h(40);
		// A grub: a third of the stops (not on the way in to a target).
		if (!homing && h(41) < 0.33 && t + GRUB_S < until - 0.4) {
			legs.push(eatLeg(t, at));
			t += GRUB_S + 0.3;
		}
	}
	if (target && Math.hypot(target[0] - at.at[0], target[2] - at.at[2]) > 0.02) {
		const to = groundSpot(target[0], target[2], yawOf(sub(target, at.at)));
		let l: Leg | null = !far && openRun(at.at, target) ? runLeg(t, at, to) : null;
		// (A flit: low, or swung out round what is in the way, or up over it.)
		for (const [bend, arc] of [[0.2, 0], [0.9, 0], [-0.9, 0], [0.2, 1.3]] as const) {
			if (l) break;
			const flit = fly(t, at, to, ROBIN, true, true, false, bend);
			flit.arc = Math.max(flit.arc, arc);
			if (clearFlit(flit)) l = flit;
		}
		if (!l) return null;
		legs.push(l);
		[t, at] = [l.t0 + l.dur + 0.4, to];
	}
	return { t, at };
}

/** Where the robin may come down on the lawn about second `t`: open ground half a metre off one of the worms' places, its flight from home clear. */
function lawnSpot(t: number, seed: number): Spot | null {
	for (let n = 0; n < 3 * WORMS; n++) {
		const k = (n + Math.floor(hash(seed) * WORMS)) % WORMS;
		const s = siteOf(k, cycleAt(k, t));
		if (!s) continue;
		const a = hash(seed + n * 3.1) * 2 * Math.PI;
		const x = s.at[0] + 0.5 * Math.cos(a);
		const z = s.at[2] + 0.5 * Math.sin(a);
		if (!openGround(x, z, 0.25)) continue;
		const spot = groundSpot(x, z, a + Math.PI);
		if (clearFlight(fly(t, home(0), spot, ROBIN, true, true, false, 0.25))) return spot;
	}
	return null;
}

/**
 * Down from home to `D` at `t`, a search of the ground till `until` (with a worm a round in `worms`, each by its
 * approach), back to `D` and up home. Null when the way up is not clear or it would not be home by `by`.
 */
function groundBout(t: number, D: Spot, worms: { c: number; w: Worm }[], until: number, by: number, seed: number): Leg[] | null {
	const h = home(0);
	const legs: Leg[] = [];
	const down = fly(t, h, D, ROBIN, true, true, false, 0.25);
	legs.push(down);
	t = down.t0 + down.dur + 0.6 + 0.4 * hash(seed * 5.7);
	let at = D;
	for (const { c, w } of worms) {
		const ap = approachOf(c, w);
		if (!ap) continue;
		// (On to its way in by the round's third second, searching about it as it goes; its runs at the worm, the worm, a run off.)
		const mark = legs.length;
		const s = search(legs, t, at, Math.max(t + 0.5, c * ROUND + 3.2), ap.L, ap.L, seed + c);
		if (!s || s.t > c * ROUND + BOUT_AT + CATCH_AT - 4) {
			legs.length = mark;
			continue;
		}
		[t, at] = [s.t, { ...s.at, yaw: ap.yaw }];
		const jig = (f: number, k: number): Spot => groundSpot(lerp(ap.L[0], ap.S[0], f) + ap.side[0] * 0.08 * (hash(c + k) - 0.5), lerp(ap.L[2], ap.S[2], f) + ap.side[2] * 0.08 * (hash(c + k) - 0.5), ap.yaw);
		for (const [k, f] of [[1, 0.42], [2, 0.76], [3, 1]] as const) {
			const to = f === 1 ? groundSpot(ap.S[0], ap.S[2], ap.yaw) : jig(f, k);
			const r = runLeg(t, at, to);
			legs.push(r);
			at = to;
			t = r.t0 + r.dur + (f === 1 ? 0.35 : 0.55 + 0.45 * hash(c * 9.1 + k));
		}
		legs.push(eatLeg(t, at, w));
		t += EAT_S + 0.3;
		const off = runLeg(t, at, groundSpot(ap.R[0], ap.R[2], yawOf(sub(ap.R, ap.S))));
		legs.push(off);
		[t, at] = [off.t0 + off.dur + 0.8, off.to];
	}
	// Searching about where it is till `until`, and up from there; or, when its way up is not clear there, back to
	// where it came down (it is from there) first.
	const end = Math.max(t + 1, until);
	const mark = legs.length;
	const here = search(legs, t, at, end, at.at, null, seed + 0.7);
	let up = here ? fly(here.t, here.at, h, ROBIN, true, true, false, -0.3) : null;
	if (!up || !clearFlight(up)) {
		legs.length = mark;
		const back = search(legs, t, at, end, at.at, D.at, seed + 0.7);
		if (!back) return null;
		up = fly(back.t, back.at, h, ROBIN, true, true, false, -0.3);
	}
	legs.push(up);
	return up.t0 + up.dur < by && clearFlight(down) && clearFlight(up) ? legs : null;
}

const plans = new WeakMap<WetAt, Map<number, Leg[] | null>>();
/**
 * The robin's bout on the ground in block `b` (worms.ts `boutSpan`), or null. Wet: down at its first round's start,
 * a worm a round (`boutWorm`) with searching between, through all its rounds, home before the last round's daily
 * trip: a minute or two on the lawn. Dry: a short search for grubs, a round.
 */
function boutPlan(b: number, wetAt: WetAt): Leg[] | null {
	let m = plans.get(wetAt);
	if (!m) {
		m = new Map();
		plans.set(wetAt, m);
	}
	const had = m.get(b);
	if (had !== undefined) return had;
	let got: Leg[] | null = null;
	const span = boutSpan(b * BLOCK, wetAt);
	if (span) {
		const t0 = span.c0 * ROUND + BOUT_AT;
		const last = span.c0 + span.n - 1;
		const worms: { c: number; w: Worm }[] = [];
		for (let c = span.c0; c <= last; c++) {
			const w = boutWorm(c, wetAt);
			if (w) worms.push({ c, w });
		}
		// It comes down where its first worm's way in starts, or on the lawn.
		const first = worms.length && worms[0].c === span.c0 ? approachOf(span.c0, worms[0].w) : null;
		const L = first ? groundSpot(first.L[0], first.L[2], first.yaw) : null;
		const D = L && clearFlight(fly(t0, home(0), L, ROBIN, true, true, false, 0.25)) ? L : lawnSpot(t0, b * 3.3);
		const until = span.wet ? last * ROUND + 12 : t0 + 8 + 6 * hash(b * 1.7);
		if (D) got = groundBout(t0, D, worms, until, last * ROUND + OUT_AT - 1, b * 13.7);
	}
	if (m.size > 200) m.clear();
	m.set(b, got);
	return got;
}
/** On the ground already (`at`): a search till `until`, then up home from where it stands, or from a clear place near. */
function searchHome(t: number, at: Spot, until: number, seed: number): Leg[] | null {
	const legs: Leg[] = [];
	const s = search(legs, t, at, until, at.at, null, seed);
	if (!s) return null;
	const up = fly(s.t, s.at, home(0), ROBIN, true, true, false, -0.3);
	if (!clearFlight(up)) return null;
	legs.push(up);
	return legs;
}
/** A flight to or from the ground that keeps well clear of what stands (its wings out by 0.4 m over everything's footprint and top). */
function clearFlight(l: Leg): boolean {
	for (let k = 1; k < 24; k++) {
		const p = pathAt(l, l.t0 + CROUCH + ((l.dur - CROUCH) * k) / 24, null);
		const s = solidAt(p[0], p[2], 0.4);
		if (s && s.h > p[1] - 0.4) return false;
	}
	return true;
}
/** A flit from ground to ground that keeps its body over and off what it passes (its ends are open ground already). */
function clearFlit(l: Leg): boolean {
	for (let k = 1; k < 24; k++) {
		const p = pathAt(l, l.t0 + CROUCH + ((l.dur - CROUCH) * k) / 24, null);
		const s = solidAt(p[0], p[2], 0.3);
		if (s && s.h > p[1] - 0.12) return false;
	}
	return true;
}
const runLeg = (t0: number, from: Spot, to: Spot): Leg => ({ kind: 'run', t0, dur: 0.12 + Math.hypot(to.at[0] - from.at[0], to.at[2] - from.at[2]) / RUN, from, to, takeoff: false, landing: false, arc: 0, bend: 0, flush: false });

// ---- the tit in the ivy ----
/** Where the catwalk's posts stand (world.ts `ivySolids`: five, the rail's length apart in quarters). */
const postX = (k: number) => CATWALK.x0 + (k / 4) * (CATWALK.x1 - CATWALK.x0);
/** The ivy's thickness on the posts and rails: the tit's feet grip the leaves, over the iron. */
const IVY = 0.014;
/**
 * A spot clinging to post `k`'s front, head down (its back to the eye): feet on the ivy over the post's face at
 * height `y`, the body tipped a quarter turn down over them (`tilt`).
 */
const postSpot = (k: number, y: number): Spot => ({ at: [postX(k), y, CATWALK.z1 + 0.03 + IVY], yaw: -Math.PI / 2, tilt: -Math.PI / 2 });
/** Picking along the ivy, quick pecks: seconds a peck. */
const PECK = 0.32;
const picks = new Map<number, Leg[] | null>();
/**
 * The tit's bout in its round `c` (in most rounds): from its post's top to the ivy on a post below the rail, head down,
 * picking; a hop down the post; picking; across to the next post, picking there; home.
 */
function titLegs(c: number): Leg[] | null {
	const had = picks.get(c);
	if (had !== undefined) return had;
	let got: Leg[] | null = null;
	if (hash(c * 3.7 + 11) < 0.6) {
		const h = home(1);
		const k = 1 + Math.floor(hash(c * 1.9) * 3);
		const y0 = 3.26 + 0.06 * hash(c * 2.3);
		const A = postSpot(k, y0);
		const A2 = postSpot(k, y0 - 0.1);
		const B = postSpot(k === 3 ? 2 : k + 1, 3.2 + 0.1 * hash(c * 4.7));
		const legs: Leg[] = [];
		let t = roundAt(1, c) + 2 + hash(c * 5.3);
		const go = (from: Spot, to: Spot) => {
			// (Out in front of the rail and the posts, never along them: bent toward the eye.)
			const l = fly(t, from, to, TIT, true, true, false, 0.35 * Math.sign(to.at[0] - from.at[0]));
			l.arc = Math.min(l.arc, 0.12);
			legs.push(l);
			t = l.t0 + l.dur;
		};
		const pick = (at: Spot, s: number) => {
			legs.push({ kind: 'pick', t0: t, dur: s, from: at, to: at, takeoff: false, landing: false, arc: 0, bend: 0, flush: false });
			t += s;
		};
		go(h, A);
		pick(A, 1.8 + 0.8 * hash(c * 6.1));
		legs.push({ kind: 'hop', t0: t, dur: 0.24, from: A, to: A2, takeoff: false, landing: true, arc: 0.03, bend: 0, flush: false });
		t += 0.24 + 0.15;
		pick(A2, 1.4 + 0.8 * hash(c * 6.7));
		go(A2, B);
		pick(B, 1.8 + 0.8 * hash(c * 7.3));
		go(B, h);
		if (t < roundAt(1, c) + OUT_AT - 1) got = legs;
	}
	if (picks.size > 500) picks.clear();
	picks.set(c, got);
	return got;
}

/**
 * How long a move of the Sim's still counts, s: longer than the longest bout (a flush ends it, a `forage` is one), so
 * that one is never undone half way. The Sim keeps its moves as long (behave.ts `moveBird`).
 */
export const MOVES_S = 180;
/**
 * The legs of bird `i`'s day round second `time`: its daily trips and bouts (how wet it is, `wetAt`, says whether
 * the robin's worm is up), then the Sim's `moves` (of the last `MOVES_S`) spliced in, from the rounds they fall in.
 */
export function birdLegs(i: number, time: number, wetAt: WetAt, moves: readonly BirdMove[] = []): Leg[] {
	const kind = BIRD_KINDS[i];
	const h = home(i);
	const away: Spot = { at: AWAY[i], yaw: yawOf(sub(AWAY[i], h.at)) };
	const roundOf = (s: number) => Math.floor((s + 19 * i) / ROUND);
	const c0 = roundOf(time);
	let first = c0 - 1;
	for (const m of moves) if (m.bird === i && m.at <= time && m.at >= time - MOVES_S) first = Math.min(first, roundOf(m.at) - 1);
	let legs: Leg[] = [];
	for (let c = first; c <= c0; c++) {
		const tc = roundAt(i, c);
		if (i === 0) {
			// (A bout's legs, once for its block; its rounds but the last have no daily trip.)
			const plan = boutPlan(Math.floor(c / BLOCK), wetAt);
			if (plan && !legs.includes(plan[0])) legs.push(...plan);
			const span = plan ? boutSpan(c, wetAt) : null;
			if (span && c < span.c0 + span.n - 1) continue;
		} else {
			const bout = titLegs(c);
			if (bout) legs.push(...bout);
		}
		legs.push(fly(tc + OUT_AT, h, away, kind, true, false, false, i ? -0.8 : 0.8));
		legs.push(fly(tc + BACK_AT, { at: away.at, yaw: yawOf(sub(h.at, away.at)) }, h, kind, false, true, false, i ? 0.9 : -0.9));
	}
	legs.sort((a, b) => a.t0 - b.t0);
	for (const m of [...moves].sort((a, b) => a.at - b.at)) {
		if (m.bird !== i || m.at > time || m.at < time - MOVES_S) continue;
		const now = where(legs, h, m.at);
		// (In the air it pays no heed, but to a flush as it comes down to the ground: it pulls up and away where it is.
		// On its feet, running or eating or picking, it is cut short where it is.)
		const landing = now.leg !== null && now.leg.kind === 'fly' && now.leg.landing && !!now.leg.to.ground;
		if (now.leg && !afoot(now.leg) && !(landing && m.kind === 'flush')) continue;
		let from = now.spot;
		if (now.leg) {
			const l = now.leg;
			from = landing ? spotOn(l, m.at) : { ...spotOn(l, m.at), ground: l.from.ground, tilt: l.from.tilt };
			legs = legs.map((x) => (x === l ? { ...l, cut: m.at, stop: from } : x));
		}
		let extra: Leg[];
		if (m.kind === 'flush') {
			const threat = m.from ?? from.at;
			const far = (s: Spot) => Math.hypot(s.at[0] - threat[0], s.at[2] - threat[2]);
			const choice = SAFE.filter((s) => Math.hypot(...sub(s.at, from.at)) > 0.5 && Math.hypot(...sub(s.at, home(1 - i).at)) > 0.3).sort((a, b) => far(b) - far(a))[0] ?? h;
			const to: Spot = { at: choice.at, yaw: yawOf(sub(threat, choice.at)) };
			const out = fly(m.at, from, to, kind, !landing, true, true, i ? -0.5 : 0.5);
			extra = [out];
			const sameHome = Math.hypot(...sub(to.at, h.at)) < 0.3;
			if (!sameHome) extra.push(fly(out.t0 + out.dur + STAY, to, h, kind, true, true));
		} else if (m.kind === 'forage') {
			// A bout on the ground now (`stay` seconds, a minute if not said): down to the lawn, or on from where it is on it.
			const stay = Math.min(m.stay ?? 60, MOVES_S - 30);
			const D = from.ground ? from : lawnSpot(m.at, m.at * 0.37);
			const bout = D ? (from.ground ? searchHome(m.at, D, m.at + stay, m.at * 0.53) : groundBout(m.at, D, [], m.at + stay, m.at + stay + 20, m.at * 0.53)) : null;
			if (!bout) continue;
			extra = bout;
		} else if (m.kind === 'visit') {
			// Down to a crumb (on the ground by the robot, or on its palm): a flight there, its pecks, a flight home.
			const to: Spot = { at: m.to ?? from.at, yaw: m.yaw ?? from.yaw, ground: true, on: m.on };
			const there = visitFlight(m.at, from, to, kind);
			const s = m.stay ?? 1.4;
			const eat: Leg = { kind: 'pick', t0: there.t0 + there.dur + 0.25, dur: s, from: to, to, takeoff: false, landing: false, arc: 0, bend: 0, flush: false };
			extra = [there, eat, m.on ? robotHome(eat.t0 + s + 0.3, to, h, kind) : fly(eat.t0 + s + 0.3, to, h, kind, true, true, false, -0.2)];
		} else if (m.kind === 'perch') {
			// Onto the robot's aerial: a flight there, `stay` seconds sat there looking round, a flight home.
			const to: Spot = { at: m.to ?? from.at, yaw: m.yaw ?? from.yaw, ground: true, on: m.on };
			const there = visitFlight(m.at, from, to, kind);
			extra = [there, robotHome(there.t0 + there.dur + (m.stay ?? 4), to, h, kind)];
		} else if (m.kind === 'hop') {
			const to: Spot = m.to ? { at: m.to, yaw: from.yaw } : { at: add(from.at, [0.08 * Math.cos(from.yaw), 0, -0.08 * Math.sin(from.yaw)]), yaw: from.yaw + 0.6 };
			extra = [{ kind: 'hop', t0: m.at, dur: 0.28, from, to, takeoff: false, landing: true, arc: 0.07, bend: 0, flush: false }];
		} else {
			const to: Spot = m.to ? { at: m.to, yaw: from.yaw } : from;
			extra = [{ kind: 'flutter', t0: m.at, dur: 1.0, from, to, takeoff: true, landing: true, arc: 0.55, bend: 0, flush: false }];
		}
		const end = extra[extra.length - 1];
		const until = end.t0 + end.dur;
		// The legs that would start while this is under way, or end it, are given up for this round.
		legs = legs.filter((l) => fin(l) <= m.at + 1e-9 || l.t0 >= until + 1).concat(extra);
		legs.sort((a, b) => a.t0 - b.t0);
		// Each leg starts where the last ended, after it ended (a daily "back" whose "out" was given up is dropped).
		const kept: Leg[] = [];
		let spot = h.at;
		let free = Number.NEGATIVE_INFINITY;
		for (const l of legs) {
			if (l.t0 < free - 1e-6 || Math.hypot(...sub(l.from.at, spot)) > 0.3) continue;
			kept.push(l);
			spot = endOf(l).at;
			free = fin(l);
		}
		legs = kept;
	}
	return legs;
}

/**
 * Home off the robot: up from it well over the line home (`ROBOT_HOME_ARC` at least), so the landing's swoop up to the
 * perch from below stays over what holds it (the robot stands low, a home perch is high).
 */
function robotHome(t0: number, from: Spot, h: Spot, kind: Kind): Leg {
	const l = fly(t0, from, h, kind, true, true, false, -0.2);
	l.arc = Math.max(l.arc, ROBOT_HOME_ARC);
	return l;
}
const ROBOT_HOME_ARC = 0.6;
/** The flight down to a `visit` or a `perch`: low and gently bent. */
function visitFlight(t0: number, from: Spot, to: Spot, kind: Kind): Leg {
	const l = fly(t0, from, to, kind, true, true, false, 0.2);
	l.arc = Math.min(l.arc, 0.5);
	return l;
}
/**
 * The birds and the robot (behave.ts `Sim.stepTrust`): in a quiet spell, once it has held still `settle` seconds, a
 * bird comes to it `odds` of the time (always to a spell asked for, and the tit to a crumb: behave.ts
 * `Robot.palmAt` holds one out only when it could come), if the fox is asleep, or not after a bird and out
 * past the bird's flight distance at ease (`birdFid` at 0, as on the ground with its head down: up on the robot it
 * is out of a pounce); the robin sits on it `sit` seconds (a range, as the spell allows) and is gone `margin` before
 * it moves; the grey tit takes the crumb off its palm in `pecks` seconds, `foot` metres out from it. Put up if the
 * robot moves, or the fox goes after a bird or comes `nearer` than that. Its flights there and home keep `room` metres
 * off what stands. Its feet stand on the top of the robot's mesh within `toes` of them.
 */
export const TRUST = { settle: 1.5, odds: 0.6, sit: [3, 9] as const, margin: 1, pecks: 1.4, foot: 0.03, nearer: 0.5, room: 0.2, toes: 0.015 } as const;
/**
 * How long bird `i`'s flight to `to` on the robot would be at `time` (the Sim asks before a `visit` or `perch` with
 * `on` `robot`), or null if it may not go: it is in the air or just landed (sat, or on its feet at something, as
 * the grey tit picking along the ivy, it may: the move cuts that short where it is), or the flight there or the one
 * home, as `birdLegs` would draw them, passes where `clear` says no (the Sim's test, what stands and the robot as
 * drawn: a ball of radius `room` round its path; within `PERCH_ROOM` of where it leaves or lands, where it stands
 * right on what holds it, its body's ball, `BODY_BALL`). Why not, if `no` is given: `no.why` (`VisitNo`).
 */
export function robotVisitFlight(i: number, time: number, wetAt: WetAt, moves: readonly BirdMove[], to: V3, yaw: number, clear: (p: V3, room: number) => boolean, on: 'robot' | 'feeder' = 'robot', no?: { why: VisitNo }): number | null {
	const refuse = (why: VisitNo) => {
		if (no) no.why = why;
		return null;
	};
	const w = where(birdLegs(i, time, wetAt, moves), home(i), time);
	if (w.leg ? !afoot(w.leg) : w.since < 1) return refuse(w.leg ? 'flying' : 'landed');
	const m: BirdMove = { bird: i, at: time, kind: 'perch', to, yaw, stay: 30, on };
	const legs = birdLegs(i, time + 40, wetAt, [...moves, m]).filter((l) => l.t0 >= time - 1e-6);
	const there = legs[0];
	const back = legs.find((l) => l.kind === 'fly' && l.from.on === on);
	if (!there || !back) return refuse('legs');
	for (const [l, a, b, why] of [[there, there.from.at, to, 'wayThere'], [back, to, back.to.at, 'wayBack']] as const) {
		for (let k = 1; k < 48; k++) {
			const p = pathAt(l, l.t0 + CROUCH + ((l.dur - CROUCH) * k) / 48, null);
			// (Near a perch it stands right on what holds it: there its body, a ball, keeps off it.)
			const near = Math.min(Math.hypot(...sub(p, a)), Math.hypot(...sub(p, b))) < PERCH_ROOM;
			if (near ? !clear([p[0], p[1] + BODY_BALL[0], p[2]], BODY_BALL[1]) : !clear(p, TRUST.room)) return refuse(why);
		}
	}
	return there.dur;
}
/**
 * Why `robotVisitFlight` refused: the bird in the air (`flying`) or just landed (`landed`), no flight there and back
 * drawn (`legs`), or the flight there or home not clear of what stands (`wayThere`, `wayBack`).
 */
export type VisitNo = 'flying' | 'landed' | 'legs' | 'wayThere' | 'wayBack';
/**
 * Whether bird `i`'s visit `m` to the robot keeps its body and wing tips, as drawn, out of the robot all the while it
 * is within `PERCH_ROOM` of where it stands there: coming in, sat, off again, and put up from there by something at
 * each of `threats` (the robot moving, the fox) soon after it lands and halfway through its stay. `room` is the Sim's
 * test, how far a ball of radius r at p is off the robot as it stands now (it is still); each part keeps `ROBOT_GAP`
 * more off it (the robot breathes).
 */
export function robotVisitClear(i: number, wetAt: WetAt, moves: readonly BirdMove[], m: BirdMove, threats: readonly V3[], room: (p: V3, r: number) => number): boolean {
	const all = [...moves, m];
	const to = m.to as V3;
	const legs = birdLegs(i, m.at + 60, wetAt, all).filter((l) => l.t0 >= m.at - 1e-6);
	// (Its flight home off the robot: not the last leg, which may be a round's trip after it is home.)
	const back = legs.find((l) => l.kind === 'fly' && l.from.on === 'robot');
	if (legs.length < 2 || !back) return false;
	const down = fin(legs[0]);
	const up = back.t0;
	const clearFrom = (ms: readonly BirdMove[], t0: number, t1: number) => {
		// (Every move is at t0 or before: the legs for t1 hold for the whole stretch.)
		// (Sat, it barely moves: looked at a tenth of a second apart there, a 40th in the air and coming and going.)
		const ls = birdLegs(i, t1, wetAt, ms);
		for (let t = t0; t <= t1; t += t > down + 0.5 && t < up - 0.3 ? 0.1 : 1 / 40) {
			const p = poseOn(i, ls, t);
			if (Math.hypot(...sub(p.at, to)) > PERCH_ROOM) continue;
			const balls: [V3, number][] = [[xform(p.body, MID), BODY_R], ...([-1, 1] as const).map((s, k): [V3, number] => [xform(p.body, xform(wingMats(s, p.wings[k])[1], WING_TIP(s))), TIP_R])];
			for (const [q, r] of balls) if (room(q, r) < ROBOT_GAP) return false;
		}
		return true;
	};
	if (!clearFrom(all, m.at, fin(back))) return false;
	for (const at of [down + 0.4, (down + up) / 2])
		for (const from of threats) if (at < up && !clearFrom([...all, { bird: i, at, kind: 'flush', from }], at, at + 0.9)) return false;
	return true;
}
/** A bird's body as one ball round `MID`, and a wing tip's, for `robotVisitClear`; how far off the robot each keeps. */
const BODY_R = 0.075;
const TIP_R = 0.01;
const ROBOT_GAP = 0.015;
const PERCH_ROOM = 0.6;
/**
 * Whether bird `i` is about at second `time` and stays about `span` seconds more: sat (not in the air, nor just
 * landed) or on its feet at something near home (the grey tit picking along the ivy), and not away on its daily trip
 * (out at `OUT_AT` of its round, back at `BACK_AT`) at any moment of it. Asked before a bird is offered something on
 * the robot (behave.ts `Robot.palmAt`), so that it may come.
 */
export function birdAbout(i: number, time: number, span: number, wetAt: WetAt, moves: readonly BirdMove[] = []): boolean {
	const legs = birdLegs(i, time + span, wetAt, moves);
	const w = where(legs, home(i), time);
	if (w.leg ? !afoot(w.leg) : w.since < 1) return false;
	const away = (s: Spot) => Math.hypot(...sub(s.at, AWAY[i])) < 0.05;
	return !away(w.spot) && !legs.some((l) => l.t0 < time + span && fin(l) > time && (away(l.from) || away(l.to)));
}
/** A bird's body as one ball over its feet: how high its middle is, and the ball's radius with a little to spare. */
const BODY_BALL = [0.1, 0.08] as const;
/** Where a bird is at `time` along `legs`: the leg it is on (or null), its spot when it sits, and since when it has sat. */
function where(legs: readonly Leg[], h: Spot, time: number): { leg: Leg | null; spot: Spot; since: number; last: Leg | null; flying: boolean } {
	let last: Leg | null = null;
	for (const l of legs) {
		if (l.t0 > time) break;
		last = l;
	}
	if (last && time < fin(last)) return { leg: last, spot: last.from, since: 0, last, flying: true };
	return { leg: null, spot: last ? endOf(last) : h, since: last ? time - fin(last) : 99, last, flying: false };
}

// ---- a leg, in closed form ----
/** Progress along a leg's path at share `u` of its flight: from rest at a takeoff, to rest at a landing. */
const ease = (l: Leg, u: number) => ((l.takeoff && l.landing) || l.kind === 'hop' || l.kind === 'run' ? u * u * (3 - 2 * u) : l.takeoff ? u * u : l.landing ? 1 - (1 - u) * (1 - u) : u);
/** The bounding's height offset at `tt` seconds into the cruise: falls through each dip, lifts through each burst; zero at each period's ends. */
function bounce(kind: Kind, tt: number): number {
	const tf = (kind.beats * kind.keys.length) / KEY_HZ;
	const tb = kind.dip / KEY_HZ;
	const v = (G * tb) / 2;
	const t = ((tt % (tf + tb)) + tf + tb) % (tf + tb);
	return t < tf ? -v * t + (v * t * t) / tf : v * (t - tf) - (G * (t - tf) ** 2) / 2;
}
/** Where on its path a bird on leg `l` is at second `t` (no bob, no bounding). A run keeps its feet on the ground. */
function pathAt(l: Leg, t: number, withBounce: Kind | null): V3 {
	if (l.kind === 'eat' || l.kind === 'pick') return l.from.at;
	const fly0 = l.t0 + (l.takeoff ? CROUCH : 0);
	const u = clamp((Math.min(t, fin(l)) - fly0) / (l.t0 + l.dur - fly0));
	const s = ease(l, u);
	const a = l.from.at;
	const b = l.to.at;
	const d = sub(b, a);
	if (l.kind === 'run') {
		const x = a[0] + d[0] * s;
		const z = a[2] + d[2] * s;
		return [x, floorAt(x, z), z];
	}
	const flat = Math.hypot(d[0], d[2]) || 1;
	const side: V3 = [-d[2] / flat, 0, d[0] / flat];
	// The arc rises fast off a takeoff (the jump); a landing comes in from a little below the perch and swoops up to it
	// (down to the ground, or onto a post's side, it comes straight in).
	const hump = Math.sin(Math.PI * (l.takeoff ? Math.pow(u, 0.8) : u));
	const swoop = l.landing && l.kind === 'fly' && !planted(l.to) ? -Math.min(0.3, 0.05 * flat) * Math.pow(Math.sin(Math.PI * clamp((u - 0.45) / 0.55)), 1.5) : 0;
	const p: V3 = [a[0] + d[0] * s + side[0] * l.bend * Math.sin(Math.PI * s), a[1] + d[1] * s + l.arc * hump + swoop, a[2] + d[2] * s + side[2] * l.bend * Math.sin(Math.PI * s)];
	if (withBounce && l.kind === 'fly') p[1] += bounce(withBounce, t - fly0) * cruise(l, t);
	return p;
}
/** The spot a bird on its feet on leg `l` is at, at `t` (where a cut leaves it). */
const spotOn = (l: Leg, t: number): Spot => ({ at: pathAt(l, t, null), yaw: l.kind === 'run' ? yawOf(sub(l.to.at, l.from.at)) : l.from.yaw });
/** The way a bird on leg `l` is going at `t` (its path's tangent, level), or null when it goes straight up or down. */
function headingOn(l: Leg, t: number): number | null {
	const a = pathAt(l, t - 0.03, null);
	const b = pathAt(l, t + 0.03, null);
	return Math.hypot(b[0] - a[0], b[2] - a[2]) > 1e-4 ? yawOf(sub(b, a)) : null;
}
/** How much of the cruise's bounding a leg has at `t`: none in the takeoff's deep beats or the landing's braking. */
function cruise(l: Leg, t: number): number {
	const tt = t - l.t0 - (l.takeoff ? CROUCH : 0);
	const left = l.t0 + l.dur - t;
	return (l.takeoff ? smooth(DEEP, DEEP + 0.25, tt) : 1) * (l.landing ? smooth(BRAKE_S + 0.05, BRAKE_S + 0.45, left) : 1);
}

/** A bird's pose at a second: its body's and head's frames in the world (from its own frame), and its parts' poses. */
export type BirdPose = {
	/** World from the bird's own frame, for its body, and for its head (held steady in flight). */
	body: M4;
	head: M4;
	/** Where its feet are (the body's origin, or the point they grip) and whether it is in the air. */
	at: V3;
	flying: boolean;
	/** Each wing, left then right. */
	wings: [Wing, Wing];
	tail: { pitch: number; fan: number };
	feet: { swing: number; drop: number };
	/**
	 * Feet that grip what they are on (the ground, a post's side, a rail's underside), legs straight under the body
	 * held over them: world from the feet's own frame as built (birds.ts `birdBones` stretches the legs to it). Null on
	 * a perch's top and in the air (`feet`).
	 */
	grip: M4 | null;
	/** How far gripping feet are up off what they grip, m: a hop where it stands (0 when planted, and when not gripping). */
	lift: number;
	/** On the ground (sat, running, eating, picking): what the fox stalks (`groundBirds`). */
	onGround: boolean;
	/** The head's look about its neck, radians of yaw, and how far it is up (1) or down at the ground (0). */
	look: number;
	headUp: number;
};

const turnTo = (a: number, b: number, k: number) => a + Math.atan2(Math.sin(b - a), Math.cos(b - a)) * k;

/** Bird `i`'s pose at second `time`, given how wet it is (`wetAt`, sky.ts `Weather.wetAt`) and the Sim's moves. */
export function birdPose(i: number, time: number, wetAt: WetAt, moves: readonly BirdMove[] = []): BirdPose {
	return poseOn(i, birdLegs(i, time, wetAt, moves), time);
}
/** Bird `i`'s pose at `time` on `legs` (`birdLegs`'s for then, or for a later time with no move in between). */
function poseOn(i: number, legs: readonly Leg[], time: number): BirdPose {
	const kind = BIRD_KINDS[i];
	const h = home(i);
	const w = where(legs, h, time);
	let wings: [Wing, Wing] = [FOLD, FOLD];
	let tail = { pitch: 0, fan: 1 };
	let feet = { swing: 0, drop: 0 };
	let pos: V3;
	let heading: number;
	let pitch = 0;
	let bank = 0;
	let bob = 0;
	let look = 0;
	// On its feet on what it grips: held up over them (`stand`), tipped onto a post's side or under a rail (`tilt`),
	// leaning over them (`lean`); the head's own roll and pitch (a cock of the head, a stab, a peck), and its bob held
	// out in flight (`steady`).
	let stand = 0;
	let tilt = 0;
	let lean = 0;
	let roll = 0;
	let hp = 0;
	let grip = false;
	let steady = false;
	let headUp = 1;
	let onGround = false;
	const keyAt = (from: number) => Math.floor(time * KEY_HZ + 1e-6) - Math.floor(from * KEY_HZ + 1e-6);
	const standOn = (s: Spot) => (s.ground ? STAND : s.tilt !== undefined ? CLING : 0);
	// The idle look about: a new way every second or so.
	const lookAbout = (rate: number) => {
		const beat = time * rate + i * 0.37;
		const k = Math.floor(beat);
		const u = beat - k;
		const yaw = (hash(k + i * 17) - 0.5) * 2.2;
		const prev = (hash(k - 1 + i * 17) - 0.5) * 2.2;
		return { look: prev + (yaw - prev) * smooth(0, 0.12, u), k, u };
	};
	const l = w.leg;
	if (!l) {
		// ---- sitting ----
		const spot = w.spot;
		pos = spot.at;
		heading = spot.yaw;
		stand = standOn(spot);
		tilt = spot.tilt ?? 0;
		grip = planted(spot);
		onGround = !!spot.ground;
		const since = w.since;
		const last = w.last;
		// Just landed: it faces the way it flew, then turns to the spot's way with a little hop.
		if (last && since < 0.7 && last.kind !== 'hop' && !afoot(last)) {
			const arrived = last.kind === 'fly' && !grip ? (headingOn(last, last.t0 + last.dur - 0.035) ?? spot.yaw) : spot.yaw;
			heading = turnTo(arrived, spot.yaw, smooth(0.25, 0.45, since));
			bob += last.kind === 'fly' && !grip ? 0.04 * Math.sin(Math.PI * clamp((since - 0.25) / 0.2)) : 0;
			// The wings fold from the brake's spread; the body settles from its flare with a bob; the tail bobs.
			const k = smooth(0, FOLD_S, since);
			const spread = BRAKE[0];
			wings = [mixWing(spread, FOLD, k), mixWing(spread, FOLD, k)];
			pitch = 0.85 * (1 - smooth(0, 0.12, since));
			bob += -0.014 * Math.exp(-since / 0.12) * Math.cos(since * 22);
			tail = { pitch: 0.5 * (1 - smooth(0, 0.15, since)) - 0.35 * Math.exp(-since / 0.18) * Math.sin(since * 20) * (i === 0 ? 1 : 0.5), fan: lerp(1.8, 1, smooth(0, 0.2, since)) };
			feet = { swing: 0.6 * (1 - smooth(0, 0.08, since)), drop: 0 };
		}
		// Idle: a look about every second or so, now and then a hop round with a flick of the wings (not clinging); the
		// robin flicks its tail.
		const la = lookAbout(0.9);
		look = la.look;
		if (since > 0.7 && hash(la.k * 3 + i) > 0.6 && spot.tilt === undefined) {
			const hop = Math.sin(Math.PI * clamp(la.u / 0.25));
			bob += hop * 0.06;
			const flick = Math.sin(Math.PI * clamp(la.u / 0.2));
			wings = [mixWing(FOLD, FLICK, flick), mixWing(FOLD, FLICK, flick)];
		}
		if (i === 0 && since > 1) {
			const f = (time * 0.53) % 1;
			tail.pitch -= 0.3 * Math.sin(Math.PI * clamp(f / 0.08)) * (hash(Math.floor(time * 0.53)) > 0.5 ? 1 : 0);
		}
		// Scolding where it fled to: a sharp call again and again, the tail flicked up and the wings flicked with each.
		if (last?.flush && since < SCOLD_S) {
			const f = (since / 1.1) % 1;
			const flick = Math.sin(Math.PI * clamp(f / 0.18)) * (1 - smooth(SCOLD_S - 1, SCOLD_S, since));
			tail.pitch -= 0.45 * flick;
			wings = [mixWing(FOLD, FLICK, flick), mixWing(FOLD, FLICK, flick)];
			bob = Math.min(bob, 0.01);
		}
	} else if (l.kind === 'run') {
		// ---- running: a quick dash on its legs, body low and forward, head up; it stops dead ----
		const t = Math.min(time, fin(l));
		pos = pathAt(l, t, null);
		const way = yawOf(sub(l.to.at, l.from.at));
		heading = turnTo(l.from.yaw, way, smooth(0, 0.1, t - l.t0));
		const u = clamp((t - l.t0) / l.dur);
		bob = 0.008 * Math.abs(Math.sin(Math.PI * (t - l.t0) * 9)) * Math.sin(Math.PI * u);
		pitch = -0.16 * Math.sin(Math.PI * u);
		tail = { pitch: 0.12, fan: 1 };
		feet = { swing: 0, drop: 0 };
		stand = STAND;
		grip = onGround = true;
	} else if (l.kind === 'eat') {
		// ---- at the worm (or a grub: no tug-of-war) ----
		pos = l.from.at;
		heading = l.from.yaw;
		stand = STAND;
		grip = onGround = true;
		const u0 = Math.min(time, fin(l)) - l.t0;
		const u = !l.worm && u0 >= GRIP ? u0 + EAT.tug : u0;
		if (u < EAT.cock) {
			// The head cocked to one side: one eye down at the ground.
			const k = smooth(0, 0.2, u);
			roll = 0.55 * k;
			look = 0.22 * k;
			hp = -0.35 * k;
			lean = -0.12 * k;
			headUp = 1 - 0.6 * k;
		} else if (u < GRIP) {
			// The stab.
			const k = smooth(EAT.cock, GRIP, u);
			roll = 0.55 * (1 - k);
			look = 0.22 * (1 - k);
			hp = lerp(-0.35, STAB_HP, k);
			lean = lerp(-0.12, STAB_LEAN, k);
			headUp = 0.4 * (1 - k);
		} else if (u < FREE) {
			// The tug-of-war: it leans back in jerks, the worm stretched out of its burrow; wings out a little, tail up.
			const v = (u - GRIP) / EAT.tug;
			const back = 1 - (1 - v) ** 2;
			const jerk = 0.1 * Math.max(0, Math.sin(Math.PI * v * 5)) * (1 - v);
			lean = lerp(STAB_LEAN, 0.22, back) - jerk;
			hp = lerp(STAB_HP, -0.55, back) - 0.5 * jerk;
			const out = 0.5 * Math.sin(Math.PI * v);
			wings = [mixWing(FOLD, FLICK, out), mixWing(FOLD, FLICK, out)];
			tail = { pitch: -0.35 * Math.sin(Math.PI * v), fan: 1.2 };
			headUp = 0;
		} else if (u < GONE) {
			// The gulp: head up and back, two swallows.
			const g = (u - FREE) / EAT.gulp;
			lean = lerp(0.22, 0, smooth(0, 0.5, g));
			hp = lerp(-0.55, 0.45, smooth(0, 0.3, g)) * (1 - smooth(0.7, 1, g)) + 0.15 * Math.sin(Math.PI * clamp((g - 0.3) / 0.35) * 2);
			headUp = 0.6;
		} else {
			// It looks round.
			look = lookAbout(1.6).look;
		}
	} else if (l.kind === 'pick') {
		// ---- picking: quick pecks at the ivy (or a crumb), a glance between ----
		pos = l.from.at;
		heading = l.from.yaw;
		stand = standOn(l.from);
		tilt = l.from.tilt ?? 0;
		grip = true;
		onGround = !!l.from.ground;
		const u = Math.min(time, fin(l)) - l.t0;
		const f = (u / PECK) % 1;
		const peck = Math.sin(Math.PI * clamp(f / 0.35));
		const glance = hash(Math.floor(u / PECK) * 5.3 + l.t0);
		hp = -0.75 * peck;
		lean = (onGround ? -0.35 : -0.1) * peck;
		look = 0.6 * (glance - 0.5) * (1 - peck);
		headUp = onGround ? 1 - peck : 1;
	} else {
		// ---- on a leg ----
		const t = time;
		const fly0 = l.t0 + (l.takeoff ? CROUCH : 0);
		const end = l.t0 + l.dur;
		const into = t - fly0;
		const left = end - t;
		const headingAt = (tt: number) => headingOn(l, tt);
		const flown = yawOf(sub(l.to.at, l.from.at));
		// Off the ground or a post's side, and onto them: the stance over the feet comes and goes at either end.
		const s0 = standOn(l.from);
		const s1 = standOn(l.to);
		if (into < 0) {
			// The crouch: down on its legs, leaning in, turning to the way it will go; the wings loosen.
			const c = clamp((t - l.t0) / CROUCH);
			pos = l.from.at;
			heading = turnTo(l.from.yaw, l.kind === 'fly' && !l.from.tilt ? (headingAt(fly0 + 0.05) ?? flown) : l.from.yaw, smooth(0, 0.7, c));
			bob = -0.016 * Math.sin((Math.PI / 2) * c);
			pitch = -0.2 * c;
			tail = { pitch: -0.25 * c, fan: 1 };
			wings = [mixWing(FOLD, kind.deep[0], 0.2 * c), mixWing(FOLD, kind.deep[0], 0.2 * c)];
			stand = s0;
			tilt = l.from.tilt ?? 0;
			grip = planted(l.from);
			stand += spring(l, into, 0);
		} else {
			pos = pathAt(l, t, kind);
			heading = headingAt(t) ?? (l.kind === 'fly' ? flown : l.from.yaw);
			const u = clamp(into / (end - fly0));
			stand = s0 * (1 - smooth(0, 0.3, u)) + s1 * smooth(0.6, 1, u);
			// Off the ground (or down off a perch's top) it springs up on its legs before the first downstroke (the deep
			// beats' tips would strike the earth, or the rail it sat on), and the arc takes over.
			stand += spring(l, into, u);
			tilt = (l.from.tilt ?? 0) * (1 - smooth(0, 0.25, u)) + (l.to.tilt ?? 0) * smooth(0.7, 1, u);
			// (A hop down a post's side, from one hold to the next, keeps to it: still tipped, still held off it.)
			if (l.kind === 'hop' && l.from.tilt !== undefined && l.to.tilt !== undefined) {
				tilt = lerp(l.from.tilt, l.to.tilt, u);
				stand = lerp(s0, s1, u);
			}
			// (Onto a post or a rail it turns to the way it will hang as it comes in.)
			if (l.to.tilt !== undefined) heading = turnTo(heading, l.to.yaw, smooth(0.5, 0.9, u));
			if (l.from.tilt !== undefined) heading = turnTo(l.from.yaw, heading, smooth(0.05, 0.4, u));
			if (l.kind === 'hop') {
				// A hop is the legs' work: the wings stay folded but for a flick; the tail balances.
				heading = turnTo(l.from.yaw, l.to.yaw, u);
				const flick = Math.sin(Math.PI * u);
				wings = [mixWing(FOLD, FLICK, flick), mixWing(FOLD, FLICK, flick)];
				tail = { pitch: -0.3 * flick, fan: 1.2 };
			} else {
				steady = true;
				// The path's slope and its turn: the body's pitch, and the bank of a coordinated turn (tan bank = v w / g).
				const a = pathAt(l, t - 0.02, kind);
				const b = pathAt(l, t + 0.02, kind);
				const v = Math.hypot(b[0] - a[0], b[2] - a[2]) / 0.04;
				const h0 = headingAt(t - 0.05);
				const h1 = headingAt(t + 0.05);
				const w0 = h0 !== null && h1 !== null ? Math.atan2(Math.sin(h1 - h0), Math.cos(h1 - h0)) / 0.1 : 0;
				bank = clamp(Math.atan((v * w0) / G), -0.9, 0.9) * (1 - Math.abs(Math.sin(tilt)));
				pitch = clamp(0.35 * Math.atan2((b[1] - a[1]) / 0.04, Math.max(v, 0.5)), -0.35, 0.4);
				// The wings: deep beats off the ground, the cruise's bursts and tucked dips, the braking beats at the end.
				const k = keyAt(fly0);
				const n = kind.keys.length;
				const burst = kind.beats * n;
				const braking = l.landing && left < BRAKE_S;
				if (braking) {
					// Flared: body up, wings spread forward and twisted up, beating to brake; tail fanned down; feet forward.
					const f = smooth(BRAKE_S, BRAKE_S - 0.12, left);
					const kb = keyAt(end - BRAKE_S);
					const key = BRAKE[Math.floor(kb / 2) % 2];
					// (The last braking beats come with the wings held spread: the beat stops two sixtieths before the feet touch.)
					const held = left < 2 / KEY_HZ ? BRAKE[0] : key;
					wings = [held, held];
					pitch = lerp(pitch, 0.85, f) * (1 - Math.abs(Math.sin(tilt)));
					bank *= 1 - f;
					tail = { pitch: 0.55 * f, fan: lerp(1, 1.8, f) };
					feet = { swing: 0.6 * f, drop: 0.012 * f };
				} else if (l.kind === 'flutter' || into < DEEP || (l.takeoff && cruise(l, t) < 0.5)) {
					// Off the perch: rapid deep beats, the tail down and fanned.
					const key = kind.deep[k % n];
					wings = [key, key];
					bob = kind.bob[k % n] * 1.4;
					const off = 1 - smooth(DEEP * 0.6, DEEP + 0.2, into);
					tail = { pitch: 0.45 * off, fan: lerp(1, 1.5, off) };
					pitch = Math.max(pitch, 0.45 * off);
					feet = { swing: -0.9 * smooth(0, 0.15, into), drop: -0.01 };
				} else {
					const ph = ((k % (burst + kind.dip)) + burst + kind.dip) % (burst + kind.dip);
					if (ph < burst) {
						const key = kind.keys[ph % n];
						wings = [key, key];
						bob = kind.bob[ph % n];
					} else wings = [FOLD, FOLD];
					tail = { pitch: -0.05, fan: 1 };
					feet = { swing: -0.9, drop: -0.01 };
				}
			}
		}
	}
	// The body: at its place, turned to its heading, tipped onto what it clings to, held up over its feet with its bob,
	// leaning over them, pitched and banked about its middle.
	const lift = chain(translate(0, stand + bob, 0), rotZ(lean), about(MID, chain(rotX(bank), rotZ(pitch))));
	const base = chain(translate(pos[0], pos[1], pos[2]), rotY(heading), rotZ(tilt));
	const body = mul(base, lift);
	// The head: where the neck is (in the air less the bob, held steady), turned by its look, cocked and pitched.
	const neck = xform(body, NECK);
	const hb = steady ? bob : 0;
	const head = chain(translate(neck[0], neck[1] - hb, neck[2]), rotY(heading), rotZ(tilt), rotY(look), rotX(roll), rotZ(hp), translate(-NECK[0], -NECK[1], -NECK[2]));
	const flying = !!l && t0Past(l, time);
	// Gripping feet: on the point under them, the legs stretched up to the hip (lifted with a hop).
	let gripM: M4 | null = null;
	let at = xform(body, [0, 0, 0]);
	let up = 0;
	if (grip) {
		up = Math.max(0, bob);
		const hip = xform(lift, HIP)[1];
		gripM = chain(base, translate(0, up, 0), scale(1, Math.max(0.3, (hip - up) / HIP[1]), 1));
		at = xform(base, [0, up, 0]);
	}
	return { body, head, at, flying, wings, tail, feet, grip: gripM, lift: up, onGround, look, headUp };
}
/** The spring off the ground (or down off a perch's top) at `into` seconds from the crouch's end, `u` of the way: it starts as the crouch ends. */
const spring = (l: Leg, into: number, u: number) => (l.kind === 'fly' && l.takeoff && (l.from.ground || (l.from.tilt === undefined && l.to.at[1] < l.from.at[1])) ? 0.09 * smooth(-0.05, 0.05, into) * (1 - smooth(0.3, 0.7, u)) : 0);
const t0Past = (l: Leg, t: number) => t >= l.t0 + (l.takeoff ? CROUCH : 0) && l.kind !== 'hop' && !afoot(l);

/** The local matrix (in the bird's own frame) that poses the arm of wing side `s`, and its hand. */
function wingMats(s: number, w: Wing): [M4, M4] {
	const sh = SHOULDER(s);
	const arm = about(sh, chain(rotZ(w.pitch), rotX(-s * w.up), rotY(-s * w.sweep), rotZ(w.twist)));
	const hand = mul(arm, about(WRIST(s), chain(rotY(-s * w.flex), rotX(s * w.droop), scale(1, 1, w.reach))));
	return [arm, hand];
}

/**
 * Sets the birds' bones in `bones` for second `time`: each part's world matrix from where the mesh was built (the
 * home perch) to where it is now. `wetAt`: sky.ts `Weather.wetAt`; `moves`: the Sim's (Frame.birdMoves).
 */
export function birdBones(bones: M4[], time: number, wetAt: WetAt, moves: readonly BirdMove[] = []) {
	for (let i = 0; i < 2; i++) {
		const p = birdPose(i, time, wetAt, moves);
		const h = home(i);
		const fromRest = chain(rotY(-h.yaw), translate(-h.at[0], -h.at[1], -h.at[2]));
		const B = BIRD_BONES[i];
		const local = (m: M4) => chain(p.body, m, fromRest);
		bones[B.body] = mul(p.body, fromRest);
		bones[B.head] = mul(p.head, fromRest);
		const [armL, handL] = wingMats(-1, p.wings[0]);
		const [armR, handR] = wingMats(1, p.wings[1]);
		bones[B.armL] = local(armL);
		bones[B.handL] = local(handL);
		bones[B.armR] = local(armR);
		bones[B.handR] = local(handR);
		bones[B.tail] = local(about(TAIL_ROOT, chain(rotZ(p.tail.pitch), scale(1, 1, p.tail.fan))));
		bones[B.feet] = p.grip ? mul(p.grip, fromRest) : local(chain(translate(0, -p.feet.drop, 0), about(HIP, rotZ(p.feet.swing))));
	}
}

/** Where bird `i`'s eyes are at `time` (for a look at it, a still's `follow`). */
export const birdEye = (i: number, time: number, wetAt: WetAt, moves: readonly BirdMove[] = []): V3 => xform(birdPose(i, time, wetAt, moves).head, BIRD_EYE);

/**
 * A bird that has just left its perch on its daily trip (its first 2.4 s), and where it is: something for the robot
 * and the fox to look up at. Null when neither is.
 */
export function birdLeaving(time: number, wetAt: WetAt): V3 | null {
	for (let i = 0; i < 2; i++) {
		const ft = (((time + 19 * i) % ROUND) + ROUND) % ROUND;
		if (ft < OUT_AT || ft > OUT_AT + 2.4) continue;
		return birdEye(i, time, wetAt);
	}
	return null;
}

/**
 * The flight-initiation distance of bird `i`: how near a threat may come before it flies, calm (`alert` 0) to alert
 * (1): an alert bird goes sooner.
 */
export const birdFid = (i: number, alert: number) => lerp(BIRD_KINDS[i].fid[0], BIRD_KINDS[i].fid[1], clamp(alert));

/**
 * The birds on the ground at `time` (sat, running, at a worm, at a crumb), for whoever stalks them: where each is, which
 * way it faces, and how far its head is up (1, looking about: the fox freezes mid-step) or down (0, at the worm: the
 * fox may creep). A bird crouched to go, or in the air, is not on the ground; but one in its last second coming down
 * to the ground is, where it will land and head up (so a fox there puts it off: it pulls up and away, `moveBird` 'flush').
 */
export function groundBirds(time: number, wetAt: WetAt, moves: readonly BirdMove[] = []): { i: number; x: number; z: number; heading: number; headUp: number }[] {
	const out: { i: number; x: number; z: number; heading: number; headUp: number }[] = [];
	for (let i = 0; i < 2; i++) {
		const p = birdPose(i, time, wetAt, moves);
		const w = where(birdLegs(i, time, wetAt, moves), home(i), time);
		const l = w.leg;
		if (!p.onGround) {
			if (l && l.kind === 'fly' && l.landing && l.to.ground && !l.to.on && fin(l) - time < 1) out.push({ i, x: l.to.at[0], z: l.to.at[2], heading: l.to.yaw, headUp: 1 });
			continue;
		}
		// (On the robot it is not on the ground: no fox stalks it there, the Sim minds it, `stepTrust`.)
		if ((l ? l.from : w.spot).on) continue;
		const f = xform(p.body, [1, 0, 0]);
		out.push({ i, x: p.at[0], z: p.at[2], heading: Math.atan2(-(f[2] - p.body[14]), f[0] - p.body[12]), headUp: p.headUp });
	}
	return out;
}

/** What a bird does that may be heard (`Sim` tells it as a `SimEvent` of kind `bird`): a peck, the worm's tug, a gulp, a hop, a scold. */
export type BirdSound = 'peck' | 'tug' | 'gulp' | 'hop' | 'scold';
/** The birds' sounds whose seconds fall in [from, to): each with where it is and how long it lasts. */
export function birdEvents(from: number, to: number, wetAt: WetAt, moves: readonly BirdMove[] = []): { bird: 0 | 1; what: BirdSound; at: number; dur: number; x: number; z: number }[] {
	const out: { bird: 0 | 1; what: BirdSound; at: number; dur: number; x: number; z: number }[] = [];
	for (const bird of [0, 1] as const) {
		const say = (what: BirdSound, at: number, dur: number, p: V3) => {
			if (at >= from && at < to) out.push({ bird, what, at, dur, x: p[0], z: p[2] });
		};
		for (const l of birdLegs(bird, to, wetAt, moves)) {
			const end = fin(l);
			if (l.t0 > to || end + SCOLD_S < from) continue;
			const p = l.from.at;
			if (l.kind === 'run') say('hop', l.t0, l.dur, p);
			else if (l.kind === 'hop' && l.from.tilt !== undefined) say('hop', l.t0, l.dur, p);
			else if (l.kind === 'eat') {
				if (l.t0 + EAT.cock < end) say('peck', l.t0 + EAT.cock, EAT.stab, p);
				if (l.worm && l.t0 + GRIP < end) say('tug', l.t0 + GRIP, EAT.tug, p);
				const gulp = l.worm ? FREE : GRIP;
				if (l.t0 + gulp < end) say('gulp', l.t0 + gulp, EAT.gulp, p);
			} else if (l.kind === 'pick') {
				for (let t = l.t0; t < end; t += PECK) say('peck', t, 0.06, p);
			} else if (l.flush && l.cut === undefined) {
				for (let s = 0; s < SCOLD_S - 0.5; s += 1.1) say('scold', end + s, 0.25, l.to.at);
			}
		}
	}
	return out.sort((a, b) => a.at - b.at);
}

/**
 * The worms as drawn at `time`: each from its tail (`P`, the burrow's mouth, or the worm's end hanging from the beak)
 * along `D` to its head, and how loose it lies (1: on the ground, crawling; 0: stretched taut in the robin's beak).
 * A worm the robin comes for is up until its beak closes on it, stretched from its burrow through the tug-of-war,
 * hangs from the beak as it is gulped, and is gone; one it was put off from, or that was marked for a round in which it
 * did not come, goes back down its burrow quickly (worms.ts: none comes up there again in that worm's cycle).
 */
export function wormsAt(time: number, wetAt: WetAt, moves: readonly BirdMove[] = []): { P: V3; D: V3; loose: number; k: number }[] {
	const out: { P: V3; D: V3; loose: number; k: number }[] = [];
	let robin: Leg[] | null = null;
	for (const w of wormsNear(time)) {
		let o = wormOut(w, time, wetAt);
		if (w.fate !== null && inBout(w.fate, wetAt)) {
			const tc = w.fate * ROUND;
			if (time >= tc + ROUND) continue;
			if (time > tc + BOUT_AT) {
				robin ??= birdLegs(0, time, wetAt, moves);
				const eat = robin.find((l) => l.kind === 'eat' && l.worm === w);
				let end = tc + CATCH_AT + 3;
				if (eat && fin(eat) > eat.t0 + GRIP) {
					end = Infinity;
					const u = time - eat.t0;
					if (u >= GRIP) {
						if (u >= GONE || time >= fin(eat)) continue;
						const tip = xform(birdPose(0, time, wetAt, moves).head, BEAK);
						if (u < FREE) out.push({ P: w.at, D: sub(tip, w.at), loose: 0, k: w.k });
						else {
							// Free of the ground, hanging from the beak, shorter and shorter as it goes down.
							const g = (u - FREE) / EAT.gulp;
							const len = w.len * 0.75 * (1 - g);
							const P: V3 = [tip[0] + 0.02 * Math.sin(time * 9), tip[1] - len, tip[2] + 0.02 * Math.cos(time * 7)];
							out.push({ P, D: sub(tip, P), loose: 0.5, k: w.k });
						}
						continue;
					}
				} else if (eat) end = fin(eat);
				else {
					const put = moves.find((m) => m.bird === 0 && m.kind === 'flush' && m.at >= tc && m.at <= time);
					if (put) end = Math.min(end, put.at);
				}
				o *= 1 - smooth(end, end + 1.4, time);
			}
		}
		if (o < 0.02) continue;
		const d = fwdOf(w.yaw);
		out.push({ P: w.at, D: [d[0] * w.len * o, 0, d[2] * w.len * o], loose: 1, k: w.k });
	}
	return out;
}
/** The worm cards' kind (shaders.wgsl.ts: a stroke from the card's place along its colour, its strength how loose). */
export const WORM_CARD = 13;
/**
 * Writes the worms' cards (story.ts and sky.ts `ambient`: `WORMS` of them, unused ones of size 0) into `cards` from
 * float `at`: place (the tail), size 1, kind `WORM_CARD`, phase (its own wiggle), slot 0, its width (m), its run to
 * its head, how loose it is.
 */
export function wormCards(cards: Float32Array | number[], at: number, time: number, wetAt: WetAt, moves: readonly BirdMove[] = []) {
	const ws = wormsAt(time, wetAt, moves);
	for (let n = 0; n < WORMS; n++) {
		const w = ws[n];
		const o = at + n * 12;
		const v = w ? [w.P[0], w.P[1] + 0.004, w.P[2], 1, WORM_CARD, (w.k * 0.618) % 1, 0, 0.018, w.D[0], w.D[1], w.D[2], w.loose] : [0, -10, 0, 0, WORM_CARD, 0, 0, 0, 0, 0, 0, 0];
		for (let k = 0; k < 12; k++) cards[o + k] = v[k];
	}
}

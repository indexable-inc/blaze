/**
 * What the robot and the fox of "First fire" do, and how they get about: a small simulation stepped at `DT`.
 *
 * `Sim` holds the two of them. Each has a `Mover` (a body circle that follows a path from nav.ts: it turns before it
 * sets off, eases in and out of its walk, slows for corners, creeps the last hand's breadth onto its mark, and takes
 * no step that the exact test `clear` refuses or that would touch the other), a `Stepper` (feet that stay where they
 * are put down, gait.ts), and a routine: a generator that reads like a script (`yield* this.goTo(spot)`, `yield*
 * this.play('yawn', 1.8)`). `life()` picks the next thing to do from the hour and from chance, so no two days are the
 * same; the fire story, the night and a poke interrupt it.
 *
 * The day (`DAY` seconds, sky.ts): the robot works at the terminal and, once or twice, walks off to check a gauge,
 * tend the kettle or look out from the puddle's edge; the fox follows it, naps on a warm slab, watches a butterfly
 * (and pounces now and then), noses about. Toward dusk both come to their marks (`GATHER_AT`) and at `STORY_AT` the
 * fire story runs on its own clock (`S`): the robot strikes a key, the fox stands and flicks its tail back onto the
 * terminal, the spark runs, both turn to see the firebox catch, arms up, tail fluffed. Then the robot powers down in
 * the firebox's glow and the fox curls up beside it until dawn. A press of the terminal, the firebox or the fox
 * starts the story at any hour: both walk to their marks first.
 *
 * The weather (sky.ts `Weather`, in the input): when rain starts the fox trots to the dry place in
 * the machine's lee, shakes itself and lies curled watching it, its tail flame small and hissing; the robot looks up
 * and holds a hand out, then either hunches and types on or goes to stand in the dry too. When it stops they come out:
 * the fox stretches, shakes, plans its ways round the full puddles and stops at one to look at itself; the robot wades
 * through them (`Sim.events` says where a foot splashed). In wind, ears, tail and aerial lean with it.
 *
 * Everything here is a function of the seed and the inputs, in fixed steps: the same second gives the same picture.
 * No DOM and no GPU: scripts/hero-nav-check.ts runs it for hours and asserts that nobody walks through anything.
 */
import { Math } from './dmath';
import { type Foot, Spring, Stepper, WADDLE, ease, easeAngle, foxGait, placeOf } from './gait';
import { type M4, type Rng, type V3, add, chain, clamp, fbm2, lerp, lerp3, mul, rng, rotX, rotY, rotZ, scale, smooth, sub, translate, xform } from './math';
import { type Disc, Field, Grid, type P2, type Pose, clear, dirOf, headingOf, inset, turnTo, pathLength, poseSearch, solidDist, within } from './nav';
import { ABONE, type Arm, FX, type FoxPose, POLE, RB, type Reach, type RobotPose, TAIL_LINK, TAIL_RS, TAIL_SECTION, TAIL_THICK, armAngles, armPlaces, elbowAt, foxBones, foxHead, robotArm, robotBody, robotBones, robotHead, tailFrames, tailPoints, tailTo } from './rig';
import { CLEAR, DAY, type Weather } from './sky';
import { windHere } from './wind';
import { BARK, GROWL, HACKLES, STALK, VISITOR } from './foxacts';
import { fillOf, inWater, shelterAt } from './water';
import { BEG, BIRD_CREEP, CHASE, DIG, EXCITED, HAPPY, HOPEFUL, JUMP, LEAN, NUDGE, PAWLIFT, POUNCE, PRESS, REAR, SAD, SHAKE, SHIVER, SIGH, SNEEZE, SNIFF, SNUGGLE, TAIL_FIRE, THORN, WIGGLE, YAWN } from './foxacts';
import { type BirdMove, MOVES_S, TRUST, birdAbout, birdEvents, birdEye, birdFid, birdLeaving, birdLegs, birdPose, groundBirds, robotVisitClear, robotVisitFlight } from './birds';
import { Hull, WHO_HULL, boneBalls, boneSupport, floorUnder } from './hull';
import { SQ_ASKS, type SqAsk, type SqSound, Squirrel, isSqAsk } from './squirrel';
import { WORKS_ACTS, WORKS_ASK, type Works, type WorksAsk, newWorks, roofStands, worksArms, worksBeat, worksCarry, worksDue, worksHeld, worksSoft, worksStep, worksUnderWay } from './projects';
import { airSolids } from './flow';
import { PITCH, inFrame } from './frames';
import { type Collider, colliderDist } from './ivy';
import { ARM_BALLS, ARM_RS, type Around, BARREL_R, type Ball, FOX_FEET, FOX_SPINE, Give, HEAD_AT, HEAD_HALF, HEAD_RS, SELF_GAP, armClear, armRoom, barrelDist, bodySolids, foxRoom, pushOut, selfPush, solidDist3, toLocal } from './body';
import { DESK, DESK_YAW, FINDS, FLOOR, FOX, FOX_PRINT, type FindName, M, PLACES, POOLS, PRINTS, ROBOT, SCREEN, SOLIDS, STOVE, SURFACES, TOP_DEPTH, type Leap, type Level, type PerchSpot, type Solid, drawnGroundAt, groundAt, grows, heightAt, hopRoute, hopsFrom, levelOf, ivySolids, onDesk, pathAt, printTake, slabAt, topAt, underNestRoof, wireAt } from './world';

export const DT = 1 / 60;
/** The fire story's beats, in seconds of its own clock. */
/** How long the firebox burns low once it has caught, seconds, before it starts to die down (story.ts draws it). */
export const BURNS = 24;
export const S = { key: 1.5, stand: 1.7, touch: 2.75, catch: 4.4, run: 4.9, cheer: 5.7, work: 9.6, settle: 12.4, end: 16 } as const;
/** The second of the day the story starts by itself: dusk. And when the two set out for their marks. */
export const STORY_AT = 31;
export const GATHER_AT = 20.5;
const DAWN = 58.5;
const NIGHT_FROM = 40;

export type SimInput = {
	/** Where the pointer touches the ground, and how much it is there (0 away). */
	pointer: V3;
	push: number;
	/** When the terminal, the firebox or the fox was last pressed (the clock's second), or a time long ago. */
	pressed: number;
	/** When the fox and the robot were last poked. */
	poked: [number, number];
	/** A press on open ground: x, z and when. The fox goes to look. */
	sent?: [number, number, number];
	/** When the page's Copy button was last pressed: the robot types the line and the fire story plays (if none runs and the fire is out). */
	copied?: number;
	/** The weather now; clear when left out. */
	weather?: Weather;
};
/**
 * The fox's moments that have a voice (sound.ts): each starts when its act does (`Fox.play`, `Fox.hold`), so the ear
 * plays it on the act's own clock. `yawn`, `shake`, `shiver`, `sniff`, `alert` (sent to look: ears up), `happy` (the
 * bow and bounce after a press), `sleepyLook` (pressed asleep: the head comes up), the acts of those names; `chirp`, a
 * press noticed (`poked`); `flinch`, the sky's flash or the fire catching (the pose's start); `breath`, one breath
 * asleep, from the chest's lowest (the pose's `breath`), `dur` its length. Out exploring (`Fox.explore`, foxacts.ts):
 * `pawLift` (a paw held up, listening), `dig` (the fore paws scraping in turn), `sneeze` (the sneeze itself `SNEEZE.at`
 * in), the acts of those names; `pounce`, the spring of a pounce's leap, the landing `dur` (`POUNCE.air`) on. At a
 * bird perched out of reach (`Fox.birdPart`, foxacts.ts `EXCITED`, `REAR`): `excited` (frozen at the sight, the
 * tail going: an excited whine), at each of its two springs `rear` (up on its hind legs, `dur` till it lands:
 * little yips) and `hop` (the hind paws off the ground, `dur` in the air). Up and down the machine (`Fox.jump`,
 * world.ts `HOPS`): `jump`, the spring off the hind legs, the landing `dur` on.
 */
export type FoxAct = 'yawn' | 'shake' | 'shiver' | 'sniff' | 'alert' | 'happy' | 'sleepyLook' | 'chirp' | 'flinch' | 'breath' | 'pawLift' | 'dig' | 'sneeze' | 'pounce' | 'excited' | 'rear' | 'hop' | 'hackles' | 'growl' | 'bark' | 'stalk' | 'freeze' | 'wiggle' | 'shimmy' | 'dash' | 'snap' | 'huff' | 'jump';
const FOX_ACTS: ReadonlySet<string> = new Set<FoxAct>(['yawn', 'shake', 'shiver', 'sniff', 'alert', 'happy', 'sleepyLook', 'pawLift', 'dig', 'sneeze', 'excited', 'growl', 'bark', 'snap', 'huff']);
/**
 * Something that happened, for the picture and the ear: a foot set down (`step`; `splash` in a puddle), a fox's paw
 * (`paw`), a key struck (`key`: which hand landed on it, 0 left, 1 right; none for a line's last key, Enter), a fox's
 * moment (`fox`: which, and for how long its act runs), the firebox's burner lit (`igniter`: from the gas opening, the
 * igniter's ticks and the catch `dur` seconds on, `Igniter`), a perched bird stirred by the fox (`bird`: which, 0 the
 * wire's and 1 the rail's, and how, `BirdStir`, over `dur` seconds; at its perch), a scene's moment (`scene`: `Beat`, which scene, whose, how
 * long it lasts: 0 for an instant), a night visitor's eyes (`visitor`: `on` as they first glint in the dark, `off` as they
 * go, at the eyes, `y` their height; `Sim.visitor`). The fox at it: `hackles` (up, stood stiff and staring: no voice),
 * `growl`, `bark` (one sharp alarm bark), each a `fox` moment (foxacts.ts `HACKLES`, `GROWL`, `BARK`).
 */
export type SimEvent = { x: number; z: number; time: number; strength: number } & ({ kind: 'step' | 'paw' | 'splash' } | { kind: 'key'; hand?: 0 | 1 } | { kind: 'fox'; act: FoxAct; dur: number } | ({ kind: 'igniter' } & Igniter) | { kind: 'bird'; bird: 0 | 1; what: BirdStir; dur: number } | { kind: 'scene'; beat: Beat; scene: SceneName; who: 'fox' | 'robot'; dur: number } | { kind: 'visitor'; what: 'on' | 'off'; y: number } | { kind: 'squirrel'; what: SqSound; y: number; dur: number });
/**
 * How a perched bird the fox has stirred moves (`Sim.stirBird`; the ear: a startled chirp, a flutter of wings):
 * `hop` along its perch, `flutter` up to a higher place.
 */
export type BirdStir = 'hop' | 'flutter' | 'peck' | 'tug' | 'gulp' | 'scold';
/**
 * The firebox's gas burner lit, in seconds from the gas opening: the piezo igniter's ticks (sound.ts clicks each, story.ts
 * draws a spark at the burner on each) and the catch at `dur`, the story's `S.catch` (the flame blooms then).
 */
export type Igniter = { ticks: readonly number[]; dur: number };
/**
 * A lighting's ticks, `span` seconds from the gas opening to the catch. A stove's spark module ticks steadily until
 * the gas takes: at its own rate, 3 to 6 a second here, each gap within about 3% of it (twenty recordings of real
 * stoves measure 2.2 to 6.6 a second and 0 to 5%: scripts/igniter-reference.json). The last tick is the one that
 * catches, just before `span`; none comes in the gas's first 0.18 s.
 */
export function igniter(r: Rng, span: number): Igniter {
	const hz = 3 + 3 * r();
	const ticks: number[] = [];
	for (let t = span - 0.03; t >= 0.18; t -= (1 + 0.06 * (r() + r() + r() - 1.5)) / hz) ticks.unshift(t);
	return { ticks, dur: span };
}
/**
 * The little scenes the two act now and then between their routines (`Sim.direct` picks one by the hour, the weather
 * and how long since the last; never the same one twice running):
 *   pet       the robot is busy at the keys; the fox comes and sits close, looks up, nudges its leg; the robot stops,
 *             looks down, turns and strokes its head; the fox leans into the hand, eyes shut, and lies at its feet
 *   comfort   the fox lies curled and low (by the dead fire of a morning, or out in the rain); the robot notices from
 *             where it is, comes over, settles beside it with a hand on its back (bent over it in the rain); the fox
 *             lifts its head and presses against it; after a while it is fine again
 *   greet     of a morning, both up: the fox runs to it, its whole back end wagging, and is patted
 *   sleep     every dry night after the story: the fox curls up against the robot's feet by the fire; the robot's hand
 *             rests on it before it powers down; the fox sleeps there, breathing slow, till after dawn
 *   tailFire  rare (once in a long visit, never in the wet): its tail's flame sets a dry tuft alight; the fox jumps
 *             back; the robot hurries for the kettle and puts it out (hiss, steam, a scorch that fades); a sheepish fox,
 *             a forgiving pat
 *   visitor   rare (a dry night now and then, never two running): two eyes glint low in the dark at the meadow's edge,
 *             a coyote's, the fire's light thrown back dim and gold (`Sim.visitor`); the fox sees them, hackles up,
 *             and growls; they come a little nearer and it barks once and backs off to the robot; the robot turns its
 *             lamps on them, they flare, blink and are gone; the fox shakes it off and gets a pat
 *   thorn     rare (once in a long visit, by day): trotting through the long grass the fox steps on a thorn; a yelp, the
 *             paw held up and shaken; it limps on three legs, licks the pad, and sits by the robot holding the paw out;
 *             the robot finishes what it is doing, comes, takes the paw in one hand, pulls the thorn with the other's
 *             tips and flicks it away (tink), and winds a strip of bandage round; the fox tries the paw, walks off
 *             sound, and licks its hand. It wears the bandage a while, then pulls it off with its teeth and leaves it
 *             lying till morning (`Sim.thorn`)
 */
export type SceneName = 'pet' | 'comfort' | 'greet' | 'sleep' | 'tailFire' | 'visitor' | 'thorn';
/**
 * A scene's moments, told as they happen (`SimEvent` kind `scene`), for the ear (sound.ts: a whine, a sigh, a
 * contented rumble, the hiss) and the timeline (scripts/hero-timeline.ts). The fox's are timed by foxacts.ts.
 */
export type Beat =
	| 'fox_beg' | 'fox_nudge' | 'robot_notice' | 'pet_start' | 'pet_stroke' | 'ear_scratch' | 'fox_lean' | 'pet_end'
	| 'fox_sad' | 'fox_sigh' | 'robot_come' | 'comfort_touch' | 'fox_press' | 'comfort_end'
	| 'fox_wiggle' | 'greet_pat'
	| 'fox_snuggle' | 'goodnight_touch'
	| 'tail_ignite' | 'fire_grow' | 'fox_startle' | 'robot_alarm' | 'kettle_grab' | 'douse' | 'steam' | 'fox_sheepish' | 'forgive_pat' | 'kettle_back'
	| 'robot_lamp' | 'visitor_pat'
	| 'thorn_yelp' | 'paw_shake' | 'paw_lick' | 'fox_whimper' | 'paw_take' | 'thorn_pull' | 'thorn_tink' | 'bandage_wrap' | 'paw_test' | 'hand_lick' | 'bandage_pull';
/** Whether the hand on the eye's side of the robot facing `h` is its right (its right, when it is turned squarely to or from the eye). */
export function eyeSideRight(h: number): boolean {
	return Math.sin(h) + Math.cos(h) > -0.25;
}
/**
 * How far an act done with the hands turns the robot's barrel on its feet toward the eye (the camera looks from +x,
 * +z), facing `h`, done with the right hand (`ls` 1), the left (-1) or both: as far as it comfortably goes (40
 * degrees); both hands, the shorter way round; one, the way that brings that hand's side round to the eye (its back
 * to the eye, the shorter way may be the other side's; side on with that hand nearest, no way). (`Robot.makePose`'s
 * `show`, and where `Robot.palmAt` expects the palm.)
 */
export function showTwist(h: number, ls: number, both: boolean): number {
	const cam = clamp(turnTo(h, -Math.PI / 4), -1.25, 1.25);
	const toward = both ? Math.sign(cam) : ls * Math.sign(Math.round(4 * (Math.cos(h) - Math.sin(h))) / 4);
	return toward * Math.min(0.7, Math.abs(cam));
}
/** Whether the robot's arm gives way to `s` (`Robot.giveWay`), rather than reaching into it (the stove, the machine; what it builds, which `giveWay` adds back between beats of the works). */
export function armGivesTo(s: Solid): boolean {
	return s.name !== 'stove' && s.name !== 'machine' && !s.name.startsWith('works');
}
/** Whether the robot facing `h` is within the turns from the eye at which `act` is played (`ROBOT_ACTS` `turned`). */
export function seenTurned(act: string, h: number): boolean {
	const t = ROBOT_ACTS[act]?.turned;
	if (!t) return true;
	const deg = ((((h + Math.PI / 4) * 180) / Math.PI + 540) % 360) - 180;
	return deg >= t[0] - 1e-6 && deg <= t[1] + 1e-6;
}
/**
 * The robot with the fox along `to`, to lay a hand on it in `act`: whether the hand is its right (it turns the fox
 * `off` radians round to that side, `Robot.turnFor`), so that the hand is the one on the eye's side and the facing
 * within the act's `turned`; its right where both do, `null` where neither does.
 */
function handSide(act: string, to: number, off: number): boolean | null {
	if (seenTurned(act, to + off) && eyeSideRight(to + off)) return true;
	if (seenTurned(act, to - off) && !eyeSideRight(to - off)) return false;
	return null;
}
/** How far off the fox's parts a hand laid on it (`Sim.touch`) is solved: the fur's tips, where a lean of the fox's in the next step meets it and does not go in. */
export const HAND_ON = 0.012;
/** The robot's acts that put a hand on the fox, and the fox's parts (body.ts `foxParts` names) each rests on. */
const ON_FOX: Record<string, readonly string[]> = { pet: ['head', 'muzzle', 'neck'], pat: ['head', 'muzzle', 'neck'], comfort: ['neck', 'chest', 'belly'], goodnight: ['neck', 'chest', 'belly', 'hips'] };
/** The robot's acts with the fox's paw in a hand (the thorn): the leading hand is the one that holds it, chosen with `Robot.leadFox`. */
export const THORN_HANDS: readonly string[] = ['pawTake', 'thornPull', 'bandageWrap', 'pawLet'];
/** Their indices in `Fox.balls` (head, muzzle, nose, neck, chest, belly, hips). */
const FOX_BALL = ['head', 'muzzle', 'nose', 'neck', 'chest', 'belly', 'hips'];
/**
 * The thorn (scene `thorn`), by its own dice (`Sim.thornR`): first due somewhere in a visit's fifth to seventh minute
 * (`THORN_FIRST`, seconds), so most visitors may see it, coming the first dry morning from then that has room for it;
 * after it, not again for an hour or more (`THORN_AGAIN`). Only where the grass is long (plants.ts `lush`).
 */
const THORN_FIRST: readonly [number, number] = [240, 420];
const THORN_AGAIN: readonly [number, number] = [3600, 5400];
const THORN_LUSH = 0.45;
/** How far off the robot the thorn's long grass is looked for (`Sim.thornGrass`): these first, then those. */
const THORN_RINGS: readonly (readonly number[])[] = [[1.4, 1.7, 2.0, 2.4], [2.8, 3.2, 3.6, 4.0, 4.5]];
/**
 * Where the fox limps to out of the long grass to sit and lick the pad (`Sim.thornLick`): this far on from where it
 * stepped on the thorn, toward the robot or round to either side of that, on bare ground, with at most `THORN_OUT[0]`
 * of the way still in the grass, so that its three legs and the paw held up are seen.
 */
const THORN_OUT: readonly number[] = [0.7, 0.9, 1.2, 1.5, 1.8, 2.1, 2.4];
/** How much longer than straight the fox's limp out of the grass may be (round a thing, `Sim.thornLick`). */
const THORN_ROUND = 0.8;
/** How much of the fox's limp out of the grass, at its end, is seen from the eye (`Sim.thornLick`): with the limp over to the robot after (on the bare ground by it), what shows the three legs. */
const THORN_LIMP_SEEN = 0.6;
/**
 * Bare ground at (x, z): nothing grows within `r` of it (the slabs, the mud, round the things nothing grows by) or it
 * is the worn middle of the path (world.ts `pathAt`, where the grass is mostly trodden out), so legs there are seen.
 */
function bareAt(x: number, z: number, r = 0.25): boolean {
	for (let k = 0; k <= 8; k++) {
		const a = (k / 8) * Math.PI * 2;
		const px = k ? x + Math.cos(a) * r : x;
		const pz = k ? z - Math.sin(a) * r : z;
		if (grows(px, pz) && pathAt(px, pz) < 0.85) return false;
	}
	return true;
}
/**
 * Whether a fox's legs at (x, z) are seen from the home eye, which looks down from +x+z (`seenTurned`): bare there
 * (`bareAt`, `r` round), and between it and the eye, out to `THORN_SEEN` m, no long grass and nothing standing
 * (`solids` over a paw's height) that would be before them.
 */
const THORN_SEEN = 0.7;
function seenAt(x: number, z: number, solids: readonly Solid[], r = 0.3): boolean {
	if (!bareAt(x, z, r)) return false;
	for (let d = 0.3; d <= THORN_SEEN; d += 0.2) {
		const px = x + d * Math.SQRT1_2;
		const pz = z + d * Math.SQRT1_2;
		if (grows(px, pz) && pathAt(px, pz) < 0.85) return false;
		for (const k of solids) if (k.h > 0.08 && solidDist(k, px, pz) < 0.15) return false;
	}
	return true;
}
/** The sore paw held out to the robot, sat: forward of its middle, and over the ground. */
const THORN_PAW: readonly [number, number] = [0.45, 0.44];
/**
 * The two heads as the thorn's acts have them while the paw is held, as `Sim.thornSeen` takes them. The robot's bowed
 * head: how far on toward the fox from where it stands, and how high, a ball the size of its barrel (rig.ts `RB`).
 * The fox's: how far on toward the robot from where it sits, how far off its line, to the side away from the eye,
 * how high, and its size. The robot's barrel's balls' heights, which the held paw is seen past. (Measured from their
 * hull.ts balls through thornPull and bandageWrap, the two side on to the eye.)
 */
const THORN_HEADS = { robot: { on: 0.41, up: 1.03 }, fox: { on: 0.23, aside: 0.13, up: 0.67, r: 0.12 }, barrel: [0.39, 0.53] } as const;
/**
 * How far apart the two heads are to be as the eye sees them, at least, where the robot's is the nearer the eye
 * (`Sim.thornSeen`): so its head does not cover the fox's face. (Bowed to the paw its head is a hand's width from the
 * fox's, so side on to the eye they are only 5 cm apart on the picture: the robot stands a little beyond the fox as the
 * eye sees it, the fox's face drawn over the edge of its head. Further beyond, the fox is turned from the eye and its
 * own head hides the paw.)
 */
const THORN_HEADS_APART = 0.04;
/**
 * How far the sat fox may be turned toward the eye from side on, and away from it, at most, as the cosine of its
 * turn (`Sim.thornSeen`). Turned to the eye, the robot across from it stands between it and the eye; turned away, its
 * face is turned away.
 */
const THORN_TURNED = { to: 0.15, away: 0.35 } as const;
/**
 * The ground behind the sat fox as the eye sees it, which the thorn's stand would have open (`Sim.thornOpen`): this far
 * beyond it, all its height over the slope of the eye's look (a solid nearer is drawn behind its head), and this far
 * to either side; and how much a spot's share of that open counts for in `Sim.thornAsk`'s choice, against its other
 * terms (0.3 a metre further to walk). A preference, not a test: the bare ground where a sat fox and its paw are seen is
 * before the works, and open that far behind almost nowhere in either frame.
 */
const THORN_OPEN_BEHIND = 1.2;
const THORN_OPEN_SIDE = 0.5;
const THORN_OPEN_WEIGHT = 0.6;
/** How far in from the edges of both frames, and from where the page's words lie, the thorn's two are drawn at least (frames.ts `inFrame`, `Sim.thornSeen`). */
const THORN_FRAMED = 0.6;
/** How far off the eye's view along the ground the line between the two bodies of a close scene is at least (`sideOn`). */
const SIDE_ON = Math.PI / 3;
/** A body as `sideOn` takes it: a post `r` round and `h` tall at (x, z). */
type Post = { x: number; z: number; r: number; h: number };
/**
 * Whether a close scene of two bodies, `a` and `b`, is played side on to the home eye: the line from `a`'s middle to
 * `b`'s at least `SIDE_ON` off the eye's view along the ground, and the gap between them, `from` to `to` along that
 * line from `a` at height `y` (where the hands and the paw are), before nothing as the eye sees it: neither body nor
 * one of `solids`. A post covers a point behind it, as the eye sees it, up to its height less the rise of the eye's
 * line over the ground between (it looks down at frames.ts `PITCH`). The thorn (`Sim.thornAsk`, `Sim.thornStand`): the fox
 * side on with the paw held out into the gap, the robot facing it from the other side, working in the gap. (With the
 * robot behind the paw, the eye looked down the line between them over its barrel and arm, onto the fox.) For the pet
 * and the palm next.
 */
function sideOn(a: Post, b: Post, from: number, to: number, y: number, solids: readonly Solid[]): boolean {
	const dx = b.x - a.x;
	const dz = b.z - a.z;
	const len = Math.hypot(dx, dz) || 1;
	const ux = dx / len;
	const uz = dz / len;
	// (The eye looks along (-1, -1) on the ground: `toward` is along the ground to it, `across` square to that.)
	if (Math.abs(ux + uz) * Math.SQRT1_2 > Math.cos(SIDE_ON)) return false;
	const rise = Math.tan(PITCH);
	for (let k = 0; k <= 6; k++) {
		const s = from + ((to - from) * k) / 6;
		const px = a.x + ux * s;
		const pz = a.z + uz * s;
		for (const o of [a, b]) {
			const toward = (o.x - px + (o.z - pz)) * Math.SQRT1_2;
			const across = (o.x - px - (o.z - pz)) * Math.SQRT1_2;
			if (Math.abs(across) >= o.r) continue;
			const half = Math.sqrt(o.r * o.r - across * across);
			if (toward + half <= 0) continue;
			if (y + Math.max(0, toward - half) * rise < o.h) return false;
		}
		for (let d = 0.15; y + d * rise < 1.6; d += 0.15) {
			const qx = px + d * Math.SQRT1_2;
			const qz = pz + d * Math.SQRT1_2;
			for (const k2 of solids) if (k2.h > y + d * rise && solidDist(k2, qx, qz) < 0.04) return false;
		}
	}
	return true;
}
/**
 * Where the robot's paw work is done, in its body's frame, forward and up: under the front of its head and over its
 * barrel's shoulder, the one place both hands get to before its chest (its shoulders are 0.8 m apart and its arms 0.44 m
 * long). There each hand's middle must be at least `THORN_SIDE` off its middle line, or the arm is through its barrel
 * or its head (body.ts `armRoom`, every place scanned): so it holds the paw in one hand at the paw's side, the paw that
 * much over to that hand, and works at the pad with the other's fingertips from the other side. It crouches right down
 * (`THORN_SQUAT`) and bows until the paw is there, standing this far from the paw (along the ground): far enough that
 * its bowed head stays over the fox's turned-away one.
 */
const THORN_WORK: readonly [number, number] = [0.31, 0.61];
const THORN_SIDE = 0.14;
const THORN_REACH = 0.6;
/** A hand's way in to the paw, in the frame of a right hand (mirrored for the left): first out at its side and up, then in front at the paw's height. */
const THORN_WAY: readonly [V3, V3] = [[0.12, 0.66, 0.58], [0.3, 0.64, 0.34]];
/** How deep it bows at most, and how far it sinks on its feet to the paw (less where the bow then wants more: `THORN_RIM`). */
const THORN_BOW = 0.74;
const THORN_SQUAT = 1;
/**
 * How far it may bow on its seat: its barrel's bottom rim comes down `THORN_RIM` times the bow's sine, and stays
 * `THORN_CLEAR` over the ground. (Fitted to the barrel's mesh, hull.ts `meshGround`, with 2 cm to spare at every
 * crouch.) Crouched right down it may bow only a little; so where the paw needs a deep bow it crouches less.
 */
const THORN_RIM = 0.2535;
const THORN_CLEAR = 0.005;
/** The holding hand's middle from the paw's line: the forearm's half thickness and the leg's (hull.ts), and a finger's breadth of fur. */
const THORN_GRIP = 0.112;
/** How far round under the leg the holding hand is, off square to its side (radians): it cradles it from below, so the paw is seen over it. */
const THORN_UNDER = 0.3;
/**
 * Where on the sore lower foreleg the holding hand may take it: down its bone (actors.ts: the sock, over the paw at
 * the leg's foot), nearest the paw first (`Robot.thornHold`). Nearer the paw than these, the hand would be on the pad
 * the other works at; and the paw is held out over its barrel's shoulder (`THORN_WORK`), so a hand there is in it.
 */
const THORN_LEG: readonly number[] = [-0.12, -0.11, -0.1, -0.09, -0.08, -0.07, -0.06];
/** How far it steps in toward the paw at most, its arm short of the leg from where it stands (`Robot.thornHold`); and how short its arm must be for that (its sway and roll as it works move the leg about this much in its frame). */
const THORN_IN = 0.15;
/** How far in toward its barrel's middle `Sim.fault('reach')` asks for its right hand (metres). */
const PLANT_REACH = 0.1;
const THORN_SHORT = 0.02;
/**
 * How far out to its own side the holding hand may be set off the leg, nearest first, where its arm has no room at
 * the leg itself (`Robot.thornHold`): a near-straight arm to the leg grazes its barrel's shoulder, and an arm solved
 * into that is swung round out of it or left hanging. Out to its side swings the arm's line off the barrel.
 */
const THORN_OFF: readonly number[] = [0, 0.01, 0.02, 0.03];
/** How far round the fox turns its head from the paw while it is seen to (radians, its head's yaw, to its side away from the eye). */
const THORN_AWAY = 1.75;
/** The pad's middle in the sore leg's lower bone (hull.ts: the paw's capsule); the thorn stands out of it along the bone. */
export const THORN_PAD: V3 = [0.015, -0.149, 0];
/** How long past its time the fire story's gathering waits for a thorn being seen to (`Sim.thornHolds`): the whole of a morning and this long into the dusk, for the fox to limp out of the grass, be seen to and thank the robot. (Under `STORY_AT + 1 - GATHER_AT`, past which the gathering is not begun that day.) */
const THORN_HOLD = 11;
/** How far an arm's solver takes its elbow and hand toward the pose's in a step (`armToward`): this share of the way, and at most this far (metres). */
const ARM_EASE = 0.3;
const ARM_EASE_MOST = 0.06;
/** The furthest an arm found in itself is swung out of itself in one step, at the hand or the elbow (metres): under what hero-nav-check takes for a snap. */
const ARM_BACK_STEP = 0.05;
/** How far off the pose's hand an arm may hang, clear of everything, before it is brought back to it by its places (`Robot.giveWay`, metres). */
const ARM_LIFT_OFF = 0.03;
/** For how long it hangs so first (seconds): the solver brings a free arm to its pose in less. */
const ARM_LIFT_AFTER = 0.2;
/** How far ahead along its way back the solver is led, each step (metres, at the hand). */
const ARM_LIFT_AHEAD = 0.04;
/**
 * The acts in which a hand hanging off its pose is led back to it (`ARM_LIFT_OFF`): the hands at the thorn's paw,
 * both meant to be there, before the fox's chest, once it is taken (in `pawTake`, the bow coming, it led them to
 * where the pose had been: hero-reach-check). Everywhere, it moved arms the solver had held back for a reason (a
 * forearm into the feeder at the works, a hand shaking against the fox in pet: hero-collide-check).
 */
const LEADS = { thornPull: 1, bandageWrap: 1 } as const;
/** How far from the robot's middle the fox stands to lick its hand, after. */
const THORN_THANK = 1.3;
/**
 * How far out to either side of its middle a robot bowed at the paw has its arms, on their way in (`THORN_WAY`) and
 * there, at the elbows; and how far on before it, its step in (`THORN_IN`) with them (metres: hero-reach-check).
 */
const THORN_ARMS_OUT = 0.6;
const THORN_ARMS_AHEAD = 0.9;
/**
 * The way the working arm's elbow is out, in its body's frame (its own side's, `elbowAt`): out and down. Out to the
 * side at the shoulder's height, its upper arm lay out straight to the side, where its pitch and twist turn about
 * one line: a little way in of its hand there was half a turn of them, which `Give` eases by, and the hand swung
 * 0.3 m off the paw for a third of a second as it came in (hero-reach-check).
 */
const THORN_WORK_POLE: V3 = [0, -0.7, 1];
/** Whether (x, z) is in a puddle, grown by `by` metres. */
/**
 * Whether a body standing at (x, z), `r` wide and `h` tall, is in the way of the fire's mirror image. From this
 * camera (looking down at `TILT` along -x -z) a thing's reflection in standing water lies straight below it on the
 * picture: the firebox door's lies on the stone `rise / tan(TILT)` toward the eye from the door's foot, and a body
 * hides the ground behind it for `h / tan(TILT)`. So: in the door's column, from just behind the image to as far
 * before it as the body is tall.
 */
const TILT = Math.PI / 6;
export function hidesFire(x: number, z: number, r: number, h: number): boolean {
	const door = PLACES.door;
	const across = (x - door[0] - (z - door[2])) / Math.SQRT2;
	const toward = (x - door[0] + (z - door[2])) / Math.SQRT2;
	const image = door[1] / Math.tan(TILT);
	return Math.abs(across) < 0.4 + r && toward > image - 0.9 - r && toward < image + 0.5 + h / Math.tan(TILT);
}

/** The ground's height under a foot: the slabs' top, or the earth. */
/** (world.ts `groundAt`, for the walkers' importers.) */
export { groundAt };

/**
 * The ground under each foot. A planted foot stands on the ground that is under it: on the slab's top, in the
 * pool's floor, on the path, to the millimetre. A foot in the air goes from the height it left to the height it
 * is coming down on over its swing (the slabs stand a step above the earth: swung over a slab's edge it climbs or
 * drops that step in the air, not in one frame and not after it has landed), so it arrives on the ground and not
 * above or in it. The body above takes its height from these.
 */
class Footing {
	y: number[];
	/** The ground each foot left, and the ground under it as it flies, eased over a frame or two. */
	private from: number[];
	private under: number[];
	private swung: number[];
	constructor(feet: { x: number; z: number }[]) {
		this.y = feet.map((f) => groundAt(f.x, f.z));
		this.from = this.y.slice();
		this.under = this.y.slice();
		this.swung = this.y.map(() => 0);
	}
	/** `level`: the one the walker stands on (`Mover.level`): its feet are on that level's top. */
	update(feet: { x: number; z: number; planted?: boolean; swing?: number; tx?: number; tz?: number; left?: number }[], dt: number, level: Level = 0): number[] {
		feet.forEach((f, i) => {
			const g = groundAt(f.x, f.z, level);
			if (f.planted !== false) {
				// (Come down a hair off it, or lying with no step taken: the last of the way in a frame or two.)
				this.y[i] = Math.abs(g - this.y[i]) < 0.004 ? g : ease(this.y[i], g, dt, 0.03);
				this.from[i] = this.y[i];
				this.under[i] = this.y[i];
				this.swung[i] = 0;
				return;
			}
			// (Off again the step it came down, at a run: it leaves from where it is, not from where it left before.)
			const sw = f.swing ?? 1;
			if (sw < this.swung[i] - 0.3) this.from[i] = this.y[i];
			this.swung[i] = sw;
			// (The ground where it is making for, which it knows from the moment it lifts: eased, for a landing place
			// that shifts across a slab's edge as the body changes its pace.)
			// (A short step, three frames up onto a slab, knows its ground the sooner.)
			const tau = Math.min(0.025, (f.left ?? 0) * 0.3);
			const to = groundAt(f.tx ?? f.x, f.tz ?? f.z, level);
			this.under[i] = tau > 1e-4 ? ease(this.under[i], to, dt, tau) : to;
			// (There by the time it lands, whenever that is: a step cut short comes down as true as a whole one.)
			this.y[i] += (this.under[i] - this.y[i]) * Math.min(1, dt / Math.max((f.left ?? 0) * 0.7, dt));
		});
		return this.y;
	}
	/** The feet's ground set outright (in a jump: under them is the arc, `arcY`), for the ground after to go on from. */
	set(y: readonly number[]) {
		y.forEach((v, i) => {
			this.y[i] = this.from[i] = this.under[i] = v;
			this.swung[i] = 0;
		});
		return this.y;
	}
}

/**
 * A place to put a foot down near (x, z), stepping along (ux, uz): there, if the ground is level for the foot's
 * half-length all round it; else a little further on or short of it, or to a side, at the first place where it is.
 * No foot comes down astride a slab's edge, toes on the stone and heel over the drop.
 */
/**
 * How high the place a body stands on is (`SURFACES`), as far as its looks go: a raised level's top; on the ground 0, as
 * though flat (its head's height, and so where it looks, does not follow the slabs and the earth's rise).
 */
const raised = (level: Level, x: number, z: number) => (level ? topAt(level, x, z) : 0);
const landing =
	(half: number, low: (x: number, z: number) => number, on: () => Level) =>
	(x: number, z: number, ux: number, uz: number): P2 => {
		const at = on();
		const ground = (px: number, pz: number) => groundAt(px, pz, at);
		const level = (px: number, pz: number) => {
			const g = ground(px, pz);
			// (Up on the machine, every paw down inside the edge of the place it stands on, `SURFACES`.)
			if (at && !within(SURFACES[at].at, px, pz, 0.01)) return false;
			// (Nor on a lump of slag, or with its edge under the foot.)
			if (low(px, pz) < half + 0.005) return false;
			return (
				Math.abs(ground(px + ux * half, pz + uz * half) - g) < 0.012 &&
				Math.abs(ground(px - ux * half, pz - uz * half) - g) < 0.012 &&
				Math.abs(ground(px - uz * half, pz + ux * half) - g) < 0.012 &&
				Math.abs(ground(px + uz * half, pz - ux * half) - g) < 0.012
			);
		};
		if (level(x, z)) return [x, z];
		for (const k of [1, -1, 2, -2, 3]) {
			const d = k * (half + 0.012);
			if (level(x + ux * d, z + uz * d)) return [x + ux * d, z + uz * d];
		}
		for (const k of [1, -1, 2, -2]) {
			const d = k * (half + 0.012);
			if (level(x - uz * d, z + ux * d)) return [x - uz * d, z + ux * d];
		}
		return [x, z];
	};

type Run<T = void> = Generator<void, T, void>;
export type Spot = { x: number; z: number; face: number };

// ---------------------------------------------------------------- moving a body

/** `burst`: the most speed of a leap (a dash's bounds), where it is more than `top`, a walk's or a run's. */
export type MoverCfg = { r: number; top: number; accel: number; decel: number; omega: number; alpha: number; burst?: number };
const CREEP = 0.22;

/** The most speed of a step backward or to the side, m/s. */
const BACK_STEP = 0.45;
export class Mover {
	v = 0;
	omega = 0;
	vx = 0;
	vz = 0;
	path: P2[] | null = null;
	private cum: number[] = [];
	private prog = 0;
	private total = 0;
	face: number | null = null;
	private vmax = 0;
	/** How long it has been refused its next step. */
	blocked = 0;
	private tight = 0;
	private leapT = 0;
	private leapV = 0;
	/** A jump to another level under way (`hop`). */
	flight: Flight | null = null;
	/** The level it stands on (world.ts `SURFACES`): 0, the ground, but for the fox up on the machine. A jump (`HOPS`) changes it. */
	level: Level = 0;

	constructor(
		public x: number,
		public z: number,
		public h: number,
		readonly cfg: MoverCfg,
	) {}

	go(path: P2[], face: number | null, vmax: number) {
		this.path = path;
		this.sidling = false;
		this.cum = [0];
		for (let i = 1; i < path.length; i++) this.cum.push(this.cum[i - 1] + Math.hypot(path[i][0] - path[i - 1][0], path[i][1] - path[i - 1][1]));
		this.total = this.cum[this.cum.length - 1];
		this.prog = 0;
		this.face = face;
		this.vmax = Math.min(vmax, this.cfg.top);
		this.blocked = 0;
	}
	/** Turns on the spot to `face`: the short way round, or the way told (`dir` 1 or -1, as the heading counts). */
	turn(face: number, dir = 0) {
		this.face = face;
		this.dir = dir;
	}
	private dir = 0;
	/** The fastest it may turn just now (close quarters: a long body turns with care). */
	turnCap = Infinity;
	/** A few steps straight to `to` without turning that way first (back, or to the side), coming round to `face` as it goes. */
	sidle(to: P2, face: number, vmax: number) {
		this.go([[this.x, this.z], to], face, vmax);
		this.sidling = true;
	}
	private sidling = false;
	/**
	 * Through a run of poses in close quarters (nav.ts `poseSearch`): to each in a straight line whichever way the
	 * body is heading (forward, back or to the side), coming round to its heading on the way; a pose at the place it
	 * already is, is a turn on the spot.
	 */
	follow(poses: Pose[], vmax: number) {
		this.halt();
		this.poses = poses.length ? poses : null;
		this.at = 0;
		this.vmax = Math.min(vmax, this.cfg.top);
		this.blocked = 0;
	}
	private poses: Pose[] | null = null;
	private at = 0;
	/** What it is making for, for a trace. */
	get making(): string {
		const f = (v: number) => v.toFixed(2);
		if (this.poses) return `pose ${this.at + 1} of ${this.poses.length}: ${this.poses.slice(this.at).map((q) => `(${f(q[0])}, ${f(q[1])}, ${f(q[2])})`).join(' ')}`;
		if (this.path) return `a path, ${f(this.left)} m left`;
		return this.face === null ? 'nothing' : `facing ${f(this.face)}`;
	}
	halt() {
		this.path = null;
		this.face = null;
		this.poses = null;
	}
	/**
	 * A jump to (bx, bz) on level `to` from where it stands (world.ts `HOPS`), its top `clear` over the higher end's:
	 * thrown as a body is (`Flight`), so the time it takes is the arc's. It goes that way, nothing stops it, and what is
	 * left of its turn to face that way it twists through in the first `TWIST` of the jump. Returns how long it is in the
	 * air.
	 */
	hop(to: Level, bx: number, bz: number, clear: number): number {
		if (!(clear >= 0)) throw new Error(`Mover.hop: a jump's top must be over its higher end, and clear is ${clear} (world.ts HOPS)`);
		this.halt();
		const y0 = groundAt(this.x, this.z, this.level);
		const y1 = groundAt(bx, bz, to);
		const d = y1 - y0;
		// (The bow `k` of y = y0 + d u + 4 k u (1 - u) whose top is `clear` over the higher end; g = 8 k / dur².)
		const H = Math.max(0, d) + clear;
		const b = 16 * H - 8 * d;
		const k = (b + Math.sqrt(Math.max(0, b * b - 64 * d * d))) / 32;
		const dur = Math.sqrt((8 * k) / GRAVITY);
		this.flight = { ax: this.x, az: this.z, bx, bz, y0, y1, k, dur, t: 0, to, up: d >= 0, h0: this.h, h1: this.h + turnTo(this.h, headingOf(bx - this.x, bz - this.z)) };
		this.v = 0;
		this.omega = 0;
		return dur;
	}
	get hopping() {
		return this.flight !== null;
	}
	/** A jump straight ahead: `dist` metres in `t` seconds. */
	leap(dist: number, t: number) {
		this.halt();
		this.leapT = t;
		this.leapV = Math.min(dist / t, this.cfg.burst ?? this.cfg.top);
	}
	get leaping() {
		return this.leapT > 0;
	}
	get arrived() {
		return this.path === null && this.face === null && this.poses === null && this.v < 0.01 && this.flight === null;
	}
	/** Standing where it is: no path, no speed. It may still be turning on the spot. */
	get still() {
		return this.path === null && this.v < 0.02 && this.leapT <= 0 && this.flight === null && !(this.poses && this.walking);
	}
	/** In a run of poses, with ground still to cover (not only turning). */
	private get walking(): boolean {
		const p = this.poses;
		if (!p) return false;
		for (let i = this.at; i < p.length; i++) if (Math.hypot(p[i][0] - this.x, p[i][1] - this.z) > 0.03) return true;
		return false;
	}
	/** How far there is still to walk. */
	get left() {
		return this.path ? this.total - this.prog : 0;
	}
	/** The point `ahead` metres further along the path than the body is. */
	pointAhead(ahead: number): P2 {
		return this.pointAt(this.prog + ahead);
	}
	private pointAt(s: number): P2 {
		const p = this.path as P2[];
		const q = clamp(s, 0, this.total);
		let i = 1;
		while (i < p.length - 1 && this.cum[i] < q) i++;
		const len = this.cum[i] - this.cum[i - 1] || 1;
		const t = (q - this.cum[i - 1]) / len;
		return [p[i - 1][0] + (p[i][0] - p[i - 1][0]) * t, p[i - 1][1] + (p[i][1] - p[i - 1][1]) * t];
	}
	/** Moves `prog` to the path's nearest point at or beyond where it was. */
	private project() {
		const p = this.path as P2[];
		let best = this.prog;
		let bd = Infinity;
		for (let i = 1; i < p.length; i++) {
			if (this.cum[i] < this.prog - 1e-6 || this.cum[i - 1] > this.prog + 0.7) continue;
			const ax = p[i - 1][0];
			const az = p[i - 1][1];
			const dx = p[i][0] - ax;
			const dz = p[i][1] - az;
			const len = this.cum[i] - this.cum[i - 1] || 1e-6;
			let t = ((this.x - ax) * dx + (this.z - az) * dz) / (len * len);
			t = clamp(t, Math.max(0, (this.prog - this.cum[i - 1]) / len), 1);
			const d = Math.hypot(this.x - (ax + dx * t), this.z - (az + dz * t));
			if (d < bd - 1e-9) {
				bd = d;
				best = this.cum[i - 1] + t * len;
			}
		}
		this.prog = best;
	}

	/** One step. `free`: whether the body may stand at a point, heading a way. `slow`: 0..1, to give way. */
	step(dt: number, free: (x: number, z: number, h: number) => boolean, slow = 1) {
		const f = this.flight;
		if (f) {
			// In a jump: along its arc, up first and then over (out first and then down), and on the other level as it lands.
			f.t = Math.min(f.dur, f.t + dt);
			const p = flown(f);
			const nx = f.ax + (f.bx - f.ax) * p;
			const nz = f.az + (f.bz - f.az) * p;
			this.vx = (nx - this.x) / dt;
			this.vz = (nz - this.z) / dt;
			this.v = Math.hypot(this.vx, this.vz);
			this.x = nx;
			this.z = nz;
			this.h = f.h0 + (f.h1 - f.h0) * smooth(0, TWIST, f.t / f.dur);
			this.omega = 0;
			if (f.t >= f.dur) {
				this.level = f.to;
				this.flight = null;
				this.v = this.vx = this.vz = 0;
			}
			return;
		}
		const c = this.cfg;
		const om = Math.min(c.omega, this.turnCap);
		let creep: number | null = null;
		let vt = 0;
		let wt = 0;
		const leaping = this.leapT > 0;
		if (leaping) {
			// In the air it goes as it was thrown; it lands with most of its speed spent.
			this.leapT -= dt;
			this.omega = 0;
			this.v = this.leapT > 0 ? this.leapV : Math.min(this.leapV, 0.45);
		} else if (this.poses) {
			const p = this.poses;
			let q = p[this.at];
			let d = Math.hypot(q[0] - this.x, q[1] - this.z);
			let e = q[2] - this.h;
			while (d < 0.025 && Math.abs(e) < 0.05 && this.at < p.length - 1) {
				q = p[++this.at];
				d = Math.hypot(q[0] - this.x, q[1] - this.z);
				e = q[2] - this.h;
			}
			if (d < 0.012 && Math.abs(e) < 0.02 && Math.abs(this.omega) < 0.3) this.poses = null;
			else {
				// How far there is still to go, for the speed to come down to nothing at the end and not before.
				let left = d;
				for (let i = this.at + 1; i < p.length; i++) left += Math.hypot(p[i][0] - p[i - 1][0], p[i][1] - p[i - 1][1]);
				if (d > 0.012) {
					creep = headingOf(q[0] - this.x, q[1] - this.z);
					// (Forward at a walk; backward and sideways at a careful step, whatever its hurry: no body runs
					// backward, and its feet could not keep under it.)
					const fwd = Math.abs(turnTo(this.h, creep)) < 0.8;
					vt = Math.min(fwd ? this.vmax : Math.min(this.vmax * 0.6, BACK_STEP), Math.sqrt(2 * c.decel * 0.6 * left) + 0.04, d * 8 + (this.at < p.length - 1 ? 0.25 : 0.02)) * slow;
					// It comes round as it goes, to be heading that way as it gets there.
					const t = d / Math.max(this.v, 0.15);
					wt = clamp(e / Math.max(t, 0.12), -om, om);
				} else wt = clamp(e * 6, -om, om);
			}
		} else if (this.path) {
			this.project();
			const end = this.path[this.path.length - 1];
			const dEnd = Math.hypot(end[0] - this.x, end[1] - this.z);
			if (this.sidling || (this.total - this.prog < CREEP && dEnd < CREEP * 1.6)) {
				// The last steps: straight onto the mark, turning to face the way it will stand.
				if (dEnd < 0.015) {
					this.path = null;
					this.sidling = false;
				} else {
					creep = headingOf(end[0] - this.x, end[1] - this.z);
					vt = Math.min(this.vmax * (this.sidling ? 1 : 0.6), Math.abs(turnTo(this.h, creep)) < 0.8 ? Infinity : BACK_STEP, dEnd * 4 + 0.015) * slow;
					wt = clamp(turnTo(this.h, this.face ?? creep) * 5, -om, om);
				}
			} else {
				const look = this.tight > 0 ? 0.12 : clamp(0.26 + 0.42 * this.v, 0.2, 0.75);
				const tgt = this.pointAt(this.prog + look);
				const want = headingOf(tgt[0] - this.x, tgt[1] - this.z);
				const e = turnTo(this.h, want);
				wt = clamp(e * 5.5, -om, om);
				// It turns toward its way before it goes, and slows where the way bends ahead.
				const align = clamp(1 - (Math.abs(e) - 0.3) / 0.75);
				const far = this.pointAt(this.prog + look + 0.5);
				const bend = Math.hypot(far[0] - tgt[0], far[1] - tgt[1]) > 0.05 ? Math.abs(turnTo(want, headingOf(far[0] - tgt[0], far[1] - tgt[1]))) : 0;
				const corner = 1 - 0.5 * clamp(bend / 1.2);
				const brake = Math.sqrt(2 * c.decel * 0.8 * Math.max(0, this.total - this.prog - CREEP * 0.6)) + this.vmax * 0.25;
				vt = Math.min(this.vmax * align * corner, brake) * slow * (this.tight > 0 ? 0.55 : 1);
			}
		} else if (this.face !== null) {
			const e = turnTo(this.h, this.face);
			if (Math.abs(e) < 0.02 && Math.abs(this.omega) < 0.25) this.face = null;
			// (Told to go the long way round: that way until the short way is the same way.)
			else wt = this.dir !== 0 && Math.sign(e) !== this.dir ? this.dir * om : clamp(e * 5, -om, om);
			if (this.face === null) this.dir = 0;
		}
		// A body going one way at speed does not go another in a step: asked to (a new mark behind it, a step back
		// out of the robot's way), it pulls up along the way it was going first, its feet under it, and then goes.
		let carry: number | null = null;
		if (!leaping && this.v > 0.3) {
			const was = Math.hypot(this.vx, this.vz);
			if (was > 0.3) {
				const going = headingOf(this.vx, this.vz);
				if (Math.abs(turnTo(going, creep ?? this.h + this.omega * dt)) > 0.7) {
					carry = going;
					vt = 0;
				}
			}
		}
		if (!leaping) {
			this.omega += clamp(wt - this.omega, -c.alpha * dt, c.alpha * dt);
			this.v += clamp(vt - this.v, -c.decel * (carry === null ? 1 : 1.6) * dt, c.accel * dt);
			if (this.v < 1e-4) this.v = 0;
		}
		// The turn and the step are taken together if the body fits where they leave it; else whichever of them it
		// does fit; else neither, and it stands.
		const h2 = leaping ? this.h : this.h + this.omega * dt;
		const turning = h2 !== this.h;
		this.tight = Math.max(0, this.tight - dt);
		if (this.v > 0) {
			const d = dirOf(carry ?? creep ?? h2);
			const nx = this.x + d[0] * this.v * dt;
			const nz = this.z + d[1] * this.v * dt;
			if (free(nx, nz, h2)) {
				this.vx = d[0] * this.v;
				this.vz = d[1] * this.v;
				this.x = nx;
				this.z = nz;
				this.h = h2;
				this.blocked = 0;
				return;
			}
			// Refused: stand, keep closer to the planned line for a while, and let the routine think again. (It may
			// still come round to its way where it stands.)
			this.v = 0;
			this.leapT = 0;
			this.blocked += dt;
			this.tight = 1;
			if (turning && free(this.x, this.z, h2)) this.h = h2;
			else this.omega = 0;
		} else if (turning) {
			if (free(this.x, this.z, h2)) {
				this.h = h2;
				if (!this.path) this.blocked = 0;
			} else {
				this.omega = 0;
				this.blocked += dt;
			}
		}
		this.vx = 0;
		this.vz = 0;
	}
}

// ---------------------------------------------------------------- the two of them

/** The first `len` metres of a way (its points up to there, and the point there). */
function along(way: readonly P2[], len: number): P2[] {
	const out: P2[] = [way[0]];
	for (let i = 1; i < way.length && len > 0; i++) {
		const [ax, az] = way[i - 1];
		const [bx, bz] = way[i];
		const seg = Math.hypot(bx - ax, bz - az);
		if (seg >= len) {
			out.push([ax + ((bx - ax) * len) / seg, az + ((bz - az) * len) / seg]);
			break;
		}
		out.push(way[i]);
		len -= seg;
	}
	return out;
}
/** 1 inside a..b, easing over `e` at each end. */
const span = (x: number, a: number, b: number, e = 0.2) => smooth(a, a + e, x) * (1 - smooth(b - e, b, x));
const bump = (x: number, at: number, w: number) => Math.exp(-((x - at) ** 2) / (w * w));
const SCRATCH: M4[] = [];
/**
 * The robot's arm poses are places (rig.ts `Reach`: the hand's and the elbow's, in the body's frame, written for the
 * right arm). `arm` gives the places a set of joint angles puts them at, for a pose first written so; `reach` is a
 * hand place with the elbow out, a little back and down (or to the side of the arm `pole` points); `mixArm` goes from
 * one to another in a straight line, which the two-bone solve then makes an arm of.
 */
const arm = (pitch: number, spread: number, bend: number, twist = 0): Reach => armPlaces({ pitch, spread, bend, twist });
const reach = (x: number, y: number, z: number, pole: V3 = POLE): Reach => elbowAt(1, [x, y, z], pole);
/**
 * Its hands on its knees as it leans in to peer at the kettle (`kettlePeer`; the left, as `kettleLid` begins). At the
 * kettle's spot the stove is ahead and to its right (`SPOTS.kettle` turns it to show its face), and the arm does not
 * give way to the stove (`armGivesTo`): 0.36 ahead the right hand went 8 cm into it; 0.2 ahead, at full lean, each
 * part of the arm is 6.9 cm clear of it and 6.8 cm clear of its own barrel and head.
 */
const PEER_HANDS = reach(0.2, 0.3, 0.45);
const mixArm = (a: Reach, b: Reach, k: number): Reach => ({ hand: lerp3(a.hand, b.hand, k), elbow: lerp3(a.elbow, b.elbow, k) });
/** The least room a forearm keeps from its own barrel (`clearOfBarrel`). */
const BARREL_ROOM = 0.008;
/**
 * An arm (the right's frame) with its hand carried straight out from the barrel's axis, a centimetre at a time, till
 * its forearm keeps `BARREL_ROOM` from the barrel; its elbow solved again, bent the way it was. (A blend of places
 * between a hand at its side and one at its chest cuts through the barrel's bulge.)
 */
function clearOfBarrel(r: Reach): Reach {
	const fore = ARM_BALLS.filter(([bone]) => bone === 1);
	const room = (q: Reach) =>
		Math.min(...fore.map(([, down, rad]) => {
			const t = down / RB.fore;
			return barrelDist([q.elbow[0] + (q.hand[0] - q.elbow[0]) * t, q.elbow[1] + (q.hand[1] - q.elbow[1]) * t, q.elbow[2] + (q.hand[2] - q.elbow[2]) * t]) - rad;
		}));
	if (room(r) >= BARREL_ROOM) return r;
	const out = Math.hypot(r.hand[0], r.hand[2]) || 1;
	const pole: V3 = [r.elbow[0] - RB.shoulder[0], r.elbow[1] - RB.shoulder[1], r.elbow[2] - RB.shoulder[2]];
	let q = r;
	for (let i = 1; i <= 12; i++) {
		const k = 1 + (0.01 * i) / out;
		q = elbowAt(1, [r.hand[0] * k, r.hand[1], r.hand[2] * k], pole);
		if (room(q) >= BARREL_ROOM) break;
	}
	return q;
}
const IDENT = translate(0, 0, 0);
/**
 * How far a hand laid on the fox goes into its body as drawn (hull.ts `Hull.room`, whose pieces hold the mesh with a
 * little to spare): the coat's tips, on it and not through it.
 */
const TOUCH_PRESS = 0.004;
/** How far a hand laid on the fox's head may come down from where the act puts it, to lie on the coat (`onFur`). */
const TOUCH_DROP = 0.08;
/** How far back along its way in a hand laid on the fox is looked for, at most, and in what steps (metres). */
const TOUCH_BACK = 0.25;
const TOUCH_STEP = 0.01;
/** Where the hand as drawn begins down its forearm, from the elbow (metres): its balls from here on are what touch. */
const HAND_FROM = 0.17;
/** The way out a hand's deepest ball has from the fox (`Hull.room`'s `out`), written by `onFur`. */
const TOUCH_WAY = new Float64Array(4);
/** How high over the straight way greet's pat brings its hand in and takes it away, at the middle of the blend (metres). */
const PAT_ARC = 0.12;
/** How far a laying arm's pieces short of its hand (`armKept`) keep off the fox as drawn (metres). */
const ARM_KEEP = 0.004;
/**
 * A laying arm's pieces as drawn that keep out of the fox (`Robot.giveWay`): hull.ts `boneBalls` of its upper arm and of
 * its forearm short of the hand (`HAND_FROM`: the hand's lie on the coat, `onFur`), as [bone (0 upper, 1 fore), x, y, z, r,
 * how far off it keeps] in the bone's frame.
 */
const ARM_KEPT: { balls: number[][] | null } = { balls: null };
function armKept(): readonly number[][] {
	if (!ARM_KEPT.balls) {
		const out: number[][] = [];
		const up = boneBalls(ABONE.robotArmR, IDENT, []);
		for (let o = 0; o < up.length; o += 4) out.push([0, up[o], up[o + 1], up[o + 2], up[o + 3], ARM_KEEP]);
		const fo = boneBalls(ABONE.robotForeR, IDENT, []);
		for (let o = 0; o < fo.length; o += 4) if (-fo[o + 1] < HAND_FROM) out.push([1, fo[o], fo[o + 1], fo[o + 2], fo[o + 3], ARM_KEEP]);
		ARM_KEPT.balls = out;
	}
	return ARM_KEPT.balls;
}
/** The way out a laying arm's piece has from the fox (`Hull.room`'s `out`), written by `Robot.giveWay`. */
const ARM_WAY = new Float64Array(4);
const HAND_DRAWN: { balls: (readonly [number, number])[] | null } = { balls: null };
/**
 * The hand as drawn (hull.ts `boneBalls` of the forearm, past `HAND_FROM`): each ball's distance down the forearm
 * from the elbow, and its radius. (On the forearm's line: the mesh's balls are within a centimetre of it.)
 */
function handDrawn(): readonly (readonly [number, number])[] {
	if (!HAND_DRAWN.balls) {
		const b = boneBalls(ABONE.robotForeR, IDENT, []);
		const out: (readonly [number, number])[] = [];
		for (let o = 0; o < b.length; o += 4) if (-b[o + 1] >= HAND_FROM) out.push([-b[o + 1], b[o + 3]]);
		HAND_DRAWN.balls = out;
	}
	return HAND_DRAWN.balls;
}
/**
 * Of the ways one arm is written by its angles (`armAngles`' own; its twin, the pitch and the twist on a half turn and
 * the spread over its quarter turn; either on whole turns), the one nearest `like`: the same arm, the same hand.
 */
function armNear(a: readonly number[], like: readonly number[]): number[] {
	const at = (v: number, to: number) => to + Math.atan2(Math.sin(v - to), Math.cos(v - to));
	const one = [at(a[0], like[0]), at(a[1], like[1]), a[2], at(a[3], like[3])];
	const two = [at(a[0] + Math.PI, like[0]), at(Math.PI - a[1], like[1]), a[2], at(a[3] + Math.PI, like[3])];
	const far = (b: readonly number[]) => Math.abs(b[0] - like[0]) + Math.abs(b[1] - like[1]) + Math.abs(b[3] - like[3]);
	return far(two) < far(one) ? two : one;
}
/**
 * An arm's solver (`Give`) eased toward its pose by its places, not by its angles: the elbow and the hand go a share of
 * the straight way to the pose's (`ARM_EASE`), the arm's lengths kept, and are written as the angles nearest the ones
 * it had (`armNear`). By its angles, an arm near its spread's quarter turn (the upper arm out level at its side, a hand
 * bowed to a paw), where the pitch and the twist turn about one line, swung the long way round: the pose's angles there
 * go two radians for a centimetre of hand, the solver's went after them a tenth of a radian a step through arms that
 * are neither, and the thorn's holding hand went 0.28 m off at the bow for a third of a second (hero-reach-check).
 */
const armToward =
	(side: number) =>
	(from: readonly number[], to: readonly number[]): number[] => {
		const of = (a: readonly number[]) => {
			const r = robotArm(IDENT, side, { pitch: a[0], spread: a[1], bend: a[2], twist: a[3] });
			return { hand: r.hand, elbow: [r.fore[12], r.fore[13], r.fore[14]] as V3 };
		};
		const a = of(from);
		const b = of(to);
		const far = Math.max(Math.hypot(b.elbow[0] - a.elbow[0], b.elbow[1] - a.elbow[1], b.elbow[2] - a.elbow[2]), Math.hypot(b.hand[0] - a.hand[0], b.hand[1] - a.hand[1], b.hand[2] - a.hand[2]));
		if (far < 1e-6) return armNear(to, from);
		const k = Math.min(ARM_EASE, ARM_EASE_MOST / far);
		const sh: V3 = [RB.shoulder[0], RB.shoulder[1], side * RB.shoulder[2]];
		const on = (from: V3, p: V3, len: number): V3 => {
			const v = sub(p, from);
			const l = Math.hypot(v[0], v[1], v[2]) || 1;
			return [from[0] + (v[0] * len) / l, from[1] + (v[1] * len) / l, from[2] + (v[2] * len) / l];
		};
		const elbow = on(sh, lerp3(a.elbow, b.elbow, k), RB.upper);
		const hand = on(elbow, lerp3(a.hand, b.hand, k), RB.fore);
		const w = armAngles(side, { hand, elbow }, { pitch: from[0], spread: from[1], bend: from[2], twist: from[3] });
		return armNear([w.pitch, w.spread, w.bend, w.twist], from);
	};
/** The left arm's and the right's `armToward`, handed to their `Give.fit` each step (a Give keeps no function: state.ts). */
const ARM_TOWARD = [armToward(-1), armToward(1)] as const;

/** Half the width of a fox's middle: what a way along a ledge is planned for round what stands there (`Walker.grid`). */
const LEDGE = 0.12;
/** How far its paws are from its middle (rig.ts `FX.feet`): how far in from a ledge's edge its middle keeps, every way it faces. */
const PAWS = Math.max(...FX.feet.map(([a, b]) => Math.hypot(a, b)));
/** g, m/s²: a jump's arc is a thrown body's (`Mover.hop`). */
const GRAVITY = 9.8;
/**
 * A jump between levels as it is flown (`Mover.hop`): from (ax, az), its top `y0`, to (bx, bz) on level `to`, its top
 * `y1`; `dur` seconds, `t` of them gone. Its height is a thrown body's, a parabola in time with bow `k` (`arcY`); over
 * the ground it goes up first and then over, onto a ledge (`up`), or out first and then down (`flown`). It leaves
 * heading `h0` and is heading `h1` (its way) from `TWIST` of the way through.
 */
export type Flight = { ax: number; az: number; bx: number; bz: number; y0: number; y1: number; k: number; dur: number; t: number; to: Level; up: boolean; h0: number; h1: number };
/** How far through a jump (0 to 1) a body has twisted round to face its way, if it left not quite facing it. */
const TWIST = 0.4;
/** How far over the ground (0 to 1) a jump has gone at its `t`. */
const flown = (f: Flight) => {
	const u = f.t / f.dur;
	return f.up ? u * u : 1 - (1 - u) * (1 - u);
};
/** The height of a jump's arc (what the body is carried over: the top its feet would stand on) `u` (0 to 1) through it. */
export const arcY = (f: Flight, u: number) => f.y0 + (f.y1 - f.y0) * u + 4 * f.k * u * (1 - u);
abstract class Walker {
	mover: Mover;
	private readonly grids: Grid[] = [];
	/**
	 * Its way-finding on the level it stands on (world.ts `SURFACES`): the ground's, or that raised place's, made when
	 * first asked for. Up on a ledge the way is planned for the width of its middle, `LEDGE`, round what stands there,
	 * and `PAWS` in from the edge; its whole length is held to what stands there by its pose's own room, and its paws to
	 * the ledge (the fox's `free`); its nose and tail may be out over the edge.
	 */
	get grid(): Grid {
		const l = this.mover.level;
		return (this.grids[l] ??= l ? new Grid(Math.min(this.cfg.r, LEDGE), 0.02, SURFACES[l].solids, inset(SURFACES[l].at, PAWS - LEDGE)) : new Grid(this.cfg.r, 0.08, this.sim.solids));
	}
	stepper: Stepper;
	r: Rng;
	run: Run | null = null;
	/** The one-shot act playing now, how far in it is, and how long it lasts. */
	act = '';
	actT = 0;
	actDur = 1;
	/** What it is looking at, if anything, and how much. */
	gaze: V3 | null = null;
	private gazeUntil = 0;
	blinkAt = 2;
	blink = 0;
	/** How long the blink now begun takes to shut and open (`blinkGap`). */
	blinkLen = 0.16;
	/** At its story mark and waiting. */
	ready = false;
	/** The scene it is playing its part in (`Sim.scene`), or none. */
	inScene: SceneName | null = null;
	footing: Footing;
	/** Counts what it has done, for the check's report. */
	done: Record<string, number> = {};
	failed = 0;
	lastPoke = -1e9;

	constructor(
		readonly sim: Sim,
		readonly cfg: MoverCfg,
		at: Spot,
		feet: [number, number][],
		seed: number,
	) {
		this.mover = new Mover(at.x, at.z, at.face, cfg);
		this.stepper = new Stepper(feet.map(([fwd, side]) => ({ fwd, side })), { x: at.x, z: at.z, h: at.face, vx: 0, vz: 0, omega: 0 });
		this.footing = new Footing(this.stepper.feet);
		this.r = rng(seed);
		this.land = landing(cfg.r > 0.3 ? 0.07 : 0.03, (x, z) => sim.deck(this.mover.level).lows.at(x, z), () => this.mover.level);
	}
	/** Where a foot of its size may come down (level ground, off the lumps). */
	protected readonly land: (x: number, z: number, ux: number, uz: number) => P2;
	abstract other(): Walker;
	abstract life(): Run;
	/** Gets it on its feet and able to walk. */
	abstract rise(): Run;
	/** Awake and up to being disturbed. */
	get awake() {
		return true;
	}
	/** Whether it gets out of the other's way when the other walks at it. */
	get yields() {
		return false;
	}
	count(what: string) {
		this.done[what] = (this.done[what] ?? 0) + 1;
	}

	/** Whether this body may stand at (x, z) heading `h`: its circle clear of every footprint and of the other one's. */
	free(x: number, z: number, _h: number): boolean {
		if (!clear(x, z, this.cfg.r, this.sim.solids)) return false;
		const o = this.other().mover;
		// (The other up on another level is not in its way.)
		if (o.level !== this.mover.level) return true;
		const need = this.cfg.r + o.cfg.r + 0.03;
		const d = Math.hypot(x - o.x, z - o.z);
		// Never nearer than touching, unless the step takes it away.
		return d >= need || d > Math.hypot(this.mover.x - o.x, this.mover.z - o.z);
	}
	/** The other one as a plan sees it: what a way goes round, and what a goal must be clear of to be walked to while it stands there. */
	planDiscs(): Disc[] {
		const o = this.other().mover;
		if (o.level !== this.mover.level) return [];
		return [{ x: o.x, z: o.z, r: this.cfg.r + o.cfg.r + 0.05 }];
	}
	/** Whether a spot can be stood on now: clear, and not where the other stands or is going. */
	/** How tall it stands, for what it hides behind it on the picture. */
	get tall(): number {
		return 1.05;
	}
	/** Standing where it hides the fire's image in the water, while there is one (`Sim.mirror`). */
	get inMirror(): boolean {
		return this.sim.mirror && hidesFire(this.mover.x, this.mover.z, this.cfg.r, this.tall);
	}
	private mirrorFor = 0;
	/** Out of the fire's image: to the nearest open ground that does not hide it. */
	*clearMirror(): Run {
		const m = this.mover;
		const to = this.grid.refuge([m.x, m.z], this.planDiscs(), (x, z) => !hidesFire(x, z, this.cfg.r + 0.05, this.tall) && this.open({ x, z }), 5);
		this.count('clearMirror');
		if (!to || !(yield* this.goTo(to[0], to[1], null, this.cfg.r > 0.3 ? 0.5 : 0.9))) yield* this.wait(1.5);
	}
	open(s: { x: number; z: number }): boolean {
		if (!clear(s.x, s.z, this.cfg.r, this.sim.solids)) return false;
		// Nobody settles in the fire's mirror image.
		if (this.sim.mirror && hidesFire(s.x, s.z, this.cfg.r, this.tall)) return false;
		const o = this.other();
		const need = this.cfg.r + o.cfg.r + 0.05;
		// The other one standing there shuts it, unless it is one that will move over when it sees us coming.
		if (Math.hypot(s.x - o.mover.x, s.z - o.mover.z) < need && o.mover.still && !o.yields) return false;
		const g = o.mover.path;
		if (g && Math.hypot(s.x - g[g.length - 1][0], s.z - g[g.length - 1][1]) < need) return false;
		return true;
	}

	*wait(sec: number): Run {
		const until = this.sim.time + sec;
		while (this.sim.time < until) yield;
	}
	/** Plays a one-shot act to its end. */
	*play(name: string, dur: number): Run {
		this.act = name;
		this.actT = 0;
		this.actDur = dur;
		if (name === 'enter') this.sim.emit({ kind: 'key', x: this.mover.x, z: this.mover.z, time: this.sim.time + 0.36, strength: 1 });
		while (this.actT < dur) yield;
		this.act = '';
	}
	/**
	 * Plays an act to its end, telling each of `beats` (seconds into it) as it comes: a scene's moments. `wait`: a moment
	 * of it (`at` seconds in) held until `until` says the other has done what it waits for, or `most` seconds.
	 */
	*playBeats(name: string, dur: number, beats: readonly [number, Beat, number?, number?][], wait?: { at: number; until: () => boolean; most: number }): Run {
		this.act = name;
		this.actT = 0;
		this.actDur = dur;
		let next = 0;
		let held = 0;
		while (this.actT < dur) {
			if (wait && this.actT > wait.at && held < wait.most && !wait.until()) {
				held += this.actT - wait.at;
				this.actT = wait.at;
			}
			while (next < beats.length && this.actT >= beats[next][0]) {
				this.sim.beat(this, beats[next][1], beats[next][2] ?? 0, beats[next][3] ?? 1);
				next++;
			}
			yield;
		}
		this.act = '';
	}
	/** Waits until `done` says so, or `sec` seconds: whether it did. */
	*until(done: () => boolean, sec: number): Run<boolean> {
		const end = this.sim.time + sec;
		while (!done()) {
			if (this.sim.time >= end) return false;
			yield;
		}
		return true;
	}
	/** Starts an act and leaves it running (the caller ends it by starting another or calling `rest`). */
	hold(name: string, dur = 1e9) {
		if (this.act === name) return;
		this.act = name;
		this.actT = 0;
		this.actDur = dur;
	}
	rest() {
		this.act = '';
	}
	/** Turns on the spot to face `h`. */
	*turnTo(h: number): Run {
		yield* this.rise();
		this.mover.turn(h);
		while (this.mover.face !== null) yield;
	}
	/**
	 * Walks to (x, z) and faces `face` there. False if there is no way, or the way stayed shut: the caller picks
	 * something else. It plans again when its step is refused (the other one stood in the way).
	 */
	*goTo(x: number, z: number, face: number | null, speed: number): Run<boolean> {
		yield* this.rise();
		const m = this.mover;
		if (Math.hypot(x - m.x, z - m.z) < 0.03) {
			if (face !== null) yield* this.turnTo(face);
			return true;
		}
		let why = 'stopped four times on the way';
		let waited = 0;
		for (let tries = 0; tries < 4; tries++) {
			// A standing body is planned round; a walking one will have gone by then, unless it has already blocked us.
			const p = this.plan(x, z, this.other().mover.still || tries > 0);
			if (!p) {
				if (!this.grid.path([m.x, m.z], [x, z], [])) {
					why = 'no way at all';
					break;
				}
				// The other one stands in the only way: wait for it to move on, as one does, before thinking of something else.
				why = 'no way round the other one';
				const o = this.other().mover;
				// (Longer where the other is right there in a narrow place, busy at something: it is plainly the
				// thing to wait for.)
				if (waited > (Math.hypot(o.x - m.x, o.z - m.z) < 2.5 ? 18 : 7)) break;
				this.look([o.x, 0.6, o.z], 0.7);
				yield* this.wait(0.5);
				waited += 0.5;
				tries--;
				continue;
			}
			if (m.still && tries === 0) yield* this.windUp(p);
			m.go(p, face, speed);
			while (!m.arrived && m.blocked < (this.other().yields ? 3.5 : 0.6)) yield;
			if (m.arrived) return true;
			m.halt();
			yield* this.wait(0.25 + 0.4 * this.r());
		}
		m.halt();
		this.failed++;
		const o = this.other().mover;
		this.gaveUp.push(`${this.sim.time.toFixed(1)} s: ${why}, from (${m.x.toFixed(2)}, ${m.z.toFixed(2)}) to (${x.toFixed(2)}, ${z.toFixed(2)}); the other at (${o.x.toFixed(2)}, ${o.z.toFixed(2)})${o.still ? ' standing' : ' moving'}`);
		if (this.gaveUp.length > 200) this.gaveUp.shift();
		return false;
	}
	/** The last walks given up, said in words: what the nav check prints. */
	gaveUp: string[] = [];
	/** Things it would rather not walk through, though it can: planned round when there is a way round. */
	protected soft(): Disc[] {
		return [];
	}
	/** A way to (x, z) from where it is: round the other one if `roundOther`, and round what is `soft` if it can. */
	plan(x: number, z: number, roundOther: boolean): P2[] | null {
		const m = this.mover;
		const hard = roundOther ? this.planDiscs() : [];
		const soft = this.soft();
		if (soft.length) {
			const p = this.grid.path([m.x, m.z], [x, z], hard.concat(soft));
			if (p) return p;
		}
		const p = this.grid.path([m.x, m.z], [x, z], hard);
		// No way round the other one, but it is one that moves over: walk at it, and it will.
		if (!p && roundOther && this.other().yields) return this.grid.path([m.x, m.z], [x, z], []);
		return p;
	}
	/** Looks at a point for a while. */
	/** What a body does before the first step of a walk along `path` (nothing, unless it says so). */
	protected *windUp(_path: P2[]): Run {}
	look(at: V3 | null, sec = 1.5) {
		this.gaze = at;
		this.gazeUntil = this.sim.time + sec;
	}
	protected upkeep(dt: number) {
		// Stopped in the fire's mirror image (the fire came up, or the water did, where it already was): it moves out.
		this.mirrorFor = this.inMirror && this.mover.still && this.sim.story.phase === 'none' ? this.mirrorFor + dt : 0;
		if (this.mirrorFor > 1.2) {
			this.mirrorFor = -4;
			this.interrupt(this.clearMirror());
		}
		if (this.act) this.actT += dt;
		if (this.gaze && this.sim.time > this.gazeUntil) this.gaze = null;
		// Blinks: a quick shut and open, now and then twice.
		const t = this.sim.time;
		if (t > this.blinkAt + this.blinkLen) [this.blinkAt, this.blinkLen] = this.blinkGap(t);
		this.blink = t >= this.blinkAt ? Math.sin((Math.PI * (t - this.blinkAt)) / this.blinkLen) : 0;
	}
	/** When the next blink begins (the last has just ended at `t`) and how long it takes. */
	protected blinkGap(t: number): [number, number] {
		return [t + (this.r() < 0.2 ? 0.12 : 1.6 + 4.5 * this.r()), 0.16];
	}
	/** Drops what it is doing and starts `first` (then its life goes on). */
	interrupt(first?: Run) {
		this.mover.halt();
		this.rest();
		this.ready = false;
		this.inScene = null;
		const self = this;
		this.run = (function* (): Run {
			if (first) yield* first;
			yield* self.life();
		})();
	}
	protected advance() {
		if (!this.run) this.run = this.life();
		const run = this.run;
		const n = run.next();
		// (A routine may have put another in its own place while it ran.)
		if (n.done && this.run === run) this.run = this.life();
	}
}

// ---------------------------------------------------------------- the robot

/**
 * The robot's arm poses, as places in its body's frame (forward, up from the barrel's foot, out to the right), for
 * the right arm. Its head is as wide as its shoulders and stands on them, and its arms are short: a hand cannot get
 * over its head, so an arm that goes up goes up and OUT, clear of the head's side and its ear, where it shows from
 * any side. (body.ts `armClear` keeps every pose and every way from one to another out of the body besides; these
 * are written to be clear as they stand.)
 */
const ARM_HANG = arm(0.06, 0.1, 0.3);
/** Both hands on the key tops before it, elbows out (with the typing lean). */
const ARM_KEYS = reach(0.37, 0.5, 0.19);
/** How far round from facing its keys (radians) its hands start down off them, and are down. */
const DESK_TURN = [0.5, 0.9] as const;
/**
 * What it types, as a typist types: words of two to nine keys at six to eight a second, the hands mostly taking
 * turns; a short pause at each space, a longer one at each line's end (after its Enter), and now and then a
 * hesitation mid-word. Laid once, from its own seed, for `TYPE_LOOP` seconds, which then come round again: each
 * hand's keys as the instants it lands on them (`at`), each with the time its hand is up before it (`up`) and
 * whether it is the line's Enter (`enter`).
 */
const TYPE_LOOP = 240;
const TYPED = (() => {
	const r = rng(0x7e9);
	const keys = [
		{ at: [] as number[], up: [] as number[], enter: [] as boolean[] },
		{ at: [] as number[], up: [] as number[], enter: [] as boolean[] },
	];
	const press = (hand: number, at: number, enter = false) => {
		const k = keys[hand];
		const last = k.at.length ? k.at[k.at.length - 1] : -1;
		k.at.push(at);
		k.up.push(Math.min(0.13, at - last - 0.01));
		k.enter.push(enter);
	};
	let t = 0.4;
	let hand = 0;
	while (t < TYPE_LOOP - 2) {
		const words = 4 + Math.floor(r() * 5);
		for (let w = 0; w < words; w++) {
			const len = 2 + Math.floor(r() * 8);
			for (let k = 0; k < len; k++) {
				if (r() < 0.65) hand = 1 - hand;
				press(hand, t);
				t += r.in(0.12, 0.17) + (r() < 0.04 ? r.in(0.35, 0.8) : 0);
			}
			// The space (a thumb), then the word's pause.
			press(r() < 0.7 ? 1 : 0, t);
			t += r.in(0.2, 0.32);
		}
		// Enter, with the right little finger; then the line's pause.
		press(1, t, true);
		t += r.in(0.7, 1.2);
	}
	return keys;
})();
/**
 * The key a hand of the robot's typing is going for at second `t`: `id` (one per key, round after round), `land`
 * (the second it lands) and `lift` (how far the hand is up off the keys now: `sin²` over the time it is up, 0 as
 * it lands); null between keys. The hands' taps (`tapAt`) and the keys' sounds (`key` events) are both this.
 */
function typedKey(hand: number, t: number): { id: number; land: number; lift: number; enter: boolean } | null {
	const round = Math.floor(t / TYPE_LOOP);
	const u = t - round * TYPE_LOOP;
	const { at, up, enter } = TYPED[hand];
	let lo = 0;
	let hi = at.length;
	while (lo < hi) {
		const mid = (lo + hi) >> 1;
		if (at[mid] < u) lo = mid + 1;
		else hi = mid;
	}
	if (lo === at.length || at[lo] - u > up[lo]) return null;
	return { id: round * at.length + lo, land: t + (at[lo] - u), lift: Math.sin((Math.PI * (u - at[lo] + up[lo])) / up[lo]) ** 2, enter: enter[lo] };
}
/** Hands come up before the chest: startled, or in wonder. */
const ARM_UP = reach(0.36, 0.58, 0.34);
/** Its arms brought up and in to its chest for a turn on the spot (`Robot.turnClear`), over `dur` seconds: `reach` where the hands are. */
const ARMS_IN = { reach: reach(0.2, 0.68, 0.22), dur: 0.35, down: 0.6, settle: 0.01, most: 0.8 } as const;
/** Thrown up and out to its side, palm to what startled it (the hand on the eye's side; the other clutches at its chest). */
const ARM_FLINCH = reach(0.3, 0.7, 0.54);
/** How far round from the eye (radians) a robot with both hands up may stand: its barrel's turn (`show`, 0.7) brings it the rest of the way to where both hands are clear of its head. */
const TURN_TO_SHOW = 0.75;
/** Up and out, a V: the cheer. And wider and a little back: the stretch. */
const ARM_V = reach(0.04, 0.87, 0.62);
const ARM_Y = reach(-0.03, 0.8, 0.71);
/** A hand lifted off the keys, out to the side where it shows past the head from behind: over the last key. */
const ARM_OVER = reach(0.3, 0.76, 0.56);
/** Stretched up to the glass of a gauge, out past the head's side. */
const ARM_GLASS = reach(0.21, 0.83, 0.6);
/** A hand under the face plate's front edge: thinking. */
const ARM_CHIN = reach(0.33, 0.6, 0.15, [0.2, -1, 0.8]);
/**
 * A hand at the side of its head, the elbow out: thinking with its back to the eye, where a hand under the face plate
 * is hidden by the head whichever hand it is (`think`, by `BACK_TO_EYE`).
 */
const ARM_TEMPLE = reach(0.2, 0.74, 0.46, [0, -0.6, 1]);
/** How far round from the eye (radians) the robot faces where an act before its face goes to its head's side instead: from turned away to its back squarely to the eye. */
const BACK_TO_EYE = [2, 2.7] as const;
/** A hand flat at the brow's side, as high as it goes: shading its eyes. */
const ARM_BROW = reach(0.28, 0.8, 0.5, [0, -0.6, 1]);
/** A hand out before it, palm up: is it raining? */
const ARM_PALM = reach(0.43, 0.5, 0.35);
/**
 * Every act of the robot's (`Robot.makePose`'s cases), how long it is usually played, and which hands act in it and
 * so must show from the eye: `lead` the one on the eye's side (`Robot.leadR`), `right` the right one always, `both`,
 * or `none` (hands on the keys or at its sides); and `spot`, for an act only ever played at one place (`SPOTS`), facing
 * as it is there. scripts/hero-nav-check.ts plays each after each (the arms against the robot's own body in every
 * blend), and each with acting hands at eight facings, or at its spot: an acting hand must not be behind its head or
 * barrel from the eye. `turned`, for an act a scene places (`Sim.sceneSpot`, `Robot.comfortPart`): the turns from
 * facing the eye, in degrees the way its heading turns, at which it is ever played (`seenTurned`); the check plays it
 * at the facings in them.
 */
export const ROBOT_ACTS: Record<string, { dur: number; hands: 'lead' | 'right' | 'both' | 'none'; spot?: 'terminal' | 'gauge' | 'kettle'; turned?: readonly [number, number] }> = {
	type: { dur: 2, hands: 'none' },
	enter: { dur: 0.5, hands: 'lead', spot: 'terminal' },
	glance: { dur: 1.4, hands: 'none' },
	read: { dur: 1.4, hands: 'none' },
	think: { dur: 1.6, hands: 'lead' },
	gaugeLook: { dur: 1.3, hands: 'lead', spot: 'gauge' },
	gaugeTap: { dur: 1.5, hands: 'lead', spot: 'gauge' },
	ack: { dur: 1, hands: 'none' },
	nod: { dur: 0.8, hands: 'none' },
	kettlePeer: { dur: 1.6, hands: 'none', spot: 'kettle' },
	kettleLid: { dur: 2.6, hands: 'right', spot: 'kettle' },
	peer: { dur: 2.4, hands: 'none' },
	lookUp: { dur: 2.6, hands: 'lead' },
	wave: { dur: 1.4, hands: 'lead' },
	startle: { dur: 0.5, hands: 'lead' },
	storyKey: { dur: 1.5, hands: 'lead', spot: 'terminal' },
	toFox: { dur: 1.5, hands: 'none' },
	watch: { dur: 1.5, hands: 'none' },
	awe: { dur: 1.5, hands: 'both' },
	cheer: { dur: 2.5, hands: 'both' },
	powerDown: { dur: 2.6, hands: 'none' },
	powerUp: { dur: 2.3, hands: 'none' },
	stretch: { dur: 1.5, hands: 'both' },
	rainLook: { dur: 2.6, hands: 'lead' },
	wipe: { dur: 1.8, hands: 'lead' },
	handOut: { dur: 1.9, hands: 'lead' },
	peek: { dur: 2, hands: 'lead' },
	// Its quiet spells (`Robot.spellPart`): held still where it stands; a crumb held out on its palm for a bird. (A
	// spell plays them as long as it lasts, `SPELL.hold`, `CRUMB.hold`: these are a rehearsal's, the crumb's out and
	// back with a moment held between.)
	still: { dur: 2.5, hands: 'none' },
	crumb: { dur: 4.5, hands: 'lead' },
	// The scenes' (`SceneName`): a hand on the fox (to its head, or its back, wherever it is; out before the lead
	// shoulder when it is not near), a held look down at it, a start at a fire, the kettle.
	notice: { dur: 1.3, hands: 'none' },
	pet: { dur: 5.6, hands: 'lead' },
	pat: { dur: 2.6, hands: 'lead', turned: [-135, 90] },
	comfort: { dur: 7, hands: 'lead', turned: [-135, 135] },
	goodnight: { dur: 3.4, hands: 'lead', turned: [-135, 135] },
	alarm: { dur: 0.9, hands: 'lead' },
	kettleGrab: { dur: 1.2, hands: 'right', spot: 'kettle' },
	douse: { dur: 2.6, hands: 'right', turned: [-45, 135] },
	kettlePut: { dur: 1.2, hands: 'right', spot: 'kettle' },
	// (A visitor: its head round to the eyes in the dark and held there, its lamps up.)
	lamp: { dur: 4, hands: 'none' },
	// The thorn's (`thornPart`): crouched, a hand under the fox's paw; the other's tips at its pad, the tug and a flick;
	// the strip wound round it; the paw let go; a hand held low for the fox. Played side on to the eye (`Sim.thornAsk`).
	pawTake: { dur: THORN.take.dur, hands: 'lead', turned: [-135, 135] },
	thornPull: { dur: THORN.pull.dur, hands: 'lead', turned: [-135, 135] },
	bandageWrap: { dur: THORN.wrap.dur, hands: 'lead', turned: [-135, 135] },
	pawLet: { dur: 0.9, hands: 'lead', turned: [-135, 135] },
	handLow: { dur: 3, hands: 'lead', turned: [-135, 135] },
	// What it builds (projects.ts): the scrap heap rummaged, a part picked up and laid down, fitted, tapped, bolted.
	...WORKS_ACTS,
};
/**
 * A quiet spell (`Robot.spellPart`): at least `gap` seconds after the last, then `odds` a chance each time
 * `Sim.direct` asks (twice a second); held `hold` seconds (a range), settled into and out of over `settle`; the head a
 * little down. Begun only with the fox `clear` metres off and not after a bird; called
 * off, as gently, if it comes within `stay` or goes after one.
 */
/**
 * A quiet spell planned whole as it begins (`Sim.robotSpell`): settled at `from`, moving again from `to`, done at
 * `end`; for `palm`, the perch on its hand where the crumb is, this step (`Sim.palmOut`).
 */
/**
 * A quiet spell under way (`Robot.spellPart`). `plan` (a palm): where `Robot.palmAt` planned the crumb, and the second
 * it planned the tit could come to it (hero-palm-check `--why` sets it beside `perch`, the palm as it is).
 */
export type RobotSpell = { kind: 'still' | 'palm'; from: number; to: number; end: number; perch: { at: V3; up: V3 } | null; plan: PalmPlan | null };
/** Where `Robot.palmAt` planned the crumb (`at`) and the second the tit could come to it there (`tit`). */
export type PalmPlan = { at: V3; tit: number };
/** A quiet spell wanted (`Robot.spellWanted`), as `Robot.spellPart` takes it. */
type SpellWant = { kind: 'still' | 'palm'; dur: number; to: { x: number; z: number } | null; plan: PalmPlan | null };
/**
 * The seconds a visit to the palm needs after its flight, before the robot moves again: `TRUST.margin`, the pecks and
 * the crumb taken (`Sim.stepTrust` refuses one with less: `late`).
 */
const PALM_AFTER = TRUST.margin + TRUST.pecks + 0.6;
/** How often `Sim.stepTrust` asks whether a bird may come now (seconds): a way that opens is seen up to this late. */
const TRUST_ASK = 0.5;
/** How far across from the hand's middle `Hull.perch` looks for the top of the hand (the mitten's mesh is coarse). */
const CRUMB_REACH = 0.04;
export const SPELL = { gap: 600, odds: 0.01, hold: [9, 15], settle: 1.2, clear: 1.5, stay: 0.8 } as const;
/**
 * The crumb held out for a bird (`Robot.spellPart` kind `palm`, the act `crumb`), where it stands (a step back from
 * the desk if it is within `desk` metres of it), or, if the tit's way down to it is not clear there, at the nearest
 * open spot within `near[0]` metres of that (on a `near[1]` grid) from which it is: the lead hand out before it at
 * `hand` (its body's frame, as for the right arm: forward, up, out), the elbow toward `pole`, raised over `out`
 * seconds and lowered over `lower`, slowly; held `hold` seconds in all (a range, longer if the tit would come later:
 * its flight down and its pecks take `come`); the head turned to it and tipped `tilt`; the palm (the cup the crumb
 * lies in, actors.ts) rolled `roll` radians in toward it. Held out only when the grey tit could come
 * (`Robot.palmAt`): the fox asleep, roaming or `fox` metres past the tit's flight distance at ease, and, at some
 * second once the robot has walked there and settled with it out, the tit about (sat, not off on its daily trip,
 * which a visit then gives up) and its way down clear to about where the crumb will be, with `arm` metres' room
 * round it and the arm's middle (`reach`, as measured: out from the robot's middle, its bearing off the robot's
 * heading with the right hand leading and the barrel not turned, the hand being out to its side (the left's the other
 * way: the hand on the eye's side leads, `eyeSideRight`; and the barrel's turn toward the eye, `showTwist`, added),
 * and up, the robot having turned to face the tit's perch). Such
 * moments are few (a few an hour, and only short ones), so it is held out in every one from `first` seconds in
 * (the opening story first) and `SPELL.gap` past the last crumb the tit took (not past a still spell, a walk to
 * hold one out that was cut short, nor a crumb it did not come to, the fox come near or the tit gone: `retry`
 * seconds after that, at the next chance): rare enough, seen early, and the tit comes.
 */
export const CRUMB: { hand: V3; pole: V3; out: number; lower: number; hold: readonly [number, number]; desk: number; tilt: number; roll: number; fox: number; come: number; first: number; retry: number; reach: readonly [number, number, number]; arm: number; near: readonly [number, number] } = {
	hand: [0.38, 0.5, 0.5],
	pole: [-0.3, -1, 0.4],
	out: 1.6,
	lower: 1.8,
	hold: [12, 17],
	desk: 1.5,
	tilt: 0.16,
	roll: 0.35,
	fox: 0.7,
	come: 4,
	reach: [0.64, -0.91, 0.77],
	arm: 0.1,
	near: [3.5, 0.5],
	first: 180,
	retry: 20,
};
/**
 * Why a bird that may come to the robot in a quiet spell did not, the last time it was asked (`Sim.stepTrust`): the
 * fox awake within its flight distance or after a bird, no perch on the hand as drawn, its way down not clear
 * (birds.ts `robotVisitFlight`), too little of the spell left, its wings not clear of the robot or the threats
 * about (`robotVisitClear`); or it came and was put up (`flushed`: the robot moved, the fox came near or after a bird).
 */
export type TrustNo = 'fox' | 'perch' | 'way' | 'late' | 'wings' | 'flushed';
/**
 * Why no crumb is held out now, unasked (`Robot.palmNo`, in `Robot.spellWanted`'s order): `busy` (a spell under way or
 * on its way, the robot held, in a scene or down, a scene of the day), `night`, `rain`, `fox` (stalking, or no spot
 * within `CRUMB.near` clear of it, `Robot.palmAt`), `late` (no time for the shortest before the gathering), `gap`
 * (before `CRUMB.first`, within `SPELL.gap` of the last crumb, or `CRUMB.retry` of any spell), `tit` (not about at any
 * second the crumb could be out from a spot clear of the fox), `way` (about, but its way down clear to no such spot).
 */
export type PalmNo = 'busy' | 'night' | 'rain' | 'fox' | 'late' | 'gap' | 'tit' | 'way';
/** The kettle's knob (the lid's top), and how far a hand's middle rides over what it holds. */
const KNOB: V3 = [STOVE[0], STOVE[1] + 0.63, STOVE[2]];
const GRIP = 0.06;
/** The middle of the kettle's wooden grip as it stands on the stove (world.ts: the bail, turned 0.21 about the stove's up axis). */
export const KETTLE_GRIP: V3 = xform(chain(translate(STOVE[0], STOVE[1], STOVE[2]), rotY(0.21)), [0, 0.692, 0.046]);
/** The kettle's spout as it stands (world.ts `KETTLE_SPOUT`'s mouth). */
export const KETTLE_MOUTH: V3 = [STOVE[0] + 0.229, STOVE[1] + 0.603, STOVE[2] - 0.035];
/**
 * Where a hand at the kettle's grip or knob is sent as it comes and goes (by how little of the way it is), from there
 * in the robot's own frame: up, and out to its side past the kettle's rim (the kettle stands at its barrel, so not back).
 */
const OFF_KETTLE = { up: 0.15, out: 0.3 } as const;
/** Carrying the kettle: the right hand out before it and to its side, the kettle hanging clear of the barrel. */
const ARM_KETTLE = reach(0.36, 0.46, 0.46);

export class Robot extends Walker {
	/** Powered down: squatting on its feet, eyes low. */
	down = false;
	pose: RobotPose;
	/** How bright its eyes are: 1 awake. */
	eyes = 1;
	/** What its hands are doing at the keys: 0 away, 1 typing. */
	typing = 0;
	/** A key went down just now (0..1, fading): the screen answers. */
	struck = 0;
	/** Its works: round the parts laid out and wide of the standing feeder (projects.ts `worksSoft`). */
	protected override soft(): Disc[] {
		return worksSoft(this.sim);
	}
	private sp = {
		lean: new Spring(0, 2.6, 0.6),
		squat: new Spring(0, 1.3, 0.85),
		twist: new Spring(0, 2.5, 0.75),
		hy: new Spring(0, 2.6, 0.72),
		hp: new Spring(0, 2.8, 0.7),
		hr: new Spring(0, 2.6, 0.6),
		/** The arms' places: the left hand, the left elbow, the right hand, the right elbow, three numbers each. */
		a: Array.from({ length: 12 }, () => new Spring(0, 1.7, 0.68)),
		aer0: new Spring(0, 2.3, 0.16),
		aer1: new Spring(0, 2.0, 0.16),
		hop: new Spring(0, 3.2, 0.4),
	};
	private sway = 0;
	private roll = 0;
	private bob = 0;
	/** The act its one-handed pose was last chosen for, and whether the right hand does it. */
	private actWas = '';
	leadR = true;
	private prevV = 0;
	/** How long it has been at the thorn's acts (pawTake to pawLet), over 0.8 s: how far into their pose it may go. */
	private tended = 0;
	/** Where its hand is held down to the fox (act `handLow`), fixed as the act begins (`start`, the act's first moment). */
	private lowHand: { start: number; p: V3 } | null = null;
	private acc = 0;
	private key = 0;
	/** For the ear (SOUND lane): the last key each hand was told to land on (`typedKey`'s `id`). */
	private beatWas = [-1, -1];
	private prevHp = 0;
	/** In this rain it has gone to stand in the dry (it does not always). */
	sheltering = false;
	private wasDown = [true, true];
	/**
	 * The kettle in its right hand by the bail (the tail fire): where the kettle is now (world.ts `BONE.kettle`, the
	 * kettle moved from where it stands on the stove), and its turn about the up axis and its tip toward the spout.
	 */
	holding = false;
	kettle: M4 | null = null;
	private kettleYaw = 0;
	private kettleTilt = 0;
	/** How hard it pours (0..1): the water story.ts draws from the spout. */
	pouring = 0;
	/** The crumb on its palm (`palmOut`): where it lies, as drawn (world.ts `BONE.crumb`), or null. */
	crumb: M4 | null = null;
	/** How far into a quiet spell it is (0..1, eased): its breath and the sway of its weight slow and shrink with it. */
	private stillK = 0;
	/**
	 * How far its idle breath and sway have fallen behind the Sim's clock: they keep `t - calmLag`, slower in a quiet
	 * spell, so their phase never jumps; out of one, the Sim's own time, as before there were spells.
	 */
	private calmLag = 0;
	/** When its last quiet spell began. */
	private spellLast = Number.NEGATIVE_INFINITY;
	/** Which quiet spell it is walking or turning to (`spellPart`), if one: `Sim.direct` starts nothing then either. */
	spellComing: 'still' | 'palm' | null = null;
	/**
	 * When the last crumb the tit took was held out: the next is `SPELL.gap` after it (`spellWanted`, `spellOver`).
	 * One it did not come to (the fox came near, the tit went off on its way, its way down shut) is not spent: the
	 * crumb is tried again at the next chance from `CRUMB.retry` seconds after it was put away (`palmTried`).
	 */
	private palmLast = Number.NEGATIVE_INFINITY;
	/** When the last crumb the tit did not take was put away (`spellOver`). */
	private palmTried = Number.NEGATIVE_INFINITY;
	/** The hand a scene's touch is made with: its right if the fox is on its right (`foxRight`), chosen as it turns to it. */
	private leadFox: boolean | null = null;
	/**
	 * The hand `turnFor` is turning it to lay on the fox (1 its right; -1, none): not carried up before its chest
	 * (`CARRY`) while it turns, so that the carry has eased off by the act's first frame and the hand starts where the
	 * act asks it, not up at its chest (comfort's hand started 40 cm off the fox's back, eased down over its first
	 * half second).
	 */
	private laysNext = -1;
	/** Which of `THORN_LEG` its holding hand has the sore leg at (`thornHold`): kept while it does. */
	private thornAt = 0;
	private thornOff = 0;
	private readonly foxBuf: M4[] = [];
	private readonly boneBuf: M4[] = [];

	constructor(sim: Sim, at: Spot) {
		super(sim, { r: RB.radius, top: 0.62, accel: 0.9, decel: 1.3, omega: 2.3, alpha: 9 }, at, RB.feet, 11);
		// Let every spring come to rest in the pose it starts in.
		this.pose = this.makePose(DT);
		for (let i = 0; i < 120; i++) this.pose = this.makePose(DT);
	}
	other(): Walker {
		return this.sim.fox;
	}
	get awake() {
		return !this.down;
	}

	*rise(): Run {
		if (!this.down) return;
		yield* this.play('powerUp', 2.3);
		this.down = false;
	}

	*life(): Run {
		const sim = this.sim;
		for (;;) {
			// (Called away with the kettle in its hand, even by the story: it goes back on the stove first.)
			if (this.holding) {
				yield* this.returnKettle();
				yield;
				continue;
			}
			// (So with a part of what it builds: it takes it to its place and lays it down, projects.ts. Back here, no beat
			// of it is under way: one the story or a scene cut short is over.)
			sim.works.busy = false;
			if (sim.works.held >= 0) {
				yield* worksCarry(this);
				yield;
				continue;
			}
			if (sim.story.phase !== 'none' && !sim.story.robotDone) {
				yield* this.storyPart();
				yield;
				continue;
			}
			if (sim.storm && sim.fireLit) {
				yield* this.stormPart();
				yield;
				continue;
			}
			if (sim.isNight) {
				yield* this.nightPart();
				yield;
				continue;
			}
			yield* this.rise();
			if (sim.raining && this.sheltering) {
				yield* this.shelterPart();
				yield;
				continue;
			}
			// A beat of what it builds, when one is due and the day has room for it (projects.ts).
			const work = worksBeat(this);
			if (work) {
				yield* work;
				yield;
				continue;
			}
			const left = sim.untilGather;
			const here = Math.hypot(this.mover.x - SPOTS.terminal.x, this.mover.z - SPOTS.terminal.z) < 0.1;
			// Away from the terminal it goes back to it; at it, it works, and once in a while goes to see to something.
			// (The kettle is two steps away, and on the way back from the firebox of a morning; the rest want time.)
			const pick = this.r();
			const near = this.last === '' && left > (here ? 10 : 14) && pick < (here ? 0.35 : 0.55);
			if (!sim.raining && (near || (here && left > 17 && pick < 0.6))) {
				const which = near ? 'kettle' : this.r.pick(['gauge', 'puddle', 'gauge', 'edge'] as const);
				this.last = which;
				yield* this.errand(which);
				yield;
				continue;
			}
			if (here) this.last = '';
			if (sim.mirror && hidesFire(SPOTS.terminal.x, SPOTS.terminal.z, RB.radius, this.tall)) {
				// At the keys it would stand in the fire's image in the pool: while the fire burns over standing
				// water it keeps a step back from the desk and watches it, and the work waits.
				const b = SPOTS.back;
				const door = PLACES.door;
				if (Math.hypot(this.mover.x - b.x, this.mover.z - b.z) > 0.1 && this.open(b)) yield* this.goTo(b.x, b.z, headingOf(door[0] - b.x, door[2] - b.z) - 0.55, 0.5);
				if (!this.gaze) this.look(this.r() < 0.7 ? [door[0], door[1], door[2] + 0.5] : [sim.fox.mover.x, 0.4, sim.fox.mover.z], 2 + this.r());
				yield* this.idle(1.5 + this.r());
				continue;
			}
			if (!here) {
				if (!this.open(SPOTS.terminal) || !(yield* this.goTo(SPOTS.terminal.x, SPOTS.terminal.z, SPOTS.terminal.face, 0.52))) {
					// The way to the desk is shut for now: look about, and try again.
					yield* this.idle(1.2 + this.r());
					continue;
				}
			}
			yield* this.typeFor(Math.min(Math.max(left - 0.5, 1.5), 5 + 7 * this.r()), () => !this.calm);
			yield;
		}
	}
	/** No part in a fire story is waiting for it. */
	get calm() {
		return this.sim.story.phase === 'none' || this.sim.story.robotDone;
	}

	/** Works at the keys for `sec` seconds: lines typed in bursts, a look at the screen, a think. */
	*typeFor(sec: number, stop: () => boolean): Run {
		const until = this.sim.time + sec;
		this.count('type');
		while (this.sim.time < until && !stop()) {
			const bird = this.sim.birdSight();
			if (bird) {
				// A bird goes up off the wire: it stops and watches it go.
				this.hold('read');
				this.look(bird, 0.4);
				yield;
				continue;
			}
			const k = this.r();
			if (k < 0.62) {
				this.hold('type');
				yield* this.wait(1.1 + 1.6 * this.r());
				yield* this.play('enter', 0.5);
				this.sim.newLine();
				this.hold('read');
				yield* this.wait(0.5 + 0.7 * this.r());
			} else if (k < 0.74) yield* this.play('think', 1.6 + this.r());
			else if (k < 0.94) yield* this.glance();
			else {
				this.hold('read');
				yield* this.wait(0.8 + this.r());
			}
		}
		this.rest();
	}
	/**
	 * A pause at the keys: the hands rest, the head comes round to something (the fox, whoever watches, the fire if
	 * it burns, the kettle; the pointer if it is about), tips to one side, and goes back to the screen. Its back is
	 * part turned to the eye as it types, so this is when its face shows.
	 */
	*glance(): Run {
		const sim = this.sim;
		const m = this.mover;
		const f = sim.fox.mover;
		const door = PLACES.door;
		const k = this.r();
		const at: V3 = sim.attend > 0.3 ? sim.pointer : k < 0.42 ? [f.x, 0.35, f.z] : k < 0.72 ? [m.x + 3 + this.r(), 0.9, m.z + 1 + 2 * this.r()] : k < 0.87 && sim.fireLit ? [door[0], door[1], door[2] + 0.5] : [STOVE[0], 0.8, STOVE[2]];
		const sec = 1.5 + 0.9 * this.r();
		this.tilt = this.r() < 0.5 ? 1 : -1;
		this.look(at, sec - 0.35);
		yield* this.play('glance', sec);
	}
	private tilt = 1;
	/**
	 * Keeps still while the fox is at bird `i` (`Sim.birdHold`): where it stands, the hands at rest, the head on the
	 * fox now and then, and round to the bird, tipped, the moment it stirs (`Sim.birdStirAt`).
	 */
	*watchBird(i: 0 | 1): Run {
		const sim = this.sim;
		this.rest();
		this.count('watchBird');
		let seen = sim.birdStirAt;
		while (sim.time < sim.birdHold) {
			if (sim.birdStirAt !== seen) {
				seen = sim.birdStirAt;
				this.tilt = this.r() < 0.5 ? 1 : -1;
				this.look(sim.birdHead(i), 1.8 + 0.6 * this.r());
			} else if (!this.gaze && this.r() < 0.02) {
				const f = sim.fox.mover;
				this.look([f.x, raised(f.level, f.x, f.z) + 0.4, f.z], 1.2 + this.r());
			}
			yield;
		}
	}
	/**
	 * A quiet spell now? (`Sim.direct` asks twice a second, as for a scene.) `still`: it holds still where it stands;
	 * `palm`: it holds a crumb out on its palm for a bird (`CRUMB`), there or a few steps off (`palmAt`). Rare (`SPELL`), by day
	 * and dry, the robot free, the fox well off and not after a bird, and time for the shortest before the story's
	 * gathering (the chance is not spent on a moment too late); the crumb only when the grey tit could come
	 * (`palmAt`), and then likely. One asked for (`still@second`, `palm@second`) at the first moment it may. Its
	 * length is chosen now, and the whole of it ends before the gathering (cut short to fit).
	 */
	spellWanted(palmOnly = false): SpellWant | null {
		const sim = this.sim;
		const asked = sim.spellAsked && sim.spellAsked.at <= sim.time ? sim.spellAsked.kind : null;
		if (this.spellNo(0)) return null;
		// (The seconds a spell may last and be over 3 s before the gathering. A still spell is where it stands, so not
		// with the fox within `SPELL.clear`; the crumb's spot is chosen clear of the fox, `palmAt`.)
		const left = sim.untilGather - 3;
		const fits = { still: left >= SPELL.hold[0] && !this.spellNo(SPELL.clear), palm: left >= CRUMB.hold[0] };
		if (asked ? !fits[asked] : !fits.still && !fits.palm) return null;
		// (The crumb only when the tit could come to it, `palmAt`: one asked for waits till then. One not asked for
		// as `palmGap` lets it.)
		const palmMay = asked ? asked === 'palm' : !this.palmGap();
		const spot = fits.palm && palmMay ? this.palmAt(left) : null;
		const palm = typeof spot === 'object' ? spot : null;
		// (`palmOnly`: the crumb or nothing, and no draw spent on a still spell, `Sim.direct` asking while a beat of the
		// works is due.)
		if (palmOnly && !palm) return null;
		let kind: 'still' | 'palm' | null = palmOnly ? 'palm' : asked;
		if (!kind) {
			// (The moments the tit could come are few, so in each the crumb is held out. Else a still spell, past the
			// gap after any: its own draws, `Sim.spellR`, so asking twice a second leaves the robot's other chances as
			// they were.)
			if (palm) kind = 'palm';
			else if (sim.time - this.spellLast < SPELL.gap) return null;
			else if (fits.still && sim.spellR() < SPELL.odds) kind = 'still';
			else return null;
		} else if (kind === 'palm' && !palm) return null;
		const [lo, hi] = kind === 'palm' ? CRUMB.hold : SPELL.hold;
		const walk = kind === 'palm' && palm ? palm.walk : 0;
		// (A crumb held till the tit could have come, at least.)
		const dur = Math.min(Math.max(lo + (hi - lo) * sim.spellR(), kind === 'palm' && palm ? palm.hold : 0), left - walk);
		return { kind, dur, to: kind === 'palm' && palm && palm.walk > 0 ? palm.to : null, plan: kind === 'palm' && palm ? palm.plan : null };
	}
	/** The crumb not yet, unasked: before `CRUMB.first` seconds in, within `SPELL.gap` of the last crumb the tit took (a still spell does not put it off), or within `CRUMB.retry` of any spell's start (a walk to one cut short tries again then) or of a crumb put away untaken. */
	private palmGap(): boolean {
		const t = this.sim.time;
		return t < CRUMB.first || t - this.palmLast < SPELL.gap || t - this.spellLast < CRUMB.retry || t - this.palmTried < CRUMB.retry;
	}
	/** A quiet spell over, at its end or called off (`spellPart`, `interrupt`): a crumb the tit took spends the gap; one it did not is tried again (`palmLast`). */
	private spellOver(s: RobotSpell) {
		if (s.kind !== 'palm') return;
		if (this.sim.crumbTaken === s) this.palmLast = s.from - CRUMB.out;
		else this.palmTried = this.sim.time;
	}
	/** Why no crumb would be held out now, unasked (`PalmNo`, `spellWanted`'s tests in its order), or null if one would: hero-palm-check's reasons. Draws nothing. */
	palmNo(): PalmNo | null {
		const sim = this.sim;
		if (sim.robotSpell || this.spellComing) return 'busy';
		const no = this.spellNo(0);
		if (no) return no;
		const left = sim.untilGather - 3;
		if (left < CRUMB.hold[0]) return 'late';
		if (this.palmGap()) return 'gap';
		const spot = this.palmAt(left);
		return typeof spot === 'string' ? spot : null;
	}
	/**
	 * Where the crumb may be held out now (the one home for it, `CRUMB`), the seconds' walk there, and how long it
	 * must be held for the tit to have come (with `left` seconds for the walk and the spell); or why not (`PalmNo`).
	 * Nearest first, where it stands (at the desk, a step back from it) or one of the spots near that, `CRUMB.near`:
	 * clear of the fox (`SPELL.clear` from it, and awake and not off roaming, out past the grey tit's flight distance
	 * at ease by `CRUMB.fox`, from where it is and where its way ends: the robot steps away from a fox lying by it to
	 * feed the bird, and an awake one keeps back that far while it does, `Sim.palmKeep`), open, to which the tit
	 * could come while the crumb is out: at a second (a whole one from the robot's walking there, by the way round
	 * what stands, and settling on) when it is about (birds.ts `birdAbout`: sat, not off on its daily trip, which
	 * the visit gives up) and its way down from where it is then clear (birds.ts `robotVisitFlight`) to about
	 * where the crumb will be, `CRUMB.reach` out to the side of the robot facing its perch, with room for the arm.
	 */
	private palmAt(left: number): { to: { x: number; z: number }; walk: number; hold: number; plan: PalmPlan } | 'fox' | 'tit' | 'way' {
		const sim = this.sim;
		const f = sim.fox;
		const m = this.mover;
		const fm = f.mover;
		const foxAt: P2[] = [[fm.x, fm.z]];
		if (fm.path?.length) foxAt.push(fm.path[fm.path.length - 1]);
		const foxOff = !f.asleep && !f.roaming ? birdFid(1, 0) + CRUMB.fox : SPELL.clear;
		// (Why not, the furthest any spot got: clear of the fox, then the tit about, then its way down.)
		let no: 'fox' | 'tit' | 'way' = 'fox';
		const back = SPOTS.back;
		const o = Math.hypot(m.x - back.x, m.z - back.z) < CRUMB.desk ? back : m;
		// (Where it stands, then the spots of a `CRUMB.near[1]` grid within `CRUMB.near[0]` metres of it, nearest first.)
		const [near, step] = CRUMB.near;
		const n = Math.floor(near / step);
		const spots = [{ x: o.x, z: o.z }];
		for (let i = -n; i <= n; i++) for (let j = -n; j <= n; j++) if ((i || j) && Math.hypot(i, j) * step <= near) spots.push({ x: o.x + i * step, z: o.z + j * step });
		spots.sort((a, b) => Math.hypot(a.x - o.x, a.z - o.z) - Math.hypot(b.x - o.x, b.z - o.z));
		const h = PLACES.perches[1]?.at ?? [0, 0, 0];
		const armBy = sim.bodySolids.filter(armGivesTo);
		const soft = this.soft();
		// (Whether the tit is about at each whole second from now, asked once whatever the spot.)
		const about = new Map<number, boolean>();
		const aboutAt = (k: number) => {
			let a = about.get(k);
			if (a === undefined) about.set(k, (a = birdAbout(1, sim.time + k, 0, sim.wx.wetAt, sim.birdMoves)));
			return a;
		};
		// (The seconds' walk to a spot at the robot's pace, about, `far` metres of it, and turning.)
		const walkOf = (far: number) => (far > 0.05 ? far / 0.45 + 2 : 0);
		const ks = (walk: number, room: number) => {
			const k0 = Math.ceil(walk + CRUMB.out + TRUST.settle);
			return Array.from({ length: Math.max(0, Math.floor(room + walk - CRUMB.come - CRUMB.lower) - k0 + 1) }, (_, j) => k0 + j);
		};
		for (const c of spots) {
			if (!foxAt.every(([x, z]) => Math.hypot(x - c.x, z - c.z) > foxOff)) continue;
			// (Nor where it would rather not walk, `soft`: so near the standing feeder an arm swung on the way takes it.)
			if (soft.some((q) => Math.hypot(q.x - c.x, q.z - c.z) < q.r)) continue;
			// (First as the crow flies, which is never longer: most spots go no further.)
			const d = Math.hypot(c.x - m.x, c.z - m.z);
			if (Math.min(left - walkOf(d), CRUMB.hold[1]) < CRUMB.hold[0] || (d > 0.05 && !this.open(c))) {
				no = 'way';
				continue;
			}
			if (!ks(walkOf(d), Math.min(left - walkOf(d), CRUMB.hold[1])).some(aboutAt)) {
				if (no === 'fox') no = 'tit';
				continue;
			}
			no = 'way';
			const way = d > 0.05 ? this.grid.path([m.x, m.z], [c.x, c.z], []) : [[m.x, m.z] as const];
			if (!way) continue;
			const walk = walkOf(way.reduce((a, p, j) => a + (j ? Math.hypot(p[0] - way[j - 1][0], p[1] - way[j - 1][1]) : 0), 0));
			const room = Math.min(left - walk, CRUMB.hold[1]);
			if (room < CRUMB.hold[0]) continue;
			const hd = Math.hypot(h[0] - c.x, h[2] - c.z) || 1;
			const out = [(h[0] - c.x) / hd, (h[2] - c.z) / hd] as const;
			// (Facing the perch, the palm out on the side of the hand that leads there.)
			const [r, b, up] = CRUMB.reach;
			const face = headingOf(out[0], out[1]);
			const right = eyeSideRight(face);
			const bear = face + (right ? b : -b) + showTwist(face, right ? 1 : -1, false);
			const dir = [Math.cos(bear), -Math.sin(bear)] as const;
			const to: V3 = [c.x + r * dir[0], up, c.z + r * dir[1]];
			// (Out of what its arm gives way to, `Robot.giveWay`: else the palm would be folded in, nearer the robot.)
			if (![to, [c.x + (r / 2) * dir[0], up, c.z + (r / 2) * dir[1]] as V3].every((p) => armBy.every((q) => solidDist3(q, p) > CRUMB.arm))) continue;
			for (const k of ks(walk, room)) {
				if (!aboutAt(k)) continue;
				// (Not the robot as it stands now: it will have turned.)
				// (Held till then, the flight and the visit: the hold is made good on the perch as it is, `Sim.palmTitBy`.)
				const fl = robotVisitFlight(1, sim.time + k, sim.wx.wetAt, sim.birdMoves, to, Math.atan2(dir[1], -dir[0]), (p, q) => sim.visitRoom(p, q, false));
				if (fl !== null) return { to: c, walk, hold: k - walk + fl + PALM_AFTER + CRUMB.lower, plan: { at: to, tit: sim.time + k } };
			}
		}
		return no;
	}
	/** Why a quiet spell may not go on, or (`clear` metres from the fox) begin, now (`PalmNo`'s first four); null if it may. */
	private spellNo(clear: number): 'busy' | 'night' | 'rain' | 'fox' | null {
		const sim = this.sim;
		const f = sim.fox;
		if (sim.isNight) return 'night';
		if (sim.raining || sim.storm) return 'rain';
		// (A scene of the day, but for the fox's lie-in after a night's sleep once the robot is up: `Sim.direct`.)
		if (!this.calm || this.holding || this.inScene || (sim.scene.name && sim.scene.name !== 'sleep') || this.down) return 'busy';
		return f.stalking || Math.hypot(f.mover.x - this.mover.x, f.mover.z - this.mover.z) <= clear ? 'fox' : null;
	}
	/**
	 * A quiet spell (`spellWanted`): planned whole as it begins (`Sim.robotSpell`, read by `Sim.robotStill` and
	 * `Sim.palmOut`), so a bird may come to it knowing how long it has. It settles, the hands at rest (or the crumb held
	 * out), the head a little down and the lamps low, its breath slowing; it looks round now and then, slowly. Called off
	 * (the fox near, or after a bird; rain), it comes out of it as slowly as it would have at the end.
	 */
	*spellPart(w: SpellWant): Run {
		const sim = this.sim;
		const palm = w.kind === 'palm';
		sim.spellAsked = null;
		this.spellLast = sim.time;
		this.spellComing = w.kind;
		// (Given up on the way: `Sim.direct` may start other things again.)
		const off = () => void (this.spellComing = null);
		if (w.to) {
			if (!(yield* this.goTo(w.to.x, w.to.z, null, 0.5))) return off();
			if (this.spellNo(SPELL.clear)) return off();
		}
		if (palm) {
			// (It turns first to face the grey tit's perch, the palm out to its side: from behind, the tit's way down
			// would pass over the robot's head.)
			const h = PLACES.perches[1]?.at ?? [0, 0, 0];
			yield* this.turnTo(headingOf(h[0] - this.mover.x, h[2] - this.mover.z));
			if (this.spellNo(SPELL.clear)) return off();
		}
		off();
		this.count(palm ? 'palmOut' : 'stillSpell');
		this.rest();
		const into = palm ? CRUMB.out : SPELL.settle;
		const outOf = palm ? CRUMB.lower : SPELL.settle;
		const spell: RobotSpell = { kind: w.kind, from: sim.time + into, to: sim.time + w.dur - outOf, end: sim.time + w.dur, perch: null, plan: w.plan };
		sim.robotSpell = spell;
		this.act = palm ? 'crumb' : 'still';
		this.actT = 0;
		this.actDur = w.dur;
		// (The crumb out, held till the tit could come to it as it is: the plan was made from where the palm would be,
		// before the walk and the turn, `Sim.palmTitBy`. Not past the gathering.)
		let kept = !palm;
		while (this.actT < this.actDur) {
			if (!kept && spell.perch && sim.time >= spell.from + TRUST.settle) {
				kept = true;
				const by = sim.palmTitBy(sim.time + sim.untilGather - 3 - outOf);
				if (by !== null && by > spell.to) {
					spell.to = by;
					spell.end = by + outOf;
					this.actDur = this.actT + (spell.end - sim.time);
				}
			}
			if (this.actT < this.actDur - outOf && this.spellNo(SPELL.stay)) {
				this.actDur = this.actT + outOf;
				spell.to = Math.min(spell.to, sim.time);
				spell.end = sim.time + outOf;
			} else if (!palm && !this.gaze && !sim.birdOnHead() && this.r() < 0.002) this.look(sim.randomSight(this.mover), 2.5 + 2 * this.r());
			yield;
		}
		this.act = '';
		if (sim.robotSpell === spell) {
			sim.robotSpell = null;
			this.spellOver(spell);
		}
	}
	interrupt(first?: Run) {
		// (Called away in a quiet spell, or on its way to one: it is over from now, the arm down on its springs.)
		this.spellComing = null;
		const s = this.sim.robotSpell;
		if (s) {
			this.spellOver(s);
			s.to = Math.min(s.to, this.sim.time);
			s.end = Math.min(s.end, this.sim.time);
			this.sim.robotSpell = null;
		}
		// (Called away with the fox's paw in its hands: it lets go of it first, rising out of its crouch as it does,
		// from as far as it had let go already; nothing springs up out of the crouch in a step.)
		if (this.tending) {
			const self = this;
			const from = this.act === 'pawLet' ? this.actT : 0;
			const then = first;
			first = (function* (): Run {
				const D = ROBOT_ACTS.pawLet.dur;
				self.act = 'pawLet';
				self.actT = from;
				self.actDur = D;
				while (self.actT < D) yield;
				self.act = '';
				self.leadFox = null;
				if (then) yield* then;
			})();
		}
		super.interrupt(first);
	}
	/**
	 * The crumb on its palm while the palm is out (act `crumb`): on the top of the hand as drawn (hull.ts `Hull.perch`,
	 * as last posed), and the spell's perch with it (`Sim.palmOut`).
	 */
	private placeCrumb() {
		const sim = this.sim;
		const s = sim.robotSpell;
		const out = this.act === 'crumb' && this.actT > 0.8 * CRUMB.out && this.actT < this.actDur - 0.3 * CRUMB.lower;
		let perch: { at: V3; up: V3 } | null = null;
		if (out) {
			const b = robotBones(this.pose, this.boneBuf);
			const hand = this.leadR ? b.handR : b.handL;
			perch = sim.hull.perch(this.leadR ? ABONE.robotForeR : ABONE.robotForeL, hand[0], hand[2], CRUMB_REACH);
		}
		if (s && s.kind === 'palm') s.perch = perch;
		if (!perch || (s && sim.crumbTaken === s)) return void (this.crumb = null);
		// (The palm, and the crumb in it, square to the top of the hand, and rolled in toward the robot: palm up.)
		const h = this.mover.h;
		const fwd = xform(rotY(h), [1, 0, 0]);
		const side = xform(rotY(h), [0, 0, 1]);
		const u = perch.up;
		const uy = Math.max(0.2, u[1]);
		const ux = u[0] * fwd[0] + u[2] * fwd[2];
		const uz = u[0] * side[0] + u[2] * side[2];
		this.crumb = chain(translate(perch.at[0], perch.at[1], perch.at[2]), rotY(h), rotZ(-Math.atan2(ux, uy)), rotX(Math.atan2(uz, uy) - CRUMB.roll * (this.leadR ? 1 : -1)));
	}
	*idle(sec: number): Run {
		this.rest();
		const until = this.sim.time + sec;
		while (this.sim.time < until) {
			if (this.r() < 0.012) this.look(this.sim.randomSight(this.mover), 1 + this.r());
			yield;
		}
	}
	/** The errand it last went on: not the same one twice running. */
	private last = '';
	*errand(which: 'gauge' | 'kettle' | 'puddle' | 'edge'): Run {
		const s = SPOTS[which];
		if (!this.open(s) || !(yield* this.goTo(s.x, s.z, s.face, 0.52))) {
			yield* this.idle(0.8);
			return;
		}
		this.count(which);
		if (which === 'gauge') {
			yield* this.play('gaugeLook', 1.3);
			yield* this.play('gaugeTap', 1.5);
			yield* this.play('nod', 0.9);
		} else if (which === 'kettle') {
			yield* this.play('kettlePeer', 1.6);
			yield* this.play('kettleLid', 2.6);
			yield* this.play('nod', 0.8);
		} else if (which === 'puddle') {
			yield* this.play('peer', 2.4 + this.r());
			yield* this.play('wave', 1.3);
		} else {
			yield* this.play('lookUp', 2.6 + this.r());
			yield* this.idle(0.8 + this.r());
		}
	}
	/** A rehearsal (`Sim.rehearse`): to each part's place, facing as it says, and its act played, one after another; then its life goes on. */
	*rehearsal(parts: readonly Rehearsed[]): Run {
		for (const p of parts) {
			yield* this.rise();
			if (p.spot) yield* this.goTo(p.spot.x, p.spot.z, p.face ?? p.spot.face, 0.5);
			else if (p.face !== undefined) yield* this.turnTo(p.face);
			while (this.sim.time < (p.at ?? 0)) yield;
			yield* this.play(p.act, p.dur);
		}
		this.sim.rehearsing = false;
	}
	*nightPart(): Run {
		const sim = this.sim;
		if (!this.down) {
			const s = SPOTS.firebox;
			const at = Math.hypot(this.mover.x - s.x, this.mover.z - s.z) < 0.1;
			// (Kept up by a story till the night is all but over, it waits for the light where it is: no walk to its
			// night place, nod and power-down that would end in the morning. Its walk about 0.6 m/s, with the turns.)
			if (!at && DAWN - sim.d < Math.hypot(this.mover.x - s.x, this.mover.z - s.z) / 0.6 + 4.5) {
				while (sim.isNight) yield;
				return;
			}
			if (!at && this.open(s)) yield* this.goTo(s.x, s.z, s.face, 0.5);
			if (!sim.isNight) return;
			yield* this.play('nod', 0.8);
			yield* this.play('powerDown', 2.6);
			this.down = true;
			this.count('powerDown');
		}
		// A new story wakes it by interrupting; otherwise it sleeps till dawn.
		while (sim.isNight) yield;
		yield* this.rise();
		yield* this.play('stretch', 1.5);
		// First thing: how did the pressure hold overnight? (Unless a beat of what it builds wants the morning.)
		if (!sim.raining && sim.story.phase === 'none' && this.r() < 0.75 && !worksDue(sim)) {
			this.last = 'gauge';
			yield* this.errand('gauge');
		}
	}
	/** Its part in the fire story: to the terminal, a struck key, the look at the fox, the turn to the fire, arms up. */
	*storyPart(): Run {
		const st = this.sim.story;
		const t = SPOTS.terminal;
		yield* this.rise();
		while (st.phase === 'gather') {
			const at = Math.hypot(this.mover.x - t.x, this.mover.z - t.z) < 0.06;
			if (!at) {
				this.ready = false;
				if (!(yield* this.goTo(t.x, t.z, t.face, 0.58))) yield* this.wait(0.6);
				continue;
			}
			if (this.mover.face === null && Math.abs(turnTo(this.mover.h, t.face)) > 0.05) yield* this.turnTo(t.face);
			this.ready = true;
			yield* this.typeFor(30, () => st.phase !== 'gather');
		}
		if (st.phase !== 'run') return;
		this.count('story');
		const fox = this.sim.fox.mover;
		const door = PLACES.door;
		this.hold('storyKey', S.key + 0.45);
		while (st.s < S.key + 0.3) yield;
		this.sim.newLine();
		this.hold('toFox');
		while (st.s < S.touch) yield;
		// It starts back from the terminal as the spark leaves it, and comes round to the firebox to see it catch.
		// (Not square on: the fire is straight away from the eye, and a body turned part way shows its shoulders
		// and arms. And the steps back clear the stone straight below the door on the picture, where the fire lies
		// mirrored when there is water: `hidesFire`.)
		const a = SPOTS.back;
		const round = headingOf(door[0] - a.x, door[2] - a.z) - 0.55;
		if (this.open(a)) this.mover.sidle([a.x, a.z], round, 0.58);
		else this.mover.turn(round);
		yield* this.play('startle', 0.5);
		this.hold('watch');
		while (st.s < S.catch + 0.25) yield;
		yield* this.play('awe', S.cheer - S.catch - 0.25);
		this.hold('cheer');
		while (st.s < 6.0) yield;
		this.mover.turn(headingOf(fox.x - this.mover.x, fox.z - this.mover.z));
		while (st.s < 8.7) yield;
		yield* this.play('nod', 0.9);
		this.rest();
		// It stays to watch until the fire dies down: the day's one event.
		this.mover.turn(round + 0.25);
		while (st.phase === 'run' && st.s < S.settle + 1.2 && !this.sim.isNight && !this.sim.storm) {
			if (!this.gaze && this.r() < 0.012) this.look(this.r() < 0.6 ? [door[0], door[1], door[2] + 0.5] : [fox.x, 0.4, fox.z], 1.5 + 2 * this.r());
			yield;
		}
		st.robotDone = true;
		if (!this.sim.isNight && !this.sim.mirror && (yield* this.goTo(t.x, t.z, t.face, 0.5))) yield* this.typeFor(2.5, () => false);
	}
	/**
	 * Before it sets off: its head goes first to where it is going, and it sinks a little onto its feet; then the
	 * body follows, the way round that sweeps nothing into the fox (`turnClear`). (Not the head first when a walk is
	 * one of many in a hurry: the story's.)
	 */
	protected *windUp(path: P2[]): Run {
		const m = this.mover;
		const onto = path.length < 2 ? null : headingOf(path[1][0] - m.x, path[1][1] - m.z);
		if (this.sim.story.phase === 'run') {
			if (onto !== null) yield* this.turnClear(onto, true);
			return;
		}
		// A point a metre and a half along the way, at the height of its own eyes.
		let d = 0;
		let to = path[path.length - 1];
		for (let i = 1; i < path.length; i++) {
			d += Math.hypot(path[i][0] - path[i - 1][0], path[i][1] - path[i - 1][1]);
			if (d > 1.5) {
				to = path[i];
				break;
			}
		}
		this.look([to[0], 0.75, to[1]], 1.1);
		this.wind = this.sim.time;
		// Longer when the way is behind it: the head has further to go.
		const round = Math.abs(turnTo(m.h, headingOf(to[0] - m.x, to[1] - m.z)));
		yield* this.wait(0.22 + 0.12 * clamp(round / 2));
		if (onto !== null) yield* this.turnClear(onto, true);
	}
	/** Turns on the spot to face `h`, the way round that sweeps nothing into the fox (`turnClear`). */
	override *turnTo(h: number): Run {
		yield* this.rise();
		yield* this.turnClear(h, false);
	}
	/** Its arms brought up and in for a turn on the spot (`turnClear`): since when, and since when they are going down again. */
	private armsIn: [number, number] = [-1e9, -1e9];
	/** Each hand as drawn (`limbs`) within `by` of where it is asked (`asked`), or nothing drawn yet to tell. */
	private handsSettled(by: number): boolean {
		if (this.asked.length !== 2 || this.limbs.length !== 6) return true;
		return [0, 1].every((i) => {
			const g = this.limbs[i * 3 + 2].p;
			const w = this.asked[i].hand;
			return Math.hypot(g[0] - w[0], g[1] - w[1], g[2] - w[2]) < by;
		});
	}
	/** How far its arms are up and in at `t` (`armsIn`), 0 to 1. */
	private tuck(t: number): number {
		const [up, down] = this.armsIn;
		return Math.min(smooth(up, up + ARMS_IN.dur, t), down === Infinity ? 1 : 1 - smooth(down, down + ARMS_IN.down, t));
	}
	/** When it last gathered itself to set off, and when it last came to a stop. */
	private wind = -1e9;
	private stopped = -1e9;
	private wasMoving = false;
	/**
	 * A storm, and the fire is lit: it is dark but for the fire, so that is where it stands, left of the door and
	 * side on (its night place), wiping the rain off its face now and then, looking up when the sky flashes.
	 */
	*stormPart(): Run {
		const sim = this.sim;
		const s = SPOTS.firebox;
		const m = this.mover;
		const door = PLACES.door;
		yield* this.rise();
		if (Math.hypot(m.x - s.x, m.z - s.z) > 0.1 && (!this.open(s) || !(yield* this.goTo(s.x, s.z, s.face, 0.58)))) {
			yield* this.idle(1);
			return;
		}
		this.count('stormFire');
		let wipe = sim.time + 1.5 + 3 * this.r();
		let seen = sim.flashAt;
		while (sim.storm && sim.fireLit && this.calm) {
			if (sim.flashAt !== seen) {
				seen = sim.flashAt;
				this.look([m.x + 1.5, 4.5, m.z - 2.5], 1.6);
			} else if (sim.time > wipe) {
				yield* this.play('wipe', 1.8);
				wipe = sim.time + 5 + 6 * this.r();
			} else if (!this.gaze && this.r() < 0.012) this.look(this.r() < 0.6 ? [door[0], door[1], door[2] + 0.5] : [sim.fox.mover.x, 0.3, sim.fox.mover.z], 2 + 2 * this.r());
			yield;
		}
		if (!sim.storm && this.calm) yield* this.play('handOut', 1.9);
	}
	/** The first drops: it looks up, holds a hand out, and makes up its mind. */
	*rainStart(): Run {
		this.count('rainLook');
		this.mover.halt();
		yield* this.play('rainLook', 2.6);
		this.sheltering = this.r() < 0.6;
	}
	/** Stands in the dry under the machine's side until it stops, putting a hand out now and then to see. */
	*shelterPart(): Run {
		const sim = this.sim;
		const s = sim.dryPlace('robot');
		if (!s || !this.open(s) || !(yield* this.goTo(s.x, s.z, s.face, 0.6))) {
			this.sheltering = false;
			return;
		}
		this.count('shelter');
		let next = sim.time + 3 + 3 * this.r();
		while (sim.raining && this.calm && !sim.isNight) {
			if (sim.time > next) {
				yield* this.play('handOut', 1.9);
				next = sim.time + 4 + 4 * this.r();
			} else if (this.r() < 0.003) yield* this.play('wipe', 1.8);
			else if (this.r() < 0.01) this.look([this.mover.x + 2 - 4 * this.r(), 1.6 + this.r(), this.mover.z + 3], 1.5);
			yield;
		}
		if (!sim.raining) {
			yield* this.play('handOut', 1.9);
			yield* this.play('nod', 0.8);
		}
		this.sheltering = false;
	}
	/**
	 * The reader copied the line while the fire burns: a look their way (toward the eye) and a nod. Where it was
	 * called (stopped on its way somewhere) is where it does it, unless that is a place no stand is chosen (`open`):
	 * stopped crossing the fire's mirror image, it nodded there for four seconds.
	 */
	*ack(): Run {
		this.count('ack');
		const m = this.mover;
		if (!this.open({ x: m.x, z: m.z })) yield* this.clearMirror();
		this.look([m.x + 4, 1.5, m.z + 4], 1.9);
		yield* this.play('ack', 1.0);
		yield* this.play('nod', 0.8);
	}
	*poked(): Run {
		this.count('poked');
		if (this.down) {
			yield* this.play('peek', 2.0);
			return;
		}
		this.mover.halt();
		yield* this.play('startle', 0.45);
		yield* this.play('wave', 1.5);
	}

	// ---- the scenes (`SceneName`, `Sim.direct`): its part in each ----
	*scenePart(name: SceneName): Run {
		this.inScene = name;
		this.count(`scene ${name}`);
		if (name === 'pet') yield* this.petPart();
		else if (name === 'comfort') yield* this.comfortPart();
		else if (name === 'greet') yield* this.greetPart();
		else if (name === 'sleep') yield* this.sleepPart();
		else if (name === 'visitor') yield* this.visitorPart();
		else if (name === 'thorn') yield* this.thornPart();
		else yield* this.dousePart();
		this.leadFox = null;
		this.inScene = null;
	}
	/** Whether the fox is on its right. */
	foxRight(): boolean {
		const m = this.mover;
		const f = this.sim.fox.mover;
		return Math.sin(m.h) * (f.x - m.x) + Math.cos(m.h) * (f.z - m.z) > 0;
	}
	/**
	 * Turns so that (x, z) is `off` radians round to its right (or left), where that hand reaches it; for a pet
	 * (`pet`), then steps to where its hand strokes the fox's head clear of it (`petStance`, which tests the pet's hand
	 * places: a pat's are others).
	 */
	private *turnFor(x: number, z: number, right: boolean, off: number, pet = false): Run {
		this.laysNext = right ? 1 : 0;
		try {
			yield* this.turnForIn(x, z, right, off, pet);
		} finally {
			this.laysNext = -1;
		}
	}
	private *turnForIn(x: number, z: number, right: boolean, off: number, pet: boolean): Run {
		const m = this.mover;
		const h = headingOf(x - m.x, z - m.z) + (right ? off : -off);
		// (For a pet its arms come down from a tuck into the stroke: its hand rises from them, to wait over the head.)
		if (pet) {
			yield* this.rise();
			yield* this.turnClear(h, false, true);
		} else yield* this.turnTo(h);
		const f = this.sim.fox;
		if (!pet || x !== f.mover.x || z !== f.mover.z || !f.balls.length || f.mover.level !== m.level) return;
		const at = this.petStance(right, off);
		if (!at || Math.hypot(at[0] - m.x, at[1] - m.z) < 0.01) return;
		m.sidle(at, m.h, 0.35);
		while (!m.arrived && m.blocked < 0.6) yield;
		m.halt();
	}
	/**
	 * Where to stand, turned as it is, to bring its `right` (or left) hand down onto the fox's head (`off` radians round
	 * to that side): the nearest place round that side of the head, from `PET_REACH` off it in and out, where the hand
	 * reaches the head's top (the arm's length short of straight) and where its barrel (`free`), its hanging arms and
	 * its key (`sweepGap`) keep `PET_ROOM` from the fox and from the desk and the rest. Here if here will do; none, null.
	 * (By a fixed distance, a fox's head a little forward or down put the arm in it or left the hand short of it.)
	 */
	private petStance(right: boolean, off: number): P2 | null {
		const m = this.mover;
		const head = this.sim.fox.balls[1];
		const side = right ? 1 : -1;
		const near = this.sim.solids.filter((q) => q.h > 0.3 && solidDist(q, m.x, m.z) < 1.5);
		const fox = this.sim.fox;
		const body = this.pose ? robotBody(this.pose) : null;
		if (!body) return null;
		const fb = foxBones(fox.pose, this.foxBuf);
		const fl = Math.hypot(fb.nose[0] - fb.head[0], fb.nose[2] - fb.head[2]) || 1;
		const [fx, fz] = [(fb.nose[0] - fb.head[0]) / fl, (fb.nose[2] - fb.head[2]) / fl];
		const rest = HEAD_RS[0] + ARM_RS[2] - 0.045;
		const S: V3 = [RB.shoulder[0], RB.shoulder[1], RB.shoulder[2]];
		/** The arm's least room from the fox over the pet's hand places, stood at (x, z); -Infinity where the hand is out of reach. */
		const armRoomAt = (x: number, z: number) => {
			const dx = x - m.x;
			const dz = z - m.z;
			const local = (p: readonly number[]): V3 => {
				const q = toLocal(body, [p[0] - dx, p[1], p[2] - dz]);
				return [q[0], q[1], q[2] * side];
			};
			const balls = fox.balls.map((b, i) => ({ p: local(b.p), r: b.r + PET_HULL, head: i === 1 }));
			const sl = Math.hypot(x - fb.head[0], z - fb.head[2]) || 1;
			let least = Infinity;
			for (const [along, aside] of PET_MARKS) {
				const r = local([fb.head[0] + fx * along + ((x - fb.head[0]) / sl) * aside, fb.head[1] + rest, fb.head[2] + fz * along + ((z - fb.head[2]) / sl) * aside]);
				if (r[0] < 0.18 || r[0] > 0.62 || r[1] < 0.12 || r[1] > 0.85 || r[2] < 0.22 || r[2] > 0.66) return -Infinity;
				const a = elbowAt(1, r, [-0.2, 0.3, 1]);
				if (Math.hypot(a.hand[0] - r[0], a.hand[1] - r[1], a.hand[2] - r[2]) > 0.01) return -Infinity;
				for (const [bone, down, rad, name] of ARM_BALLS) {
					const t = down / (bone ? RB.fore : RB.upper);
					const p0 = bone ? a.elbow : S;
					const p1 = bone ? a.hand : a.elbow;
					const p: V3 = [p0[0] + (p1[0] - p0[0]) * t, p0[1] + (p1[1] - p0[1]) * t, p0[2] + (p1[2] - p0[2]) * t];
					for (const b of balls) if (!(b.head && name === 'hand')) least = Math.min(least, Math.hypot(p[0] - b.p[0], p[1] - b.p[1], p[2] - b.p[2]) - rad - b.r);
				}
			}
			return least;
		};
		const works = (x: number, z: number) => {
			if (armRoomAt(x, z) < PET_ROOM) return false;
			if (this.sweepGap(x, z, m.h, near) < PET_ROOM) return false;
			const ok = (px: number, pz: number) => super.free(px, pz, m.h) && this.barrelGap(px, pz) >= PET_ROOM;
			return (x === m.x && z === m.z) || (ok(x, z) && ok((x + m.x) / 2, (z + m.z) / 2));
		};
		if (works(m.x, m.z)) return [m.x, m.z];
		const bear = m.h - side * off + Math.PI;
		const tries: P2[] = [];
		for (let i = -2; i <= 4; i++)
			for (let j = -4; j <= 4; j++) {
				const [dx, dz] = dirOf(bear + j * 0.1);
				tries.push([head.p[0] + dx * (PET_REACH + i * 0.04), head.p[2] + dz * (PET_REACH + i * 0.04)]);
			}
		tries.sort((a, b) => Math.hypot(a[0] - m.x, a[1] - m.z) - Math.hypot(b[0] - m.x, b[1] - m.z));
		return tries.find(([x, z]) => Math.hypot(x - m.x, z - m.z) <= 0.5 && works(x, z)) ?? null;
	}
	/** The scene `name` is still on and the fox is still in it. */
	private playing(name: SceneName): boolean {
		return this.sim.scene.name === name && this.sim.fox.inScene === name;
	}
	/** What it does while it waits for the fox to get somewhere: works on at the keys if it is at them, else stands. */
	private keepBusy() {
		const t = SPOTS.terminal;
		if (Math.hypot(this.mover.x - t.x, this.mover.z - t.z) < 0.15 && this.mover.still) this.hold('type');
		else if (this.act === 'type') this.rest();
	}
	/** The fox at the desk, asking: it does not see it at first; the nudge stops it; a look down, a turn, a fuss. */
	private *petPart(): Run {
		const sim = this.sim;
		const sc = sim.scene;
		const on = () => this.playing('pet');
		// To its keys first, if it is not at them.
		const t = SPOTS.terminal;
		if (Math.hypot(this.mover.x - t.x, this.mover.z - t.z) > 0.15 && (!this.open(t) || !(yield* this.goTo(t.x, t.z, t.face, 0.5)))) return;
		sc.phase = 'typing';
		while (on() && sc.phase !== 'nudged' && sim.time - sc.began < 24) {
			this.keepBusy();
			yield;
		}
		if (!on() || sc.phase !== 'nudged') return;
		// The hands stop on the keys; the head turns down to it; a beat.
		yield* this.playBeats('notice', 1.3, [[0.3, 'robot_notice']]);
		if (!on()) return;
		// (The hand on the eye's side, as it will face: from behind, a stroke is a back bent over nothing.)
		const f = sim.fox.mover;
		const right = handSide('pet', headingOf(f.x - this.mover.x, f.z - this.mover.z), 0.75) ?? this.foxRight();
		yield* this.turnFor(f.x, f.z, right, 0.75, true);
		this.leadFox = right;
		sc.phase = 'pet';
		// (The hand up over its head waits there until the fox has ducked into it: it comes down onto a head already
		// down, not into one coming up.)
		const ducked = () => sim.rehearsing || sim.fox.act !== 'beg' && (sim.fox.act !== 'leanInto' || sim.fox.actT >= PET_HAND.ducked);
		yield* this.playBeats('pet', ROBOT_ACTS.pet.dur, [[1.05, 'pet_start'], [1.35, 'pet_stroke'], [2.4, 'pet_stroke'], [3.45, 'pet_stroke'], [4.55, 'ear_scratch', 0.6]], { at: PET_HAND.waits, until: ducked, most: PET_HAND.most });
		sc.phase = 'after';
		sim.beat(this, 'pet_end');
		this.leadFox = null;
		// Back to its work; one look back at the fox before it starts again.
		yield* this.turnTo(SPOTS.terminal.face);
		this.hold('type');
		yield* this.wait(1.4);
		this.look([sim.fox.mover.x, 0.45, sim.fox.mover.z], 1.2);
		yield* this.play('glance', 1.6);
	}
	/** The fox lying low: it sees it from where it is, comes over carefully, settles by it with a hand on its back. */
	private *comfortPart(): Run {
		const sim = this.sim;
		const sc = sim.scene;
		const on = () => this.playing('comfort');
		let since = -1;
		while (on() && sim.time - sc.began < 30) {
			if (sc.phase === 'sad') {
				if (since < 0) since = sim.time;
				// (A few breaths before it sees: it is working.)
				if (sim.time - since > 2.2) break;
			}
			this.keepBusy();
			yield;
		}
		if (!on() || since < 0) return;
		const fm = sim.fox.mover;
		this.rest();
		this.look([fm.x, 0.3, fm.z], 2.4);
		yield* this.playBeats('notice', 1.6, [[0.25, 'robot_notice']]);
		const s = sim.sceneSpot('comfort', this);
		if (!on() || !s) return;
		sim.beat(this, 'robot_come');
		if (!(yield* this.goTo(s.x, s.z, null, 0.42)) || !on()) return;
		const back = this.foxBack();
		// (With the hand on the eye's side as it will stand: its right, unless only its left is. Its place was chosen so
		// that one is; should the fox have shifted since so that neither is, the hand on the eye's side as it faces it.)
		const to = headingOf(back[0] - this.mover.x, back[2] - this.mover.z);
		const right = handSide('comfort', to, 1.0) ?? eyeSideRight(to);
		yield* this.turnFor(back[0], back[2], right, 1.0);
		this.leadFox = right;
		sc.phase = 'touch';
		yield* this.playBeats('comfort', ROBOT_ACTS.comfort.dur, [[1.4, 'comfort_touch', 4]]);
		sc.phase = 'release';
		sim.beat(this, 'comfort_end');
		this.leadFox = null;
		yield* this.play('nod', 0.8);
	}
	/**
	 * The thorn: called by the fox's yelp (`Sim.thornCall`, once what it was doing is done). It sees it limping, comes
	 * to where it will stand at the paw as the fox comes over, and once it sits holding the paw out bows to it, takes it in one hand, pulls the thorn with the other's tips
	 * and flicks it away, winds the strip round it, and lets go; it watches the fox try the paw, and holds a hand
	 * down to it when it comes back.
	 */
	private *thornPart(): Run {
		const sim = this.sim;
		const sc = sim.scene;
		const th = sim.thorn;
		const on = () => this.playing('thorn');
		const fm = sim.fox.mover;
		this.rest();
		this.look([fm.x, 0.35, fm.z], 2.4);
		yield* this.playBeats('notice', 0.9, [[0.25, 'robot_notice']]);
		// To where it will stand at the paw, as the fox comes (from where it will sit); then, the paw held out, set right to it.
		const off = () => {
			// (Nowhere to stand at it: the fox works it out by itself.)
			if (on()) sc.phase = 'off';
		};
		const s = on() ? sim.thornStand() : null;
		if (!s) return off();
		sim.beat(this, 'robot_come');
		if (!(yield* this.goTo(s.x, s.z, s.face, 0.42)) || !on()) return off();
		const fox = sim.fox;
		while (on() && (sc.phase === 'limp' || sc.phase === 'come' || fox.act !== 'pawOut' || fox.actT < 0.9)) {
			this.look([fm.x, 0.3, fm.z], 0.3);
			yield;
		}
		const s2 = on() && sc.phase === 'ask' ? sim.thornStand() : null;
		if (!s2) return off();
		if (Math.hypot(s2.x - this.mover.x, s2.z - this.mover.z) > 0.15 && (!(yield* this.goTo(s2.x, s2.z, s2.face, 0.3)) || !on())) return off();
		if (Math.abs(Math.atan2(Math.sin(s2.face - this.mover.h), Math.cos(s2.face - this.mover.h))) > 0.05) yield* this.turnTo(s2.face);
		// (Side on to the eye, `sideOn`: the hand on the eye's side holds the leg from under it, so the paw is seen over it;
		// the other works at the pad from its far side, over it on the picture, and flicks the thorn away out there.)
		this.leadFox = eyeSideRight(this.mover.h);
		// (Its holding hand's arm short of every place on the leg clear of it (`thornHold`), bowed to it from here as it
		// will be (`thornBowed`): one step in toward the paw, by about that much, where there is room for it. Bowed, its
		// arm gets nearer the leg's top, up from the pad: the leg is then lower in its body's frame, under its shoulder.)
		const ls = this.leadFox ? 1 : -1;
		const bowed = this.thornBowed(ls);
		const hold = bowed ? this.thornHold(ls, bowed) : null;
		if (hold && hold.short > THORN_SHORT) {
			const m = this.mover;
			const step = Math.min(1.5 * hold.short, THORN_IN);
			yield* this.goTo(m.x + Math.cos(m.h) * step, m.z - Math.sin(m.h) * step, m.h, 0.2);
			if (!on()) return;
		}
		this.thornAt = hold ? hold.at : 0;
		this.thornOff = hold ? hold.off : 0;
		sc.phase = 'take';
		yield* this.playBeats('pawTake', ROBOT_ACTS.pawTake.dur, [[THORN.take.at, 'paw_take']]);
		if (!on()) return;
		sc.phase = 'pull';
		yield* this.playBeats('thornPull', ROBOT_ACTS.thornPull.dur, [[THORN.pull.tug, 'thorn_pull']]);
		if (!on()) return;
		sc.phase = 'wrap';
		yield* this.playBeats('bandageWrap', ROBOT_ACTS.bandageWrap.dur, [[THORN.wrap.at, 'bandage_wrap', THORN.wrap.long]]);
		th.wrap = 1;
		th.worn = true;
		th.offAt = sim.time + THORN.wear + THORN.more * this.r();
		yield* this.play('pawLet', ROBOT_ACTS.pawLet.dur);
		this.leadFox = null;
		sc.phase = 'done';
		// It watches it try the paw and go off on it; it comes back to it: a hand held down to it.
		const done = sim.time;
		while (on() && sc.phase !== 'thank' && sim.time - done < 12) {
			this.look([fm.x, 0.3, fm.z], 0.3);
			yield;
		}
		if (!on() || sc.phase !== 'thank') return;
		this.leadFox = this.foxRight();
		yield* this.play('handLow', ROBOT_ACTS.handLow.dur);
		this.leadFox = null;
		yield* this.play('nod', 0.8);
	}
	/** The thorn's sore paw, its pad (or `at` in the leg's lower bone); in a rehearsal (no fox), where a fox would hold it out before it, over the ground it stands on. */
	private thornPaw(at: V3 = THORN_PAD): V3 {
		const m = this.mover;
		// (Up the leg is away from it: the paw is held out to it.)
		const d = THORN_REACH + (at[1] - THORN_PAD[1]);
		const gy = this.pose ? (this.pose.ground[0] + this.pose.ground[1]) / 2 : 0;
		if (this.sim.rehearsing) return [m.x + Math.cos(m.h) * d, THORN_PAW[1], m.z - Math.sin(m.h) * d];
		return this.sim.thornPad(at);
	}
	/**
	 * How it bows to the thorn's paw (`pawTake` to `pawLet`), the hand on side `ls` (1: its right) holding the leg:
	 * its body turned on its feet to have the paw before it (`twist`), over toward the holding hand by as much as that
	 * hand is nearer the paw than `THORN_SIDE` (neither arm then reaches further in, where it would be through itself);
	 * the bow that brings the paw to `THORN_WORK`'s height in its body's frame, turned `tw` on its feet and crouched
	 * `sq` (`bowAt`); the most a crouch leaves room for, its barrel's rim over the ground (`bowMax`); and as deep a
	 * crouch as leaves the bow the paw needs within that (`crouch`).
	 */
	private thornAim(ls: number) {
		const m = this.mover;
		const P = this.thornPaw();
		const far = Math.hypot(P[0] - m.x, P[2] - m.z) || 1;
		const twist = clamp(turnTo(m.h, headingOf(P[0] - m.x, P[2] - m.z)) + (ls * (THORN_SIDE - THORN_GRIP * Math.cos(THORN_UNDER))) / far, -0.35, 0.35);
		const gy = this.pose ? (this.pose.ground[0] + this.pose.ground[1]) / 2 : 0;
		const bowAt = (sq: number, tw: number) => {
			const fwd = (P[0] - m.x) * Math.cos(m.h + tw) - (P[2] - m.z) * Math.sin(m.h + tw);
			const up = P[1] - gy - lerp(RB.seat, RB.seatDown, sq);
			return clamp(Math.asin(clamp(THORN_WORK[1] / Math.hypot(fwd, up), -1, 1)) - Math.atan2(up, fwd), 0, THORN_BOW);
		};
		const bowMax = (sq: number) => Math.asin(clamp((lerp(RB.seat, RB.seatDown, sq) - THORN_CLEAR) / THORN_RIM));
		let crouch = THORN_SQUAT;
		while (crouch > 0 && bowAt(crouch, twist) > bowMax(crouch)) crouch = Math.max(0, crouch - 0.1);
		return { P, twist, crouch, bowAt, bowMax };
	}
	/**
	 * The holding hand's places on the sore leg (`THORN_LEG`), in the frame `body`, hand side `ls`: each `THORN_GRIP`
	 * off the leg's line, out square to it to its own side and round under it by `THORN_UNDER` (so the paw is seen
	 * over it). (The leg's lower bone is straight: its places are along the line from its top to the pad.)
	 */
	private thornGrips(body: M4, ls: number): V3[] {
		const a = toLocal(body, this.thornPaw([THORN_PAD[0], 0, 0]));
		const b = toLocal(body, this.thornPaw());
		const l = Math.hypot(b[0] - a[0], b[1] - a[1], b[2] - a[2]) || 1;
		const d: V3 = [(b[0] - a[0]) / l, (b[1] - a[1]) / l, (b[2] - a[2]) / l];
		// (Its side and up, square to the leg.)
		const square = (v: V3): V3 => {
			const k = v[0] * d[0] + v[1] * d[1] + v[2] * d[2];
			const w: V3 = [v[0] - k * d[0], v[1] - k * d[1], v[2] - k * d[2]];
			const n = Math.hypot(w[0], w[1], w[2]) || 1;
			return [w[0] / n, w[1] / n, w[2] / n];
		};
		const out = square([0, 0, ls]);
		const up = square([0, 1, 0]);
		const c = THORN_GRIP * Math.cos(THORN_UNDER);
		const s = THORN_GRIP * Math.sin(THORN_UNDER);
		return THORN_LEG.map((y) => {
			const u = y / THORN_PAD[1];
			return [a[0] + (b[0] - a[0]) * u + c * out[0] - s * up[0], a[1] + (b[1] - a[1]) * u + c * out[1] - s * up[1], a[2] + (b[2] - a[2]) * u + c * out[2] - s * up[2]];
		});
	}
	/**
	 * Where on the sore leg its holding hand (side `ls`) takes it, its body posed `pose`: the place it has (`keep`, of
	 * `THORN_LEG`, set off `keepOff`) while that still does, else the first from the paw that does, set off the leg by
	 * the least of `THORN_OFF`: its arm gets to it with `SELF_GAP` round it from its own barrel and head and none of
	 * it in the fox (as `giveWay` takes it). Where none does, the one in its reach with the most room, which its arm
	 * solver then holds it nearest; and how far its arm falls short of the nearest place clear of it but out of its
	 * reach (`thornPart` steps in by about that).
	 */
	private thornHold(ls: number, pose: RobotPose, keep = -1, keepOff = 0): { at: number; off: number; short: number } {
		const body = robotBody(pose);
		const head = robotHead(pose, IDENT);
		const s: V3 = [RB.shoulder[0], RB.shoulder[1], ls * RB.shoulder[2]];
		const fox = this.sim.rehearsing ? [] : this.sim.fox.balls;
		const grips = this.thornGrips(body, ls);
		let short = Infinity;
		let most = -Infinity;
		let best = 0;
		let bestOff = 0;
		const tries: [number, number][] = THORN_OFF.flatMap((o) => [...grips.keys()].map((k): [number, number] => [k, o]));
		for (const [k, o] of keep >= 0 ? [[keep, keepOff] as [number, number], ...tries] : tries) {
			const g = grips[k];
			const h: V3 = [g[0], g[1], g[2] + ls * o];
			const arm = elbowAt(ls, h, [0, -0.25, ls]);
			const fore: V3 = [(arm.elbow[0] + arm.hand[0]) / 2, (arm.elbow[1] + arm.hand[1]) / 2, (arm.elbow[2] + arm.hand[2]) / 2];
			const inFox = ([q, r]: readonly [V3, number]) => {
				const w = xform(body, q);
				return fox.some((b) => Math.hypot(b.p[0] - w[0], b.p[1] - w[1], b.p[2] - w[2]) < b.r + 0.02 + r);
			};
			if (([[h, ARM_RS[2]], [fore, ARM_RS[1]]] as const).some(inFox)) continue;
			if (Math.hypot(arm.hand[0] - h[0], arm.hand[1] - h[1], arm.hand[2] - h[2]) < 0.003) {
				const room = armRoom(ls, arm, head, []);
				if (room >= SELF_GAP) return { at: k, off: o, short: 0 };
				if (room > most) [most, best, bestOff] = [room, k, o];
			} else if (o === 0 && barrelDist(h) >= ARM_RS[2] + SELF_GAP) short = Math.min(short, Math.hypot(h[0] - s[0], h[1] - s[1], h[2] - s[2]) - (RB.upper + RB.fore));
		}
		return { at: best, off: bestOff, short: short === Infinity ? 0 : short };
	}
	/** Its body bowed to the thorn's paw as it will be from where it stands (`thornAim`), the hand on side `ls` holding the leg. */
	private thornBowed(ls: number): RobotPose | null {
		if (!this.pose) return null;
		const a = this.thornAim(ls);
		return { ...this.pose, x: this.mover.x, z: this.mover.z, h: this.mover.h, twist: a.twist, squat: a.crouch, lean: Math.min(a.bowAt(a.crouch, a.twist), a.bowMax(a.crouch)) };
	}
	/** The fox's back, over its chest and belly: where a hand rests on it. */
	private foxBack(): V3 {
		foxBones(this.sim.fox.pose, this.foxBuf);
		const c = this.foxBuf[ABONE.foxChest];
		const b = this.foxBuf[ABONE.foxBelly];
		return [(c[12] + b[12]) / 2, (c[13] + b[13]) / 2, (c[14] + b[14]) / 2];
	}
	/** Of a morning: the fox comes running; it turns to it and pats its head. */
	private *greetPart(): Run {
		const sim = this.sim;
		const sc = sim.scene;
		const on = () => this.playing('greet');
		const fm = sim.fox.mover;
		while (on() && sc.phase !== 'here' && sim.time - sc.began < 10) {
			this.look([fm.x, 0.45, fm.z], 0.3);
			yield;
		}
		if (!on() || sc.phase !== 'here') return;
		yield* this.playBeats('notice', 0.7, []);
		const right = handSide('pat', headingOf(fm.x - this.mover.x, fm.z - this.mover.z), 0.75) ?? this.foxRight();
		yield* this.turnFor(fm.x, fm.z, right, 0.75);
		this.leadFox = right;
		sc.phase = 'pat';
		yield* this.playBeats('pat', ROBOT_ACTS.pat.dur, [[0.95, 'greet_pat'], [1.6, 'greet_pat']]);
		sc.phase = 'done';
	}
	/**
	 * Nightfall: a few steps to a place with room for a fox at its feet (`bedSpot`), facing the fire; the fox curls
	 * up against its feet; a hand on it, and it powers down there with it. At dawn it wakes first, stretches, and
	 * looks down at the fox still asleep before it goes about its day.
	 */
	private *sleepPart(): Run {
		const sim = this.sim;
		const sc = sim.scene;
		const m = this.mover;
		const on = () => this.playing('sleep');
		const s = sim.bedSpot();
		if (!s || (Math.hypot(m.x - s.x, m.z - s.z) > 0.1 && !(yield* this.goTo(s.x, s.z, s.face, 0.6)))) return;
		if (!on()) return;
		sc.phase = 'settled';
		const fm = sim.fox.mover;
		while (on() && sc.phase !== 'curl' && sim.time - sc.began < 18) {
			this.look([fm.x, 0.3, fm.z], 0.3);
			yield;
		}
		if (on() && sc.phase === 'curl') {
			yield* this.playBeats('notice', 1.2, []);
			// A turn on the spot to it, the hand on the eye's side toward it: reached for round its own side, the hand would
			// go wide, into whatever stands there.
			const back = this.foxBack();
			const to = headingOf(back[0] - m.x, back[2] - m.z);
			yield* this.turnFor(back[0], back[2], handSide('goodnight', to, 0.9) ?? eyeSideRight(to), 0.9);
			this.leadFox = this.foxRight();
			sc.phase = 'touch';
			yield* this.playBeats('goodnight', ROBOT_ACTS.goodnight.dur, [[1.3, 'goodnight_touch', 1.6]]);
			sc.phase = 'night';
			this.leadFox = null;
		}
		if (!sim.isNight) return;
		yield* this.play('powerDown', 2.6);
		this.down = true;
		this.count('powerDown');
		if (!on()) return;
		while (sim.isNight) yield;
		sim.sceneDay.slept = Math.floor((sim.time - DAWN) / DAY);
		yield* this.rise();
		// Its stretch stirs the fox; it looks down at it as it wakes, a moment longer than a glance.
		sc.phase = 'morning';
		yield* this.play('stretch', 1.5);
		if (!on()) return;
		this.look([fm.x, 0.25, fm.z], 2.2);
		yield* this.wait(2.2);
	}
	/**
	 * A visitor in the dark: it works on till the fox growls; a look down at it, then round the way it stares, and it
	 * watches the dark; once the fox has come back to its side (or a while after its bark), its lamps turned up and
	 * held on what is out there (`lamp`; `Sim.visitor` `lampOn`) till it is gone; and a pat for the fox once it has
	 * shaken it off.
	 */
	private *visitorPart(): Run {
		const sim = this.sim;
		const sc = sim.scene;
		const v = sim.visitor;
		const on = () => this.playing('visitor');
		const roused = () => sc.phase === 'growl' || sc.phase === 'bark' || sc.phase === 'back' || sc.phase === 'by';
		while (on() && !roused() && sim.visitorHere) {
			this.keepBusy();
			yield;
		}
		if (!on() || !sim.visitorHere) return;
		this.rest();
		yield* this.playBeats('notice', 0.9, [[0.25, 'robot_notice']]);
		if (!on()) return;
		const at = sim.visitorLook();
		this.look(at, 2);
		if (sim.visitorHere) yield* this.turnTo(headingOf(at[0] - this.mover.x, at[2] - this.mover.z));
		const since = sim.time;
		while (on() && sim.visitorHere && sc.phase !== 'by' && sim.time - since < 7) {
			this.look(sim.visitorLook(), 0.3);
			yield;
		}
		if (!on()) return;
		if (sim.visitorHere) {
			v.lampOn = true;
			sim.beat(this, 'robot_lamp', VISITOR.lampUp);
			this.hold('lamp');
			yield* this.until(() => !on() || !sim.visitorHere, 14);
			this.rest();
		}
		if (!on()) return;
		// It watches the dark a moment more, then the fox.
		const fm = sim.fox.mover;
		yield* this.wait(0.6);
		this.look([fm.x, 0.4, fm.z], 3);
		if (!(yield* this.until(() => !on() || sc.phase === 'calm', 10)) || !on()) return;
		if (Math.hypot(fm.x - this.mover.x, fm.z - this.mover.z) > VISITOR_REACH) return;
		const right = handSide('pat', headingOf(fm.x - this.mover.x, fm.z - this.mover.z), 0.75) ?? this.foxRight();
		yield* this.turnFor(fm.x, fm.z, right, 0.75);
		this.leadFox = right;
		sc.phase = 'pat';
		yield* this.playBeats('pat', ROBOT_ACTS.pat.dur, [[0.95, 'visitor_pat'], [1.6, 'visitor_pat']]);
		sc.phase = 'done';
	}
	/** The tuft alight: a start, the kettle, the fire put out; then a look at the fox, and a forgiving pat. */
	private *dousePart(): Run {
		const sim = this.sim;
		const sc = sim.scene;
		const b = sim.blaze;
		const on = () => this.playing('tailFire');
		while (on() && sc.phase !== 'fire' && sim.time - sc.began < 30) {
			this.keepBusy();
			yield;
		}
		if (!on() || sc.phase !== 'fire') return;
		this.rest();
		this.look([b.x, 0.25, b.z], 2.4);
		yield* this.playBeats('alarm', 0.9, [[0.12, 'robot_alarm']]);
		// To the kettle as fast as it can waddle.
		const k = SPOTS.kettle;
		if (!(yield* this.goTo(k.x, k.z, k.face, 0.62))) return;
		yield* this.playBeats('kettleGrab', 1.2, [[0.7, 'kettle_grab']]);
		const d = sim.sceneSpot('douse', this);
		if (d && (yield* this.goTo(d.x, d.z, headingOf(b.x - d.x, b.z - d.z), 0.62))) {
			yield* this.playBeats('douse', ROBOT_ACTS.douse.dur, [[0.95, 'douse'], [1.05, 'steam', 2.5]]);
			sc.phase = 'out';
			const fm = sim.fox.mover;
			this.look([fm.x, 0.4, fm.z], 2.5);
			yield* this.wait(1.2);
			if ((yield* this.until(() => !on() || sc.phase === 'sorry', 9)) && on()) {
				// (The kettle is in its right hand: the left pats.)
				// (Turned so far round to the fox that the pat shows: at the first of these turns that is in `turned` with
				// the left on the eye's side, or failing that in `turned`; with none, a look is all it gets.)
				const to = headingOf(fm.x - this.mover.x, fm.z - this.mover.z);
				const offs = [0.75, 0.45, 1.05];
				const off = offs.find((o) => seenTurned('pat', to - o) && !eyeSideRight(to - o)) ?? offs.find((o) => seenTurned('pat', to - o));
				this.leadFox = false;
				if (off !== undefined) {
					yield* this.turnFor(fm.x, fm.z, false, off);
					yield* this.playBeats('pat', ROBOT_ACTS.pat.dur, [[0.95, 'forgive_pat'], [1.6, 'forgive_pat']]);
				} else yield* this.wait(1.4);
				sc.phase = 'forgiven';
				this.leadFox = null;
			}
		}
		yield* this.returnKettle();
	}
	/** The kettle back on the stove. */
	*returnKettle(): Run {
		const k = SPOTS.kettle;
		if (!(yield* this.goTo(k.x, k.z, k.face, 0.5))) {
			yield* this.wait(1);
			return;
		}
		yield* this.playBeats('kettlePut', 1.2, [[0.75, 'kettle_back']]);
	}

	update(dt: number) {
		this.upkeep(dt);
		this.advance();
		this.mover.step(dt, (x, z, h) => this.free(x, z, h));
		const m = this.mover;
		this.stepper.update(dt, { x: m.x, z: m.z, h: m.h, vx: m.vx, vz: m.vz, omega: m.omega }, WADDLE, undefined, 0.16, 1.7, 0.03, this.land);
		// A foot set down in a puddle splashes.
		this.stepper.feet.forEach((f, i) => {
			if (f.planted && !this.wasDown[i]) {
				const wet = inWater(f.x, f.z, this.sim.wx.pool);
				this.sim.emit({ kind: wet ? 'splash' : 'step', x: f.x, z: f.z, time: this.sim.time, strength: wet ? 0.4 + 0.6 * this.sim.wx.pool : clamp(0.4 + m.v) });
				if (wet) this.count('splash');
				// (A print where it walks; not for each shuffle of its feet as it stands and turns.)
				else if (m.v > 0.1) this.sim.print(0, f.x, f.z, f.yaw, this.stepper.defs[i].side > 0);
			}
			this.wasDown[i] = f.planted;
		});
		this.pose = this.makePose(dt);
		this.carryKettle(dt);
		worksHeld(this, this.boneBuf);
		this.placeCrumb();
	}
	/**
	 * The kettle, held: it hangs from the hand by its grip, turned with the robot as it walks (its spout ahead; eased
	 * round, so it swings on a little after a turn) and tipped toward its spout to pour. Picked up and put down it is
	 * turned as it stood on the stove; let go, it is back on the stove as it stood.
	 */
	private carryKettle(dt: number) {
		if (!this.holding) {
			this.kettle = null;
			this.kettleYaw = 0;
			return;
		}
		const hand = robotBones(this.pose, this.boneBuf).handR;
		const settling = this.act === 'kettleGrab' || this.act === 'kettlePut';
		const to = settling ? 0 : this.mover.h;
		this.kettleYaw = ease(this.kettleYaw, this.kettleYaw + turnTo(this.kettleYaw, to), dt, 0.35);
		const g = KETTLE_GRIP;
		this.kettle = chain(translate(hand[0], hand[1] - GRIP + 0.02, hand[2]), rotY(this.kettleYaw), rotZ(-this.kettleTilt), translate(-g[0], -g[1], -g[2]));
	}

	private makePose(dt: number): RobotPose {
		const m = this.mover;
		const sim = this.sim;
		const t = sim.time;
		const [L, R] = this.stepper.feet;
		const liftL = L.planted ? 0 : Math.sin(Math.PI * L.swing);
		const liftR = R.planted ? 0 : Math.sin(Math.PI * R.swing);
		const moving = clamp(m.v / 0.3);
		// The waddle: weight over the standing foot, a tip that way, a small rise through each step.
		this.sway = ease(this.sway, 0.034 * (liftL - liftR), dt, 0.07);
		this.roll = ease(this.roll, 0.085 * (liftL - liftR), dt, 0.07);
		this.bob = ease(this.bob, 0.014 * (liftL + liftR) - 0.005 * moving, dt, 0.05);
		this.acc = ease(this.acc, (m.v - this.prevV) / dt, dt, 0.14);
		this.prevV = m.v;
		const f = dirOf(m.h);
		const ahead = ((R.x - L.x) * f[0] + (R.z - L.z) * f[1]) / 0.17;
		const tending = this.act === 'pawTake' || this.act === 'thornPull' || this.act === 'bandageWrap' || this.act === 'pawLet';
		this.tended = tending ? Math.min(1, this.tended + dt / 0.8) : 0;

		// ---- what the act asks for ----
		const a = this.act;
		const u = clamp(this.actT / this.actDur);
		const at = this.actT;
		let lean = 0.05 * moving + clamp(this.acc * 0.11, -0.14, 0.16);
		let squat = this.down ? 1 : 0;
		// Gathering itself before a walk: down a little and back, then into the first step. Coming to a stop: the
		// weight arrives after the feet, so it dips and rocks once.
		if (m.v > 0.12) this.wasMoving = true;
		else if (this.wasMoving && m.v < 0.03) {
			this.wasMoving = false;
			this.stopped = t;
		}
		const gather = bump(t - this.wind, 0.2, 0.2);
		const arrive = t - this.stopped;
		const dip = arrive < 0.9 ? Math.exp(-arrive * 5) * Math.sin(arrive * 11) : 0;
		if (!this.down) {
			squat += 0.11 * gather + 0.09 * dip;
			lean += -0.06 * gather + 0.07 * dip;
		}
		let twist = 0;
		let hy = 0;
		let hp = 0;
		let hr = 0;
		let hop = 0;
		let eyes = this.down ? 0.16 + 0.05 * Math.sin(t * 1.1) : 1;
		// Arms swing against the feet as it walks; they hang, a little bent, when it stands.
		let aL = arm(0.06 + 0.42 * ahead * moving, 0.1, 0.3 + 0.25 * moving);
		let aR = arm(0.06 - 0.42 * ahead * moving, 0.1, 0.3 + 0.25 * moving);
		// At the desk its hands are over it: they come up as it walks to the keys and go down as it leaves, so they
		// never pass through the crate's edge; and down as it turns from the keys (to the fox beside it), so they are
		// not held out over a crate it no longer faces.
		const desk = (1 - smooth(0.2, 0.6, Math.hypot(m.x - SPOTS.terminal.x, m.z - SPOTS.terminal.z))) * (1 - smooth(DESK_TURN[0], DESK_TURN[1], Math.abs(turnTo(m.h, SPOTS.terminal.face))));
		// (Brought up and in to its chest for a turn on the spot that would swing them into the fox, `turnClear`.)
		const tuck = this.tuck(t);
		if (desk > 0) {
			aL = mixArm(aL, ARM_KEYS, 0.9 * desk * (1 - tuck));
			aR = mixArm(aR, ARM_KEYS, 0.9 * desk * (1 - tuck));
		}
		if (tuck > 0) {
			aL = clearOfBarrel(mixArm(aL, ARMS_IN.reach, tuck));
			aR = clearOfBarrel(mixArm(aR, ARMS_IN.reach, tuck));
		}
		let typing = 0;
		let lookFree = 1;
		let shut = 0;
		// Walking, the head goes first into a turn and nods a little with the steps.
		hy += clamp(m.omega * 0.24, -0.6, 0.6) * moving;
		if (m.path && m.v > 0.05) {
			const p = m.pointAhead(0.9);
			hy += 0.5 * clamp(turnTo(m.h, headingOf(p[0] - m.x, p[1] - m.z)), -0.7, 0.7) * moving;
		}
		hp += -0.05 * moving + 0.03 * (liftL + liftR);
		// Standing: a slow breath, the weight easing from foot to foot.
		// (In a quiet spell, `stillK`, slower and smaller.)
		this.stillK = ease(this.stillK, sim.robotSpell && t < sim.robotSpell.end ? 1 : 0, dt, 0.9);
		this.calmLag += dt * 0.6 * this.stillK;
		const calmT = t - this.calmLag;
		const idle = (1 - moving) * (1 - 0.6 * this.stillK);
		lean += 0.012 * Math.sin(calmT * 1.9) * idle;
		hr += 0.02 * Math.sin(calmT * 0.7 + 1) * idle;
		if (this.down) {
			hp = -0.42 + 0.03 * Math.sin(t * 1.1);
			hr = 0.08;
			lean = 0.07;
			aL = arm(0.02, 0.1, 0.1);
			aR = arm(0.02, 0.1, 0.1);
			lookFree = 0;
		}
		// Keys as a typist strikes them (`typedKey`): words, a pause at each space, a longer one at each line's end.
		const tapAt = (hand: number) => typedKey(hand, t)?.lift ?? 0;
		// Hands over the keys, by `k`; `upL` and `upR` lift each off them (0 resting on a key). The lifts are quick and
		// small: they are added after the arms' springs, which would swallow them.
		let tapL = 0;
		let tapR = 0;
		const keys = (k: number, upL: number, upR: number) => {
			aL = mixArm(aL, ARM_KEYS, k);
			aR = mixArm(aR, ARM_KEYS, k);
			tapL = k * upL;
			tapR = k * upR;
			lean += 0.17 * k;
			typing = Math.max(typing, k);
		};
		// Where the screen is from here, and where the one watching the picture is (the camera looks from +x, +z).
		const scr = clamp(turnTo(m.h, headingOf(SCREEN[0] - m.x, SCREEN[2] - m.z)), -1, 1);
		const cam = clamp(turnTo(m.h, -Math.PI / 4), -1.25, 1.25);
		// A one-handed act is done with the hand on the eye's side of it (its right, when it is turned squarely to or
		// from the eye): chosen as the act begins and kept to its end. `ls`: 1 for the right hand, -1 for the left.
		if (a !== this.actWas) {
			this.actWas = a;
			this.leadR = eyeSideRight(m.h);
			// (The lid is to its right at the kettle, and the last key is the right hand's.)
			if (a === 'kettleLid' || a === 'kettlePeer') this.leadR = true;
			// (A hand on the fox is the hand on its side, chosen as it turned to it; the kettle's is the right.)
			if ((ON_FOX[a] || THORN_HANDS.includes(a)) && this.leadFox !== null) this.leadR = this.leadFox;
			if (a === 'kettleGrab' || a === 'douse' || a === 'kettlePut') this.leadR = true;
			// Both hands up (in wonder, a cheer, a stretch) and its back to the eye: its head, as wide as its shoulders,
			// hides one hand from anywhere behind it. Standing, it turns on the spot until it is no further round than its
			// barrel's own turn (`show`) can bring the rest of the way.
			const e = turnTo(m.h, -Math.PI / 4);
			// (Not the works' acts, projects.ts: they face the part they handle.)
			if (ROBOT_ACTS[a]?.hands === 'both' && !(a in WORKS_ACTS) && m.still && Math.abs(e) > TURN_TO_SHOW) m.turn(m.h + e - Math.sign(e) * TURN_TO_SHOW);
		}
		const ls = this.leadR ? 1 : -1;
		// An act done with the hands is done a little toward the eye, so that a hand is not acted behind the head or the
		// barrel: the barrel turns on its feet (`showTwist`). (`k`: how far into the act.)
		const both = ROBOT_ACTS[a]?.hands === 'both';
		const shown = showTwist(m.h, ls, both);
		const show = (k: number) => {
			twist += shown * k;
		};
		const lead = (to: Reach, k: number) => {
			if (this.leadR) aR = mixArm(aR, to, k);
			else aL = mixArm(aL, to, k);
		};
		/** Its body and head as they were posed last step: for a hand that goes to a place in the world, or on its own head. */
		const body = this.pose ? robotBody(this.pose) : IDENT;
		const headIn = this.pose ? robotHead(this.pose, IDENT) : IDENT;
		// ---- the scenes' acts ----
		sim.touch = null;
		/**
		 * Sends the lead hand to a place in the world (kept before its shoulder: played where the place is out of reach, it
		 * reaches toward it), `off` from it in its own frame (forward, up, out to the hand's side).
		 */
		const handTo = (p: V3, k: number, pole: V3 = [-0.2, 0.3, 1], off: V3 = [0, 0, 0]) => {
			const q = toLocal(body, p);
			const r: V3 = [clamp(q[0] + off[0], 0.18, 0.62), clamp(q[1] + off[1], 0.12, 0.85), clamp(q[2] * ls + off[2], 0.22, 0.66)];
			lead(elbowAt(1, r, pole), k);
		};
		/**
		 * A hand laid on the fox: `r` (in the frame of the hand on side `side`, as `handTo` keeps it, its elbow by
		 * `pole`) moved back against `dir` (its way in, a unit, in the world) till the hand as drawn (`handDrawn`) is on the
		 * fox's body as drawn (`Sim.hull`, as it was a step ago), `TOUCH_PRESS` into its coat; with `drop`, first brought
		 * on along `dir` by up to that, to lie on it and not over it (the place is where it rests, from the act's measure
		 * of where the fox is). A hand already clear of it and not dropped is left where it is.
		 * (The authored places were in the fox's coarse balls, a skull's middle and a fixed rest over it: under the coat
		 * where its head is drawn lower, or held off where it is higher; the arm solver then fought the hand to it.)
		 */
		const onFur = (r: V3, dir: V3 | null, side: number, pole: V3, drop = 0): V3 => {
			if (!fox || sim.rehearsing) return r;
			/** Its way out of the fox where it is deepest in at the last place measured (`Hull.room`'s, in the world). */
			const away: V3 = [0, 1, 0];
			/** How far the hand as drawn, at `p` (in its frame), is from the fox's body as drawn, less the press. */
			const roomAt = (p: V3) => {
				const a = elbowAt(1, p, pole);
				const ux = a.hand[0] - a.elbow[0];
				const uy = a.hand[1] - a.elbow[1];
				const uz = a.hand[2] - a.elbow[2];
				const ul = Math.hypot(ux, uy, uz) || 1;
				let least = Infinity;
				for (const [down, rad] of handDrawn()) {
					const t = down / ul;
					const w = xform(body, [a.elbow[0] + ux * t, a.elbow[1] + uy * t, (a.elbow[2] + uz * t) * side]);
					const v = sim.hull.room(WHO_HULL.fox, w[0], w[1], w[2], rad, TOUCH_WAY);
					if (v < least) {
						least = v;
						[away[0], away[1], away[2]] = [TOUCH_WAY[0], TOUCH_WAY[1], TOUCH_WAY[2]];
					}
				}
				return least + TOUCH_PRESS;
			};
			// (No way in given: the way straight out of the coat where it is deepest in, from the place asked for.)
			if (!dir && roomAt(r) >= 0) return r;
			const v = dir ?? [-away[0], -away[1], -away[2]];
			const dl = toLocal(body, [body[12] + v[0], body[13] + v[1], body[14] + v[2]]);
			const d: V3 = [dl[0], dl[1], dl[2] * side];
			const at = (s: number): V3 => [r[0] - d[0] * s, r[1] - d[1] * s, r[2] - d[2] * s];
			/** How far the hand as drawn is from the fox's body as drawn, less the press: placed `s` back along its way. */
			const room = (s: number) => roomAt(at(s));
			/** Between a place clear (`out`) and one in the coat (`hit`), the clear end of the edge between them. */
			const edge = (out: number, hit: number) => {
				for (let i = 0; i < 6; i++) {
					const mid = (out + hit) / 2;
					if (room(mid) < 0) hit = mid;
					else out = mid;
				}
				return out;
			};
			let s = 0;
			if (drop > 0) {
				// (Dropped: in from up to `TOUCH_BACK` back along its way, to the first place it meets the coat, what is behind a part
				// it meets not looked at; meeting none down to `drop` on, where the act put it.)
				let out = TOUCH_BACK;
				for (let u = TOUCH_BACK - TOUCH_STEP; u >= -drop - 1e-9; u -= TOUCH_STEP) {
					if (room(u) < 0) {
						s = room(out) < 0 ? out : edge(out, u);
						break;
					}
					out = u;
				}
			} else if (room(0) < 0) {
				// (In the coat: back out along its way to the nearest place clear of it, `TOUCH_BACK` at most.)
				let hit = 0;
				for (let u = TOUCH_STEP; u <= TOUCH_BACK + 1e-9; u += TOUCH_STEP) {
					if (room(u) >= 0) {
						s = edge(u, hit);
						break;
					}
					hit = u;
					s = u;
				}
			}
			return at(s);
		};
		/**
		 * The lead hand laid on the fox at `p` (`onFox`, with no lift), from above (`onFur`, dropped `drop`), and lifted
		 * `lift` off it: kept before its shoulder as `handTo` keeps it, and then put on the coat.
		 */
		const touchTo = (p: V3, lift: number, k: number, drop: number, pole: V3 = [-0.2, 0.3, 1]) => {
			const q = toLocal(body, p);
			const r: V3 = [clamp(q[0], 0.18, 0.62), clamp(q[1], 0.12, 0.85), clamp(q[2] * ls, 0.22, 0.66)];
			const t = onFur(r, [0, -1, 0], ls, pole, drop);
			// (Lifted straight up in the world, in its frame: its body leans.)
			const up = toLocal(body, [body[12], body[13] + 1, body[14]]);
			lead(elbowAt(1, [t[0] + up[0] * lift, t[1] + up[1] * lift, t[2] + up[2] * ls * lift], pole), k);
		};
		/** Turns its head to look at a place (yaw and pitch from its body), by `k`. */
		const lookAt = (p: V3, k: number) => {
			const dx = p[0] - m.x;
			const dz = p[2] - m.z;
			hy = lerp(hy, clamp(turnTo(m.h, headingOf(dx, dz)), -1.3, 1.3), k);
			// (The head rides the leant body: its pitch is from the body's.)
			hp = lerp(hp, clamp(Math.atan2(p[1] - 1.05, Math.hypot(dx, dz)) + lean, -0.75, 0.45), k);
		};
		const fox = sim.fox;
		/** Its hand is near enough the fox to be on it: the touch is told (`Sim.touch`). */
		const foxNear = !!fox && !sim.rehearsing && Math.hypot(fox.mover.x - m.x, fox.mover.z - m.z) < 1.3;
		/** A place on the fox: on its crown (`head`, `along` forward of the skull's middle, toward its nose) or its back, `lift` over where the hand rests on the fur. */
		const onFox = (where: 'head' | 'back', along: number, lift: number, aside = 0): V3 => {
			let c: V3;
			let fx: number;
			let fz: number;
			const rest = where === 'head' ? HEAD_RS[0] + ARM_RS[2] - 0.045 : 0.1 + ARM_RS[2] - 0.04;
			if (sim.rehearsing) {
				// (A rehearsal plays the act at any facing, whatever the fox is doing meanwhile: the part where the scenes put
				// it, in the robot's own frame (forward, toward the hand's side, up), as measured over them: a crown sat up
				// before it, a back of a fox sat or stood, of one lying.)
				const [fw, sd, up] = where === 'head' ? [0.34, 0.4, 0.45] : a === 'pet' || a === 'pat' ? [0.5, 0.5, 0.36] : [0.52, 0.6, 0.17];
				const k = this.leadR ? 1 : -1;
				c = [m.x + Math.cos(m.h) * fw + Math.sin(m.h) * sd * k, up, m.z - Math.sin(m.h) * fw + Math.cos(m.h) * sd * k];
				fx = Math.cos(m.h);
				fz = -Math.sin(m.h);
			} else {
				const fb = foxBones(fox.pose, this.foxBuf);
				if (where === 'head') {
					c = fb.head;
					fx = fb.nose[0] - fb.head[0];
					fz = fb.nose[2] - fb.head[2];
				} else {
					const p = this.foxBuf[ABONE.foxChest];
					const q = this.foxBuf[ABONE.foxBelly];
					c = [(p[12] + q[12]) / 2, (p[13] + q[13]) / 2, (p[14] + q[14]) / 2];
					fx = p[12] - q[12];
					fz = p[14] - q[14];
				}
			}
			const l = Math.hypot(fx, fz) || 1;
			fx /= l;
			fz /= l;
			// (Aside: toward the robot's side of it.)
			const sx = m.x - c[0];
			const sz = m.z - c[2];
			const sl = Math.hypot(sx, sz) || 1;
			return [c[0] + fx * along + (sx / sl) * aside, c[1] + rest + lift, c[2] + fz * along + (sz / sl) * aside];
		};
		// The kettle: carried in the right hand, its spout turned the way it walks (each act below may take the hand).
		if (this.holding && a !== 'kettleGrab' && a !== 'kettlePut' && a !== 'douse') aR = mixArm(aR, ARM_KETTLE, 1);
		let tilt = 0;
		let pour = 0;
		switch (a) {
			case 'notice': {
				// Stopped where it was (the hands stay on the keys if they were on them); the head turns down to the fox
				// and holds there; a small tilt as it takes it in.
				if (desk > 0.5) keys(1, 0, 0);
				const k = smooth(0, 0.35, at);
				if (fox) lookAt(fox.balls.length ? fox.balls[0].p : [fox.mover.x, 0.4, fox.mover.z], k);
				hr += 0.12 * smooth(0.45, 0.8, at) * Math.sign(clamp(hy, -1, 1) || 1);
				lean -= 0.03 * k;
				lookFree = 0;
				break;
			}
			case 'pet': {
				// Anticipation (up a little, a breath), the lean and the reach; three slow strokes from the brow back over
				// the crown, the hand lifted a little to come back for each; a scratch behind the ear; the hand off.
				const D = this.actDur;
				const k = span(at, 0.45, D - 0.35, 0.65);
				const pre = bump(at, 0.25, 0.16);
				lean += 0.22 * k - 0.04 * pre;
				squat += 0.12 * k;
				twist += 0.1 * ls * k;
				const n = clamp((at - 1.35) / 3.15) * 3;
				const u = n - Math.floor(Math.min(n, 2.999));
				const strokes = at > 1.35 && at < 4.5;
				let along = 0.05;
				// (Up over the head and out to its side till the fox has ducked, `PET_HAND`; then down onto the crown.)
				const over = 1 - smooth(PET_HAND.waits, 1.15, at);
				let lift = PET_HAND.up * over;
				let aside = PET_HAND.out * over;
				if (strokes) {
					along = u < 0.7 ? 0.05 - 0.17 * smooth(0, 0.7, u) : -0.12 + 0.17 * smooth(0.7, 1, u);
					lift = u < 0.7 ? 0 : 0.035 * Math.sin(Math.PI * (u - 0.7) / 0.3);
				}
				if (at >= 4.5) {
					// Behind the ear on its side: a quick small scratch, then off.
					const sc = smooth(4.5, 4.7, at);
					along = lerp(0.05, -0.05, sc);
					aside = 0.06 * sc;
					lift = 0.012 * Math.sin(at * 48) * span(at, 4.6, 5.1, 0.1) + 0.1 * smooth(5.05, 5.5, at);
				}
				if (fox) {
					const p = onFox('head', along, lift, aside);
					touchTo(onFox('head', along, 0, aside), lift, k, TOUCH_DROP);
					lookAt(p, smooth(0, 0.4, at));
					if (foxNear && k > 0.3) sim.touch = { hand: this.leadR ? 1 : 0, on: ON_FOX.pet };
				}
				hr += 0.14 * ls * k;
				lookFree = 0;
				break;
			}
			case 'pat': {
				// A bend, and two pats on the head: up, down, up, down; then up and away.
				const D = this.actDur;
				const k = span(at, 0.3, D - 0.3, 0.55);
				lean += 0.18 * k;
				squat += 0.1 * k;
				const lift = 0.09 * (1 - bump(at, 0.95, 0.14) - bump(at, 1.6, 0.14)) + 0.06 * smooth(1.8, 2.2, at);
				if (fox) {
					const p = onFox('head', 0, lift);
					// (In and out over the head, not through it: the hand is blended from its side to the crown by `k`, a straight
					// way through the side of the head; lifted `PAT_ARC` more there, by (1 - k), it goes up and over. (A rehearsal
					// has no head there to go round.)
					touchTo(onFox('head', 0, 0), lift + (sim.rehearsing ? 0 : 4 * PAT_ARC * (1 - k)), k, TOUCH_DROP);
					lookAt(p, smooth(0, 0.3, at));
					if (foxNear && k > 0.3 && lift < 0.03) sim.touch = { hand: this.leadR ? 1 : 0, on: ON_FOX.pat };
				}
				hr += 0.12 * ls * k;
				lookFree = 0;
				break;
			}
			case 'comfort': {
				// Settled down beside it, bent over it (more in the rain: a roof over it), a hand resting on its back
				// with now and then a slow stroke; the head turned down to it, tipped.
				const D = this.actDur;
				const k = span(at, 0.5, D - 0.6, 0.9);
				squat += 0.42 * k;
				lean += (0.16 + 0.22 * sim.rainy) * k;
				twist += 0.12 * ls * k;
				const stroke = 0.5 - 0.5 * Math.cos(Math.max(0, at - 2.2) * ((2 * Math.PI) / 2.6));
				const pressed = sim.scene.phase === 'press' ? 1 : 0;
				if (fox) {
					// (On the coat as drawn, `touchTo`: lifted off it on the way in and out.)
					const p = onFox('back', 0.04 - 0.08 * stroke, 0);
					touchTo(p, 0.07 * (1 - smooth(0.9, 1.5, at)) + 0.08 * smooth(D - 1.1, D - 0.6, at), k, TOUCH_DROP);
					const head = fox.balls.length ? fox.balls[0].p : p;
					lookAt(head, smooth(0, 0.5, at));
					if (foxNear && k > 0.5 && at > 1.3 && at < D - 0.9) sim.touch = { hand: this.leadR ? 1 : 0, on: ON_FOX.comfort };
				}
				hr += (0.14 + 0.08 * pressed) * ls * k;
				lookFree = 0;
				break;
			}
			case 'goodnight': {
				// A hand down onto the curled fox, held there; the eyes going low.
				const D = this.actDur;
				const k = span(at, 0.4, D - 0.45, 0.75);
				squat += 0.32 * k;
				lean += 0.14 * k;
				if (fox) {
					const p = onFox('back', 0, 0.06 * (1 - smooth(0.9, 1.3, at)) + 0.08 * smooth(D - 0.9, D - 0.45, at));
					handTo(p, k);
					lookAt(p, smooth(0, 0.5, at));
					if (foxNear && k > 0.5 && at > 1.2 && at < D - 0.8) sim.touch = { hand: this.leadR ? 1 : 0, on: ON_FOX.goodnight };
				}
				eyes = 1 - 0.35 * smooth(1.8, D, at);
				hr += 0.1 * ls * k;
				lookFree = 0;
				break;
			}
			case 'pawTake':
			case 'thornPull':
			case 'bandageWrap':
			case 'pawLet': {
				// The thorn. Crouched and bowed over the paw the fox holds out (`THORN_WORK`); the head held up off the bow and
				// turned to the working side, peering down past the fox's head at the paw, its eye a little brighter. One hand at the paw's side, holding it; the other's fingertips to its
				// pad from the other side: a tug, and the thorn flicked out to that side. Then round the paw and round with the
				// strip; then the paw let go, and up again.
				const D = this.actDur;
				// (Into it from wherever it was over `tended`'s while: from the paw's take, in the scene, it is already there.)
				let k = Math.min(smooth(0, 1, this.tended), a === 'pawTake' ? smooth(0, 0.5, at) : 1);
				// (Letting go, it rises out of the crouch over the act's last part, its bow and turn with it: nothing is left
				// for the step after the act to undo at once.)
				const kb = a === 'pawLet' ? k * (1 - smooth(0.4 * D, D, at)) : k;
				// (Turned, crouched and bowed to the paw, `thornAim`; never a bow deeper than the crouch it has on its springs
				// now leaves room for, which lag the bow's.)
				const aim = this.thornAim(ls);
				const P = aim.P;
				twist = lerp(twist, aim.twist, kb);
				squat += aim.crouch * kb;
				const bow = Math.min(aim.bowAt(aim.crouch * kb, twist), aim.bowMax(Math.max(squat, this.pose ? this.pose.squat : 0)));
				lean = lerp(lean, bow, a === 'pawTake' ? smooth(0.3, 1.1, at) : kb);
				// The hands, in its body's frame as it was posed last (the paw's place in it).
				const q = toLocal(body, P);
				// (The holding hand round the lower foreleg, where `thornPart` found its arm gets to (`thornHold`): out to its
				// own side, which is the eye's (the leg held out to it across the gap, `sideOn`), and under it.)
				if (this.pose) ({ at: this.thornAt, off: this.thornOff } = this.thornHold(ls, this.pose, this.thornAt, this.thornOff));
				const g = this.thornGrips(body, ls)[this.thornAt];
				const hold: V3 = [g[0], g[1], g[2] + ls * this.thornOff];
				let work: V3 = [q[0] + 0.015, q[1] + 0.015, q[2] - ls * (2 * THORN_SIDE - THORN_GRIP * Math.cos(THORN_UNDER) + 0.02)];
				// (The free hand comes in after the holding one has the paw, lifting out along `THORN_WAY` before swinging in.)
				let kw = a === 'pawTake' ? smooth(0.4, 0.85, at) : k;
				// (How far along the way in each hand is: out of the way at the start of the take, back along it as it lets go.)
				const go = a === 'pawTake' ? smooth(0.05, D - 0.1, at) : a === 'pawLet' ? 1 - smooth(0, 0.65 * D, at) : 1;
				const goW = a === 'pawTake' ? smooth(0.5, D, at) : go;
				if (a === 'thornPull') {
					const T = THORN.pull;
					const pinch = smooth(0.2, 0.9, at) * (1 - smooth(T.tug, T.tug + 0.12, at));
					// (The tug; then the thorn drawn out of the pad, up and out to its own side, away from the fox, and held up a
					// moment and looked at, against the ground beyond; then flicked off on out that way.)
					const tug = smooth(T.tug, T.tug + 0.1, at) * (1 - smooth(T.tug + 0.15, T.show, at));
					const show = smooth(T.tug + 0.1, T.show, at) * (1 - smooth(T.flick + 0.2, D, at));
					const flick = smooth(T.flick, T.flick + 0.08, at) * (1 - smooth(T.flick + 0.25, D, at));
					work = [work[0] - 0.01 * pinch - 0.03 * tug - 0.03 * show, work[1] + 0.01 * pinch - 0.01 * tug + 0.24 * show + 0.04 * flick, work[2] - ls * (0.05 * tug + 0.2 * show + 0.12 * flick)];
					eyes = Math.max(eyes, 1 + 0.2 * smooth(0, 0.8, at) + 0.15 * show * (1 - flick));
				} else if (a === 'bandageWrap') {
					// (Round and round the paw's sock: tilted along the bow and eased outward at the bottom so hand and elbow stay clear of the barrel.)
					const w = Math.max(0, at - THORN.wrap.at) * 7.5;
					const go = span(at, THORN.wrap.at - 0.2, THORN.wrap.at + THORN.wrap.long + 0.1, 0.2);
					work = [work[0] + (0.015 + 0.025 * Math.cos(w) - 0.025 * Math.sin(w)) * go, work[1] + (0.015 + 0.04 * Math.sin(w)) * go, work[2] - ls * (0.015 + 0.01 * Math.cos(w) - 0.015 * Math.sin(w)) * go];
					eyes = Math.max(eyes, 1.12);
				} else if (a === 'pawLet') kw = 1 - smooth(0.6 * D, D, at);
				if (a === 'pawLet') k = 1 - smooth(0.6 * D, D, at);
				// (Each hand goes in by `THORN_WAY`, out round its own side and in before its chest at the paw's height: from
				// hanging straight to there by its angles it would go through its barrel, the widest of it.)
				const way = (p: V3, u: number): V3 => {
					const w2: V3 = [p[0], p[1] + 0.04, THORN_WAY[1][2]];
					if (u < 0.4) return lerp3(THORN_WAY[0], w2, smooth(0, 0.4, u));
					return lerp3(w2, p, smooth(0.4, 1, u));
				};
				const toArm = (p: V3): Reach => elbowAt(1, p, [0, -0.25, 1]);
				const toWork = (p: V3): Reach => elbowAt(1, p, THORN_WORK_POLE);
				const mirror = (p: V3): V3 => [p[0], p[1], -p[2]];
				const holdR = way(this.leadR ? hold : mirror(hold), go);
				const workW = way(this.leadR ? mirror(work) : work, goW);
				// (Its fingertips to the pad: on the paw as drawn, never in it. Its way in is toward the paw.)
				const workR = ((): V3 => {
					const h = xform(body, [workW[0], workW[1], -ls * workW[2]]);
					const v: V3 = [P[0] - h[0], P[1] - h[1], P[2] - h[2]];
					const l = Math.hypot(v[0], v[1], v[2]);
					return l > 1e-6 ? onFur(workW, null, -ls, THORN_WORK_POLE) : workW;
				})();
				if (this.leadR) {
					aR = mixArm(aR, toArm(holdR), k);
					aL = mixArm(aL, toWork(workR), kw);
				} else {
					aL = mixArm(aL, toArm(holdR), k);
					aR = mixArm(aR, toWork(workR), kw);
				}
				// (Its head is wide: bowed with it, its face would be in the fox's ears, which are over the paw. So it is held
				// back up on its neck as far as it is bowed (its lean eases after the act), and turned aside.)
				lookAt(P, k);
				hy -= ls * 0.35 * k;
				hp = lerp(hp, 1.18, clamp((this.pose ? this.pose.lean : 0) / 0.6));
				hr += 0.2 * ls * k;
				eyes = Math.max(eyes, 1 + 0.1 * k);
				lookFree = 0;
				break;
			}
			case 'handLow': {
				// A hand held down before the fox's face, palm to it, for it to lick; the head down to it. (On the line from the
				// fox's head to the robot, a muzzle and a hand's breadth out, as the act begins: the fox turns its nose to it, the
				// arm comes to it from the robot's side of the fox's face, never over its head, and it stays put as the head turns.)
				const D = this.actDur;
				const k = span(at, 0, D, 0.6);
				squat += 0.1 * k;
				lean += 0.12 * k;
				if (fox && !sim.rehearsing) {
					const fb = foxBones(fox.pose, this.foxBuf);
					const dx = m.x - fb.head[0];
					const dz = m.z - fb.head[2];
					const l = Math.hypot(dx, dz) || 1;
					const out = Math.hypot(fb.nose[0] - fb.head[0], fb.nose[2] - fb.head[2]) + HEAD_RS[2] + ARM_RS[2] + 0.06;
					const start = sim.time - at;
					if (!this.lowHand || Math.abs(this.lowHand.start - start) > 1e-3) this.lowHand = { start, p: [fb.head[0] + (dx / l) * out, fb.nose[1] + 0.01, fb.head[2] + (dz / l) * out] };
					handTo(this.lowHand.p, k);
					lookAt(fb.head, k);
				} else handTo([m.x + Math.cos(m.h) * 0.55, 0.38, m.z - Math.sin(m.h) * 0.55], k);
				hr += 0.12 * ls * k;
				lookFree = 0;
				break;
			}
			case 'alarm': {
				// The head snaps round to the fire; a start, the near hand flung up and the other half way; a beat; then off.
				const st = span(at, 0.05, this.actDur, 0.15);
				const b = sim.blaze;
				lookAt([b.x, 0.25, b.z], smooth(0, 0.12, at));
				lead(reach(0.3, 0.62, 0.55), st);
				if (this.leadR) aL = mixArm(aL, reach(0.3, 0.62, 0.55), 0.45 * st);
				else aR = mixArm(aR, reach(0.3, 0.62, 0.55), 0.45 * st);
				hop = 0.04 * bump(at, 0.15, 0.08);
				lean -= 0.1 * st;
				eyes = 1.25;
				lookFree = 0;
				break;
			}
			case 'lamp': {
				// Its head round to the eyes in the dark and held on them, leant a little toward them, both hands low by
				// its sides; its lamps turned up full (the eyes out there catch them: `Sim.visitor` `lamp`).
				const k = smooth(0, 0.5, at);
				if (sim.visitorHere) lookAt(sim.visitorLook(), k);
				lean += 0.05 * k;
				eyes = 1 + 0.35 * smooth(0, VISITOR.lampUp, at);
				lookFree = 0;
				break;
			}
			case 'kettleGrab': {
				// The right hand to the grip; it closes on it and lifts.
				const out = span(at, 0.0, this.actDur + 0.5, 0.5);
				const up = smooth(0.7, 1.15, at);
				if (at >= 0.7 && !this.holding) {
					this.holding = true;
					this.kettleYaw = 0;
				}
				// (The hand's middle a grip's depth over the grip's middle: there the kettle hangs as it stood. It comes in
				// over the kettle and down onto the grip as it closes, not up from beside it through the kettle.)
				const over = 0.13 * (1 - smooth(0.5, 0.7, at));
				handTo([KETTLE_GRIP[0], KETTLE_GRIP[1] + GRIP - 0.02 + over + 0.14 * up, KETTLE_GRIP[2]], out);
				// (Leant well in: it stands a hand's breadth back from the stove, `SPOTS.kettle`.)
				lean += 0.34 * out - 0.1 * up;
				hp += -0.3 * out;
				lookFree = 0;
				break;
			}
			case 'kettlePut': {
				// Down on the stove where it stood, and the hand off it: up and out past the rim (`OFF_KETTLE`) as it goes back
				// to hang, not down through the kettle.
				// (Let go at 0.75 s, it goes up and out by D - 0.25, and only then back to hang.)
				const D = this.actDur;
				const k = smooth(0, 0.4, at) * (1 - smooth(D - 0.25, D, at));
				const off = Math.max(1 - smooth(0.15, 0.4, at), smooth(0.75, D - 0.25, at));
				handTo([KETTLE_GRIP[0], KETTLE_GRIP[1] + GRIP - 0.02 + 0.14 * (1 - smooth(0.1, 0.7, at)) + 0.1 * smooth(0.8, D, at), KETTLE_GRIP[2]], k, undefined, [0, OFF_KETTLE.up * off, OFF_KETTLE.out * off]);
				if (at >= 0.75) this.holding = false;
				lean += 0.34 * k;
				hp += -0.3 * k;
				lookFree = 0;
				break;
			}
			case 'douse': {
				// Up and out over the fire, and tipped: the water goes on it; held till it is out; a shake of the last drops.
				const D = this.actDur;
				const k = span(at, 0.0, D, 0.45);
				tilt = 1.25 * span(at, 0.55, D - 0.35, 0.35) + 0.15 * Math.sin(at * 18) * span(at, D - 0.7, D - 0.3, 0.1);
				pour = span(at, 0.8, D - 0.45, 0.15);
				aR = mixArm(aR, reach(0.5, 0.62, 0.32), k);
				aL = mixArm(aL, reach(0.42, 0.5, 0.25), 0.7 * k);
				lean += 0.12 * k;
				const b = sim.blaze;
				lookAt([b.x, 0.1, b.z], smooth(0, 0.3, at));
				if (at >= 0.9 && b.out < b.lit) b.out = sim.time;
				lookFree = 0;
				break;
			}
			case 'type': {
				const k = smooth(0, 0.35, at);
				keys(k, tapAt(0), tapAt(1));
				hy += k * (0.5 * scr + 0.1 * Math.sin(t * 0.9));
				// In the rain it hunches over the keys.
				hp += k * (-0.3 + 0.05 * Math.sin(t * 2.3) - 0.12 * sim.rainy);
				lean += 0.07 * sim.rainy * k;
				hr += 0.04 * Math.sin(t * 3.1) * k;
				lookFree = 0.25;
				break;
			}
			case 'enter': {
				// The right hand lifts, hangs a moment, and comes down on the last key.
				const up = span(at, 0.0, 0.3, 0.12);
				keys(1, 0, 0);
				lead(ARM_OVER, up);
				hp += -0.22 + 0.2 * up;
				hy += scr * smooth(0.25, 0.5, at);
				hop = -0.012 * bump(at, 0.36, 0.05);
				lookFree = 0;
				break;
			}
			case 'glance': {
				// The hands stay on the keys; the head is the gaze's, tipped a little, and comes back to the screen.
				const k = span(at, 0.15, this.actDur - 0.3, 0.3);
				keys(0.9, 0, 0);
				hy += scr * (1 - k);
				hr += 0.17 * this.tilt * k;
				hp += 0.08 * k;
				twist += clamp(this.sp.hy.x, -1, 1) * 0.16 * k;
				lookFree = 1;
				break;
			}
			case 'read': {
				keys(0.85, 0, 0);
				hy += scr * smooth(0, 0.3, at);
				hp += 0.1;
				hr += 0.1 * Math.sin(at * 1.3);
				lookFree = this.gaze ? 1 : 0.15;
				break;
			}
			case 'think': {
				// A hand to its chin, head on one side, the aerial nodding. (Its back to the eye, to its head's side.)
				const k = span(at, 0, this.actDur, 0.35);
				keys(1 - k, 0, 0);
				const back = smooth(BACK_TO_EYE[0], BACK_TO_EYE[1], Math.abs(turnTo(m.h, -Math.PI / 4)));
				lead(mixArm(ARM_CHIN, ARM_TEMPLE, back), k);
				show(k);
				hr += 0.24 * k * ls;
				hy += (0.8 * cam + 0.2 * Math.sin(at * 2.2)) * k;
				hp += 0.16 * k;
				lean += -0.04 * k;
				lookFree = 0.3;
				break;
			}
			case 'gaugeLook': {
				hp += 0.5 * smooth(0, 0.5, at);
				hy += 0.3 * Math.sin(at * 2.1) * smooth(0.3, 0.8, at);
				lean += -0.07 * smooth(0, 0.5, at);
				lead(ARM_GLASS, smooth(0.5, 1.2, at));
				twist += 0.3 * ls * smooth(0.5, 1.2, at);
				lookFree = 0;
				break;
			}
			case 'gaugeTap': {
				// Up on its toes, an arm stretched to the glass: tap, tap.
				const tap = Math.max(0, Math.sin(at * 11)) * span(at, 0.15, 1.2, 0.15);
				hp += 0.5;
				lean += -0.07;
				lead(reach(0.21 + 0.06 * tap, 0.83 + 0.04 * tap, 0.6 - 0.03 * tap), 1);
				twist += 0.3 * ls;
				hop = 0.035 * span(at, 0.05, 1.3, 0.2);
				this.sim.kick = tap;
				lookFree = 0;
				break;
			}
			case 'ack': {
				// The head is the gaze's, a little on one side.
				hr += 0.12 * span(at, 0, this.actDur, 0.3);
				lookFree = 1;
				break;
			}
			case 'nod': {
				hp += -0.3 * Math.sin(Math.PI * u) * Math.abs(Math.cos(u * Math.PI * 2));
				lookFree = 0.3;
				break;
			}
			case 'kettlePeer': {
				const k = span(at, 0, this.actDur + 0.5, 0.45);
				lean += 0.24 * k;
				hp += -0.36 * k;
				hr += 0.14 * Math.sin(at * 2.4) * k;
				aL = mixArm(aL, PEER_HANDS, k);
				aR = mixArm(aR, PEER_HANDS, k);
				lookFree = 0;
				break;
			}
			case 'kettleLid': {
				// A hand out to the lid, and it is lifted: steam, the lid rattles, the robot rocks back; then down again.
				// (The lid down by D - 0.6, the hand goes up and out by D - 0.4, and only then back to hang.)
				const D = this.actDur;
				const out = smooth(0, 0.45, at) * (1 - smooth(D - 0.4, D - 0.1, at));
				const up = span(at, 0.55, this.actDur - 0.6, 0.2);
				this.sim.lid = 0.9 * up;
				const back = bump(at, 0.95, 0.22);
				lean += 0.36 - 0.2 * back;
				hp += -0.3 + 0.34 * back;
				aL = mixArm(aL, mixArm(PEER_HANDS, reach(0.3, 0.66, 0.5), back), clamp(out + back));
				// The right hand goes to the knob itself, wherever the lean has put the shoulder, and lifts the lid with it.
				// (Kept in front of the right shoulder: played anywhere but at the stove, or before the robot has come
				// round to it, the knob may be behind it, and a hand sent there goes through its own barrel.)
				// It comes to the knob and goes from it up and out past the rim (`OFF_KETTLE`): blended back to hang from over
				// the lid, the hand would drop through it.
				const knob = toLocal(body, [KNOB[0], KNOB[1] + GRIP + 0.07 * up, KNOB[2]]);
				const off = Math.max(1 - smooth(0.25, 0.55, at), smooth(D - 0.6, D - 0.4, at));
				const lid: V3 = [Math.max(0.35, knob[0]), clamp(knob[1] + OFF_KETTLE.up * off, 0.35, 0.9), clamp(knob[2] + OFF_KETTLE.out * off, 0.2, 0.66)];
				aR = mixArm(aR, elbowAt(1, lid, [-0.2, 0.3, 1]), out);
				lookFree = 0;
				break;
			}
			case 'peer': {
				const k = span(at, 0, this.actDur, 0.5);
				lean += 0.22 * k;
				hp += -0.42 * k;
				hr += 0.18 * Math.sin(at * 1.7) * k;
				aL = mixArm(aL, arm(-0.3, 0.2, 0.2), k);
				aR = mixArm(aR, arm(-0.3, 0.2, 0.2), k);
				lookFree = 0;
				break;
			}
			case 'lookUp': {
				// A hand shading its eyes, head back, following something over the trees.
				const k = span(at, 0, this.actDur, 0.4);
				hp += 0.55 * k;
				hy += 0.5 * Math.sin(at * 0.9) * k;
				lean += -0.1 * k;
				lead(ARM_BROW, k);
				show(k);
				lookFree = 0;
				break;
			}
			case 'wave': {
				const k = span(at, 0, this.actDur, 0.25);
				lead(reach(0.06, 0.83, 0.65 + 0.1 * Math.sin(at * 12), [-0.2, -1, 0.4]), k);
				show(k);
				hr += 0.14 * k * ls;
				hop = 0.02 * k * Math.abs(Math.sin(at * 6));
				lookFree = 1;
				break;
			}
			case 'startle': {
				const k = Math.sin(Math.PI * u);
				// (Too quick to turn round for: the hand on the eye's side is the one that flies up.)
				lead(ARM_FLINCH, k);
				if (this.leadR) aL = mixArm(aL, ARM_UP, 0.6 * k);
				else aR = mixArm(aR, ARM_UP, 0.6 * k);
				show(k);
				lean += -0.16 * k;
				hp += 0.18 * k;
				hop = 0.05 * k;
				lookFree = 0;
				break;
			}
			case 'storyKey': {
				// Fast keys, then the hand high over the last one, a held breath, and down.
				const s = sim.story.s;
				const up = span(s, 0.8, S.key, 0.18);
				const hit = bump(s, S.key + 0.06, 0.06);
				keys(1, tapAt(0) * (1 - up), tapAt(1) * (1 - up));
				lead(ARM_OVER, up);
				lean += -0.05 * up + 0.08 * hit;
				hp += -0.3 + 0.36 * up - 0.2 * hit;
				hy += scr * up;
				hop = -0.016 * hit;
				this.struck = Math.max(this.struck, hit);
				lookFree = 0;
				break;
			}
			case 'toFox': {
				const fx = sim.fox.mover;
				const k = smooth(0, 0.4, at);
				keys(1 - 0.6 * k, 0, 0);
				hy += turnTo(m.h, headingOf(fx.x - m.x, fx.z - m.z)) * 0.8 * k;
				twist += clamp(turnTo(m.h, headingOf(fx.x - m.x, fx.z - m.z)), -1, 1) * 0.22 * k;
				hp += -0.12 * k;
				hr += 0.12 * k;
				lookFree = 0;
				break;
			}
			case 'watch': {
				const d = PLACES.door;
				hy += clamp(turnTo(m.h, headingOf(d[0] - m.x, d[2] - m.z)), -1.3, 1.3) * 0.85;
				hp += 0.14;
				aL = mixArm(aL, arm(0.3, 0.12, 0.7), 1);
				aR = mixArm(aR, arm(0.3, 0.12, 0.7), 1);
				lookFree = 0;
				break;
			}
			case 'awe': {
				// The fire catches: it rocks back on its heels, hands coming up.
				const k = smooth(0, 0.5, at);
				lean += -0.14 * k;
				hp += 0.2;
				aL = mixArm(arm(0.3, 0.12, 0.7), ARM_UP, k);
				aR = mixArm(arm(0.3, 0.12, 0.7), ARM_UP, k);
				show(k);
				lookFree = 0;
				break;
			}
			case 'cheer': {
				// Arms up and out, a V, bouncing on its feet.
				const k = smooth(0, 0.3, at);
				show(k);
				const b = Math.abs(Math.sin(at * 7.5)) * (1 - 0.6 * smooth(1.5, 3, at));
				// (Up and out, a V: there is no room for a hand over a head as wide as the shoulders.)
				aL = mixArm(ARM_UP, reach(ARM_V.hand[0], ARM_V.hand[1] + 0.03 * b, ARM_V.hand[2] + 0.04 * Math.sin(at * 9)), k);
				aR = mixArm(ARM_UP, reach(ARM_V.hand[0], ARM_V.hand[1] + 0.03 * b, ARM_V.hand[2] + 0.04 * Math.sin(at * 9 + 1.4)), k);
				lean += -0.08;
				hp += 0.22 - 0.06 * b;
				hr += 0.1 * Math.sin(at * 3.7);
				hop = 0.05 * b * k;
				lookFree = 0;
				break;
			}
			case 'powerDown': {
				// It settles onto its feet with a sigh; the head sinks a little after, and the eyes go low.
				squat = smooth(0.3, 1.5, at);
				const k = smooth(0.9, 2.4, at);
				hp += -0.42 * k + 0.1 * bump(at, 0.5, 0.25);
				hr += 0.08 * k;
				lean += 0.07 * k;
				eyes = 1 - 0.84 * smooth(1.2, 2.5, at) - 0.5 * bump(at, 1.0, 0.07);
				shut = 0.5 * k;
				lookFree = 0;
				break;
			}
			case 'powerUp': {
				// A flicker, the head comes up, a look left and right, and it stands.
				const k = smooth(0.2, 1.1, at);
				squat = 1 - smooth(1.2, 2.2, at);
				hp += -0.42 * (1 - k);
				hy += 0.5 * Math.sin((at - 0.9) * 4.2) * span(at, 0.9, 2.2, 0.3);
				eyes = clamp(0.2 + 0.8 * k + 0.5 * Math.sin(at * 40) * span(at, 0.1, 0.6, 0.1));
				shut = 0.5 * (1 - k);
				aL = arm(0.02, 0.1, 0.1);
				aR = arm(0.02, 0.1, 0.1);
				lookFree = 0;
				break;
			}
			case 'stretch': {
				const k = Math.pow(Math.sin(Math.PI * u), 0.7);
				// (Out and up and a little back, a wide Y. The fault the check plants: straight up, into the head's sides.)
				const high = sim.plant.self ? reach(0.1, 0.9, 0.4) : ARM_Y;
				aL = mixArm(aL, high, k);
				aR = mixArm(aR, high, k);
				show(k);
				lean += -0.12 * k;
				hp += 0.25 * k;
				hop = 0.03 * k;
				lookFree = 0.2;
				break;
			}
			case 'rainLook': {
				// A drop on the dome: it looks up, puts a hand out flat, looks at the hand, and gives a small shrug.
				const upk = span(at, 0.1, 1.5, 0.35);
				const hand = span(at, 0.7, 2.4, 0.3);
				const down = span(at, 1.6, 2.5, 0.3);
				hp += 0.55 * upk - 0.3 * down;
				hy += -0.35 * down * ls;
				lean += -0.07 * upk;
				lead(ARM_PALM, hand);
				show(hand);
				hop = 0.015 * bump(at, 2.35, 0.1);
				lookFree = 0;
				break;
			}
			case 'wipe': {
				// Rain off the face plate: the head down and round to the hand, two passes across.
				const k = span(at, 0, this.actDur, 0.35);
				const pass = 0.5 - 0.5 * Math.cos(at * 7.5);
				hp += -0.42 * k;
				hy += -0.6 * k * ls;
				lean += 0.08 * k;
				// The hand on the plate itself, from its near end toward its middle and back: a place on the head, as the
				// head is now, a hand's thickness off the glass.
				const round = 1.15 - 0.75 * pass;
				const on = xform(headIn, [(HEAD_HALF[0] + 0.085) * Math.cos(round), HEAD_AT[1] - 0.03, ls * (HEAD_HALF[2] + 0.085) * Math.sin(round)]);
				lead(elbowAt(1, [on[0], on[1], ls * on[2]], [0, -1, 0.7]), k);
				show(k);
				lookFree = 0;
				break;
			}
			case 'handOut': {
				// A hand out from under cover, to feel whether it still rains.
				const k = span(at, 0, this.actDur, 0.4);
				lead(reach(0.44, 0.5, 0.34), k);
				show(k);
				lean += 0.08 * k;
				hp += 0.3 * k;
				hy += -0.25 * k * ls;
				lookFree = 0;
				break;
			}
			case 'still': {
				// A quiet spell (`spellPart`): the hands at rest, the head a little down.
				const k = span(at, 0, this.actDur, SPELL.settle);
				hp -= 0.08 * k;
				break;
			}
			case 'crumb': {
				// A crumb held out on its palm for a bird: the hand out before it, slowly, and still; the head turned to it
				// and tipped; down as slowly at the end.
				const k = smooth(0, CRUMB.out, at) * (1 - smooth(this.actDur - CRUMB.lower, this.actDur, at));
				const h = CRUMB.hand;
				lead(reach(h[0], h[1], h[2], CRUMB.pole), k);
				show(k);
				lookAt(xform(body, [h[0], h[1] + 0.3, ls * h[2]]), 0.85 * k);
				hr += CRUMB.tilt * ls * k;
				lookFree = 1 - k;
				break;
			}
			case 'peek': {
				// Woken in the night: the head lifts, the eyes come up half way, a small wave, and down again.
				const k = span(at, 0, this.actDur, 0.4);
				hp += 0.5 * k;
				eyes = 0.2 + 0.55 * k;
				lead(reach(0.2, 0.66, 0.6 + 0.07 * Math.sin(at * 10), [-0.2, -1, 0.4]), span(at, 0.4, 1.6, 0.25));
				show(k);
				lookFree = k;
				break;
			}
		}
		// What it builds (projects.ts): a part in its hands, or an act of the works.
		const works = worksArms(this, a, at, this.actDur);
		if (works) {
			if (works.L) aL = mixArm(aL, works.L, works.k);
			if (works.R) aR = mixArm(aR, works.R, works.k);
			lean += works.lean;
			squat += works.squat;
			if (works.look) {
				lookAt(works.look, 0.85);
				lookFree = 0;
			}
		}
		// A press during a scene: its head turns out to the one pressing, a tilt, eyes up; the scene goes on.
		if (this.inScene && t - sim.scene.poked[1] < 1.8) {
			const k = span(t - sim.scene.poked[1], 0, 1.8, 0.4);
			hy = lerp(hy, cam, 0.65 * k);
			hp += 0.1 * k;
			hr += 0.12 * k;
			eyes = Math.max(eyes, 1 + 0.2 * k);
		}
		// ---- where it looks when its head is its own: the pointer, a thing that caught its eye ----
		const sight = this.gaze ?? (sim.attend > 0.3 ? sim.pointer : null);
		const want = sight ? clamp(lookFree * (this.gaze ? 1 : sim.attend)) : 0;
		if (sight && want > 0) {
			const dx = sight[0] - m.x;
			const dz = sight[2] - m.z;
			const yaw = clamp(turnTo(m.h, headingOf(dx, dz)), -1.35, 1.35);
			const pit = clamp(Math.atan2(sight[1] - 1.1, Math.hypot(dx, dz)), -0.5, 0.6);
			hy = lerp(hy, yaw, want);
			hp = lerp(hp, pit, want * 0.8);
		}
		const sp = this.sp;
		const headPitch = sp.hp.to(hp, dt);
		const eased = [...aL.hand, ...aL.elbow, ...aR.hand, ...aR.elbow].map((x, i) => sp.a[i].to(x, dt));
		// (Reading, its hands over the keys: its arms come there from wherever they were, hand and elbow eased apart, and
		// on the way the forearm cut through its barrel's bulge, the arm then solved clear of it off its places.)
		const arms =
			a === 'read'
				? [eased.slice(0, 6), eased.slice(6)].flatMap((q) => {
						const r = clearOfBarrel({ hand: [q[0], q[1], q[2]], elbow: [q[3], q[4], q[5]] });
						return [...r.hand, ...r.elbow];
					})
				: eased;
		this.eyes = ease(this.eyes, eyes, dt, 0.05);
		this.typing = typing;
		// The line on the screen grows while the hands are on the keys.
		if (a === 'type' || a === 'storyKey') sim.screen.typed = Math.min(1, sim.screen.typed + dt / 2.4);
		// For the ear (SOUND lane), told ahead like the Enter above (the page hears a step late otherwise): a hand
		// that starts to rise for its next key (`typedKey`, as `tapAt`) lands on it at that key's instant, as hard as
		// it rose (`k`: the lift over the key's own `sin²`); the story's held key comes down at `S.key + 0.06` (the
		// `hit` bump above), told 0.1 s ahead. (A line's Enter goes without a hand: `SimEvent.hand`.)
		const lifts = [tapL, tapR];
		for (const hand of [0, 1] as const) {
			const key = typedKey(hand, t);
			if (key && key.id !== this.beatWas[hand]) {
				this.beatWas[hand] = key.id;
				if ((a === 'type' || a === 'storyKey') && lifts[hand] > 0 && key.lift > 0) sim.emit({ kind: 'key', x: m.x, z: m.z, time: key.land, strength: clamp(lifts[hand] / key.lift), ...(key.enter ? {} : { hand }) });
			}
		}
		const ks = sim.story.s + 0.1 - (S.key + 0.06);
		if (a === 'storyKey' && ks >= 0 && ks < dt) sim.emit({ kind: 'key', x: m.x, z: m.z, time: t + 0.1 - ks, strength: 1 });
		this.struck = Math.max(0, this.struck - dt * 3);
		this.key += dt * (0.7 + 4.5 * m.v + 1.8 * typing) * (this.down ? 0.08 : 1);
		// The aerial lags what the head does, and nods on after it has stopped.
		// A flash: it ducks.
		const flash = bump(t - sim.flashAt, 0.12, 0.12);
		// It leans with the wind too (tipped back is positive, and to the right): the wind where it stands, which comes
		// in fronts, as the grass round it shows (`Sim.windOn`). The aerial bobs on in a gust, and the body leans into one.
		const hh = m.h + sp.hy.x;
		const wind = sim.windOn(m.x, m.z);
		const W = wind.dir;
		const wf = (W[0] * Math.cos(hh) - W[1] * Math.sin(hh)) * wind.gust;
		const wr = (W[0] * Math.sin(hh) + W[1] * Math.cos(hh)) * wind.gust;
		const aer0 = sp.aer0.to(clamp(this.acc * 0.22 - (headPitch - this.prevHp) * 9, -0.7, 0.7) - 0.55 * wf + 0.06 * wind.gust * Math.sin(t * 7.5) + (this.down ? 0.5 : 0) + 0.3 * flash, dt);
		const aer1 = sp.aer1.to(clamp(m.omega * 0.12 - this.roll * 0.8, -0.6, 0.6) + 0.55 * wr + 0.04 * wind.gust * Math.sin(t * 13), dt);
		if (!this.down) lean -= 0.08 * wf;
		this.prevHp = headPitch;
		this.kettleTilt = ease(this.kettleTilt, tilt, dt, 0.22);
		this.pouring = pour;
		return this.giveWay({
			x: m.x,
			z: m.z,
			h: m.h,
			ground: this.footing.update(this.stepper.feet, dt) as [number, number],
			feet: this.stepper.feet,
			sway: this.sway,
			bob: this.bob + sp.hop.to(hop, dt) + 0.004 * Math.sin(calmT * 1.9) * idle,
			squat: sp.squat.to(squat + 0.25 * flash * (this.down ? 0 : 1), dt),
			lean: sp.lean.to(lean, dt),
			roll: this.roll,
			twist: sp.twist.to(twist, dt),
			headYaw: sp.hy.to(hy, dt),
			headPitch,
			headRoll: sp.hr.to(hr - this.roll * 0.6, dt),
			armL: this.was[0],
			armR: this.was[1],
			blink: Math.max(this.blink, shut),
			aerial: [aer0, aer1],
			key: this.key,
		}, dt, [{ hand: [arms[0], arms[1], arms[2]], elbow: [arms[3], arms[4], arms[5]] }, { hand: [arms[6], arms[7], arms[8]], elbow: [arms[9], arms[10], arms[11]] }], [tapL, tapR]);
	}
	/** Its elbows, forearms and hands as of its last pose, as balls. */
	limbs: Ball[] = [];
	/**
	 * Its arms as its act asked for them in its last pose (left, right; in the world, its body where its lean was let
	 * go to): where `limbs` would have them had nothing given way. hero-reach-check holds the drawn hands to them.
	 */
	asked: Reach[] = [];
	/** Its barrel where its lean and sway have it, as balls. */
	barrel: Ball[] = [];
	/** Its wind-up key as of its last pose, as a ball (`KEY_BALL`). */
	keyBall: Ball = { p: [0, 0, 0], r: 0 };
	/** Its shoes and legs as drawn this step (hull.ts `boneBalls`; set by the Sim once it is posed). */
	shoes: Ball[] = [];
	private readonly lean = new Give([0.0005, 0.002], 0.05);
	private readonly arms = [new Give([0.001, 0.001, 0.001, 0.001], 0.04), new Give([0.001, 0.001, 0.001, 0.001], 0.04)];
	/** How far each hand is carried up before its chest, 0 to 1 (no room for it at its side). */
	private readonly carry = [0, 0];
	/** For how long each hand has hung off its pose (seconds), and whether it is being brought back to it (`ARM_LIFT_OFF`). */
	private readonly hungFor = [0, 0];
	private readonly lifting = [false, false];
	/** The two arms' solvers, for the check's trace. */
	get armGives(): readonly Give[] {
		return this.arms;
	}
	/** Whether its hands are at the fox's held-out paw (scene `thorn`), or letting it go. */
	private get tending(): boolean {
		return this.act === 'pawTake' || this.act === 'thornPull' || this.act === 'bandageWrap' || this.act === 'pawLet';
	}
	/**
	 * Its body and its arms meet things (body.ts `Give`). Leaning to its work, its barrel stops at the edge of what
	 * it leans over; an arm that would be in a solid, in the fox or in its own barrel lifts or folds out of it, by
	 * whichever joints do it with the least bending, and goes back when there is room again: so a hand comes up off
	 * the keys before it is drawn back over the desk's edge. (Not the stove or the machine: it reaches into those.)
	 */
	private giveWay(pose: RobotPose, dt: number, want: readonly [Reach, Reach], taps: readonly [number, number]): RobotPose {
		const m = this.mover;
		const f = this.sim.fox;
		// (The first pose is made before there is a fox.)
		const alone = !f || this.sim.plant.tail;
		const near = alone ? [] : this.sim.bodySolids.filter((s) => solidDist(s, m.x, m.z) < 0.75);
		const shift = (Math.hypot(m.vx, m.vz) + Math.abs(m.omega) * 0.6) * dt + 0.02;
		if (!alone) {
			const walls: Around = { solids: near.filter((s) => s.h > 0.3), balls: [], posts: [] };
			const b = this.lean.fit(
				[pose.lean, pose.sway],
				[-0.4, -0.06],
				[0.4, 0.06],
				(a) => {
					const body = robotBody({ ...pose, lean: a[0], sway: a[1] });
					return [xform(body, [0, 0.22, 0]), xform(body, [0, 0.36, 0])];
				},
				(p, _j, slack) => pushOut(p, BARREL_R + 0.005 + slack, walls, null),
				walls.solids.length > 0,
				shift,
			);
			if (b) [pose.lean, pose.sway] = b;
		}
		const body = robotBody(pose);
		// (Its head in its body's frame: what an arm is kept out of, with the barrel.)
		const headIn = robotHead(pose, IDENT);
		const fox = !alone && Math.hypot(f.mover.x - m.x, f.mover.z - m.z) < 1.9;
		const around: Around = {
			// (What it builds too, but at a beat of the works, whose hands are on it: turning away after one, a hand
			// blending out of it is not swept through the post, projects.ts.)
			solids: near.filter((s) => armGivesTo(s) || (s.name.startsWith('works') && !(this.act in WORKS_ACTS) && !this.sim.works.busy)),
			// (The fox as it was a step ago: taken a little big, for where it has got to since.)
			balls: fox ? f.balls.map((b) => ({ p: b.p, r: b.r + 0.02 })).concat(f.tailBalls) : [],
			posts: [],
		};
		// (A hand laid on the fox in a scene (`Sim.touch`) is not pushed off the parts it rests on: the rest of the arm is.)
		const touch = fox ? this.sim.touch : null;
		const resting = touch ? new Set(touch.on.map((n) => FOX_BALL.indexOf(n))) : null;
		const onFox: Around = resting ? { ...around, balls: f.balls.filter((_, k) => !resting.has(k)).map((b) => ({ p: b.p, r: b.r + 0.02 })).concat(f.tailBalls) } : around;
		// (The laid hand itself lands on the parts it rests on, on the fur and not into it: `HAND_ON` off them, for the
		// fox leans up into it after the arm is solved, a step later.)
		const laid: Around = resting ? { ...onFox, balls: onFox.balls.concat(f.balls.filter((_, k) => resting.has(k)).map((b) => ({ p: b.p, r: b.r + HAND_ON }))) } : around;
		const limbs: Ball[] = [];
		/** The arm solved before this one (the left), in the body's frame: the right is kept out of it. */
		const others: Ball[] = [];
		const unclear = !!this.sim.plant.self;
		/** The hand going to lay itself on the fox in a scene (`ON_FOX`'s acts, from their start: `Sim.touch` is laid partway), 1 its right. */
		const layer = fox && ON_FOX[this.act] && !this.sim.rehearsing ? (this.leadR ? 1 : 0) : -1;
		for (let i = 0; i < 2; i++) {
			const side = i ? 1 : -1;
			const mine = (r: Reach): Reach => (i ? r : { hand: [r.hand[0], r.hand[1], -r.hand[2]], elbow: [r.elbow[0], r.elbow[1], -r.elbow[2]] });
			const solve = (r: Reach) => (unclear ? { reach: elbowAt(side, r.hand, [r.elbow[0] - RB.shoulder[0], r.elbow[1] - RB.shoulder[1], r.elbow[2] - side * RB.shoulder[2]]), moved: 0 } : armClear(side, r, headIn, others));
			// (A key's tap is quick and small: it is added after the springs, which would swallow it, and before the arm
			// is put clear of itself, as a place: a hand dropped onto the key, not a wrist curled into the barrel.)
			const w = want[i];
			let asked = mine(taps[i] ? { hand: [w.hand[0] + 0.012 * taps[i], w.hand[1] - 0.045 * taps[i], w.hand[2]], elbow: w.elbow } : w);
			if (i && this.sim.plant.reach) {
				const k = Math.max(0, 1 - PLANT_REACH / (Math.hypot(asked.hand[0], asked.hand[2]) || 1));
				asked = { hand: [asked.hand[0] * k, asked.hand[1], asked.hand[2] * k], elbow: asked.elbow };
			}
			this.asked[i] = { hand: xform(body, asked.hand), elbow: xform(body, asked.elbow) };
			let posed = solve(asked);
			if (!alone) {
				// An arm hanging at its side needs the width of a hand between its barrel and whatever it passes. Where
				// there is not that (walking in along the desk's front), it carries the hand up before its chest, clear of
				// the desk's top, from a step or two before the pinch: nobody trails a hand along a table's edge.
				const el = xform(body, posed.reach.elbow);
				const hd = xform(body, posed.reach.hand);
				const hang: V3[] = [el, [(el[0] + hd[0]) / 2, (el[1] + hd[1]) / 2, (el[2] + hd[2]) / 2], hd];
				// (Nor lets a fox pressed in against its side push its hand into its barrel: that hand comes up too.)
				const pinched = (dx: number, dz: number) =>
					hang.some((p, j) => {
						const q: V3 = [p[0] + dx, p[1], p[2] + dz];
						return around.solids.some((s) => s.h > 0.3 && solidDist3(s, q) < ARM_RS[j] + 0.035) || (touch?.hand === i ? onFox : around).balls.some((b) => Math.hypot(b.p[0] - q[0], b.p[1] - q[1], b.p[2] - q[2]) < ARM_RS[j] + b.r + 0.035);
					});
				const turned = (a: number) => hang.some((p, j) => {
					const rx = p[0] - m.x;
					const rz = p[2] - m.z;
					const q: V3 = [m.x + rx * Math.cos(a) + rz * Math.sin(a), p[1], m.z - rx * Math.sin(a) + rz * Math.cos(a)];
					return around.solids.some((s) => s.h > 0.3 && solidDist3(s, q) < ARM_RS[j] + 0.035);
				});
				// (Not its hands at the fox's held-out paw: they are meant to be there, before the fox's chest; nor the hand
				// laying itself on the fox (`layer`): it is meant to go to it, round what is in the way by its act's own way
				// (greet's pat over the head, `PAT_ARC`), and carried it was held up before the chest off the fox's back all
				// through comfort, and off the head in the pat's ways in and out; nor that hand while it turns to it,
				// `laysNext`. Nor a hand
				// asked higher than it carries one (`CARRY`): the carry is a lift, and up in a cheer's V as it turns round by
				// the desk the hand was pulled down to its chest, half a metre off.)
				const pinch = !this.tending && layer !== i && this.laysNext !== i && w.hand[1] < CARRY.hand[1] && (pinched(0, 0) || pinched(m.vx * 0.4, m.vz * 0.4) || (Math.abs(m.omega) > 0.2 && turned(m.omega * 0.35)));
				this.carry[i] = ease(this.carry[i], pinch ? 1 : 0, dt, pinch ? 0.07 : 0.3);
				if (this.carry[i] > 0.005) posed = solve(mine(mixArm(want[i], CARRY, smooth(0, 1, this.carry[i]))));
			}
			this.cleared[i] = posed.moved;
			// (The angles are followed from step to step, so that one pose is not written two ways in two steps.)
			const arm = armAngles(side, posed.reach, this.was[i]);
			// (So followed, the twist can wind on by whole turns over a long run, out past `Give.fit`'s limits, which then
			// hold the arm somewhere else: it is brought back to within a half turn of none. The arm is the same.)
			arm.twist -= 2 * Math.PI * Math.round(arm.twist / (2 * Math.PI));
			this.was[i] = { ...arm };
			// (All four angles are solved together: three eased back toward the pose under a fourth that has already gone
			// somewhere else make another arm, which may swing its forearm through the barrel in a step.)
			// (Its elbow, its forearm's middle and its hand, by `ARM_RS`: what is kept out of the world, the fox's balls and
			// itself. Then, the same many every step for the solver, its pieces as drawn short of the hand (`armKept`): the
			// arm laying its hand on the fox keeps them out of the fox as drawn, `Sim.hull`, so that a forearm or an upper arm
			// brought in over the head to the crown does not go through it; the hand lies on the coat, `onFur`.)
			const kept = armKept();
			const laying = layer === i;
			const at = (a: readonly number[]): V3[] => {
				const r = robotArm(body, side, { pitch: a[0], spread: a[1], bend: a[2], twist: a[3] });
				const el: V3 = [r.fore[12], r.fore[13], r.fore[14]];
				const pts: V3[] = [el, [(el[0] + r.hand[0]) / 2, (el[1] + r.hand[1]) / 2, (el[2] + r.hand[2]) / 2], r.hand];
				// (Not laying a hand, each is at the elbow: nothing to the solver, whose step is held to how far its points go.)
				for (const [bone, x, y, z] of kept) pts.push(laying ? xform(bone ? r.fore : r.upper, [x, y, z * side]) : el);
				return pts;
			};
			// (The pose as the solver is to go to it: written the way nearest the angles it has, the same arm (`armNear`), so
			// it eases to it the short way (`armToward`). Its own twist kept within a half turn of none, by whole turns, the
			// same arm, so it does not wind on out past `Give.fit`'s limits over a long run.)
			const had = this.arms[i].ang;
			if (had) had[3] -= 2 * Math.PI * Math.round(had[3] / (2 * Math.PI));
			const start = had ? armNear([arm.pitch, arm.spread, arm.bend, arm.twist], had) : [arm.pitch, arm.spread, arm.bend, arm.twist];
			if (!alone) {
				// Out of the world and the fox, and not into itself on the way: the body's own parts push too.
				const out = (p: V3, j: number, slack: number): V3 | null => {
					if (j >= 3) {
						if (!laying) return null;
						const v = this.sim.hull.room(WHO_HULL.fox, p[0], p[1], p[2], kept[j - 3][4] + kept[j - 3][5] + slack, ARM_WAY);
						return v < 0 ? [-ARM_WAY[0] * v, -ARM_WAY[1] * v, -ARM_WAY[2] * v] : null;
					}
					const w = pushOut(p, ARM_RS[j] + slack, j === 2 && touch?.hand === i ? laid : around, null);
					if (unclear) return w;
					const q: V3 = w ? [p[0] + w[0], p[1] + w[1], p[2] + w[2]] : p;
					const own = selfPush(toLocal(body, q), ARM_RS[j] + slack, headIn, others);
					if (!own) return w;
					const o: V3 = [body[0] * own[0] + body[4] * own[1] + body[8] * own[2], body[1] * own[0] + body[5] * own[1] + body[9] * own[2], body[2] * own[0] + body[6] * own[1] + body[10] * own[2]];
					return w ? [w[0] + o[0], w[1] + o[1], w[2] + o[2]] : o;
				};
				const give = this.arms[i];
				// At the thorn's paw (`LEADS`), an arm the solver leaves hanging off its pose, clear of everything, for
				// `ARM_LIFT_AFTER`: it eases back by its angles, and their way may run up into its barrel's shoulder, whose push
				// then holds it under it (both hands 0.2 m low for good once the bow had come). So it is led back by its places:
				// each step the solver goes toward a place `ARM_LIFT_AHEAD` along the way to the pose, the elbow swung round the
				// barrel where the way runs into it (`armClear`), clear of the world and of itself (`Give.take`), and gives way as
				// ever on its way there; till it is near the pose, or no such place is clear.
				const lead = ((): number[] | null => {
					if (unclear || !give.ang || !(this.act in LEADS)) {
						this.hungFor[i] = 0;
						this.lifting[i] = false;
						return null;
					}
					const g = give.ang;
					const had = robotArm(IDENT, side, { pitch: g[0], spread: g[1], bend: g[2], twist: g[3] });
					const got: Reach = { hand: had.hand, elbow: [had.fore[12], had.fore[13], had.fore[14]] };
					const to = posed.reach;
					const off = Math.hypot(got.hand[0] - to.hand[0], got.hand[1] - to.hand[1], got.hand[2] - to.hand[2]);
					this.hungFor[i] = off > ARM_LIFT_OFF ? this.hungFor[i] + dt : 0;
					const was = this.lifting[i];
					this.lifting[i] = false;
					if (!(was ? off > ARM_LIFT_OFF / 2 : this.hungFor[i] >= ARM_LIFT_AFTER) || armRoom(side, got, headIn, others) < -0.002) return null;
					const k = Math.min(1, ARM_LIFT_AHEAD / off);
					for (const by of [k, k / 2]) {
						const c = armClear(side, mixArm(got, to, by), headIn, others).reach;
						const step = Math.max(Math.hypot(c.hand[0] - got.hand[0], c.hand[1] - got.hand[1], c.hand[2] - got.hand[2]), Math.hypot(c.elbow[0] - got.elbow[0], c.elbow[1] - got.elbow[1], c.elbow[2] - got.elbow[2]));
						if (Math.hypot(c.hand[0] - to.hand[0], c.hand[1] - to.hand[1], c.hand[2] - to.hand[2]) > off - 0.001 || step > ARM_BACK_STEP || armRoom(side, c, headIn, others) < 0) continue;
						const ca = armAngles(side, c, arm);
						const ang = [ca.pitch, ca.spread, ca.bend, ca.twist];
						if (at(ang).some((p, j) => out(p, j, 0))) continue;
						this.lifting[i] = true;
						return ang;
					}
					return null;
				})();
				if (lead) give.take(lead, 2);
				const a = give.fit(start, [-1.2, -0.2, 0, -20], [2.8, 1.6, 2.6, 20], at, out, around.solids.length > 0 || fox, shift, [], ARM_TOWARD[i]);
				if (a) {
					arm.pitch = a[0];
					arm.spread = a[1];
					arm.bend = a[2];
					arm.twist = a[3];
					// What the world gave way by is eased back to the pose by its angles, and the world's pushes are
					// felt by them: either may take the arm through its own barrel or head (a hand pushed up over the
					// shoulder drops in behind it, between the barrel's top and the head, where neither push gets it
					// out). So last of all, by its places: an arm in itself is put back toward the pose, which is clear
					// of itself, by as little as frees it, and the solver goes on from there.
					if (!unclear) {
						const own = robotArm(IDENT, side, arm);
						const got: Reach = { hand: own.hand, elbow: [own.fore[12], own.fore[13], own.fore[14]] };
						if (armRoom(side, got, headIn, others) < -0.002) {
							// (A way out found by swinging the elbow round the line to the hand (body.ts `armSwivel`) is taken
							// only where it is near (`ARM_BACK_STEP`): further, it would throw the forearm across in a step,
							// and the arm is put back toward the pose without it.)
							const far = (c: Reach) => Math.max(Math.hypot(c.hand[0] - got.hand[0], c.hand[1] - got.hand[1], c.hand[2] - got.hand[2]), Math.hypot(c.elbow[0] - got.elbow[0], c.elbow[1] - got.elbow[1], c.elbow[2] - got.elbow[2]));
							let back = posed.reach;
							find: for (const swivel of [true, false])
								for (const k of [0, 0.25, 0.5, 0.75]) {
									const c = armClear(side, mixArm(got, posed.reach, k), headIn, others, swivel).reach;
									if (armRoom(side, c, headIn, others) >= -0.002 && (!swivel || far(c) < ARM_BACK_STEP)) {
										back = c;
										break find;
									}
								}
							const c = armAngles(side, back, arm);
							arm.pitch = c.pitch;
							arm.spread = c.spread;
							arm.bend = c.bend;
							arm.twist = c.twist;
							give.ang = [c.pitch, c.spread, c.bend, c.twist];
							give.pts = at(give.ang);
						}
					}
				}
			}
			if (i) pose.armR = arm;
			else pose.armL = arm;
			const pts = (!alone && this.arms[i].pts) || at([arm.pitch, arm.spread, arm.bend, arm.twist]);
			for (let j = 0; j < 3; j++) limbs.push({ p: pts[j], r: ARM_RS[j] });
			if (!i) for (let j = 0; j < 3; j++) others.push({ p: toLocal(body, pts[j]), r: ARM_RS[j] });
		}
		this.limbs = limbs;
		// (Its barrel, its head and its ears: what a tail lifted behind a fox is up against when it comes up close.)
		const head = robotHead(pose, body);
		this.keyBall = { p: xform(body, [RB.key[0] + KEY_BALL.along, RB.key[1], RB.key[2]]), r: KEY_BALL.r };
		this.barrel = [
			{ p: xform(body, [0, 0.22, 0]), r: BARREL_R - 0.005 },
			{ p: xform(body, [0, 0.36, 0]), r: BARREL_R - 0.005 },
			{ p: xform(head, [0, 0.24, 0]), r: BARREL_R },
			{ p: xform(head, [0, 0.22, -0.37]), r: 0.07 },
			{ p: xform(head, [0, 0.22, 0.37]), r: 0.07 },
		];
		return pose;
	}
	/** The angles each arm was last posed at (before a key's tap and before the world moved it), for the next step's to follow. */
	private was: [Arm, Arm] = [{ pitch: 0.06, spread: 0.1, bend: 0.3, twist: 0 }, { pitch: 0.06, spread: 0.1, bend: 0.3, twist: 0 }];
	/** How far each hand was moved from the place its pose asked for to be clear of its own body, this step (0: the pose was clear as written). */
	cleared = [0, 0];
	override free(x: number, z: number, h: number): boolean {
		if (!super.free(x, z, h)) return false;
		const f = this.sim.fox;
		if (this.sim.plant.narrow || !f) return true;
		const room = (px: number, pz: number) => this.foxGap(px, pz);
		const will = room(x, z);
		// (Turning where it stands its round barrel sweeps nothing: a fox come up close to be fussed does not pin it. What
		// does sweep, its wind-up key out behind and its hanging arms, is kept out of the fox by which way it turns onto a
		// walk, `turnClear`.)
		const turning = x === this.mover.x && z === this.mover.z;
		if (!(will >= 0.05 || turning || will > room(this.mover.x, this.mover.z) + 1e-5)) return false;
		// (Nor on into a tail that is squeezed against it with nowhere to go: it waits the moment the tail takes to
		// lift out of its way, as the fox itself does not back onto it.)
		if (f.tail.deep > 0.002 && this.mover.blocked < 0.8) {
			const tail = (px: number, pz: number) => f.tailBalls.reduce((least, b) => Math.min(least, Math.hypot(px - b.p[0], pz - b.p[2]) - b.r - BARREL_R), Infinity);
			const t = tail(x, z);
			if (t < 0.02 && t < tail(this.mover.x, this.mover.z) - 1e-5) return false;
		}
		return true;
	}
	/**
	 * Its room from the fox standing at (x, z): its barrel from any part of the fox, wherever the fox's head has got
	 * to; its arms, which hang wider than its barrel, from the fox's trunk (it passes a fox as one passes a dog, with
	 * room for its hands). `free` holds its steps to 0.05 m of it; a scene's place for it is chosen by it.
	 */
	/** Its barrel's room from the fox standing at (x, z), every part of it (`foxGap` without the arms' allowance). */
	private barrelGap(x: number, z: number): number {
		if (this.sim.fox.mover.level !== this.mover.level) return Infinity;
		return this.sim.fox.balls.reduce((least, b) => Math.min(least, Math.hypot(x - b.p[0], z - b.p[2]) - b.r - BARREL_R), Infinity);
	}
	foxGap(x: number, z: number): number {
		if (this.sim.fox.mover.level !== this.mover.level) return Infinity;
		return this.sim.fox.balls.reduce((least, b, i) => Math.min(least, Math.hypot(x - b.p[0], z - b.p[2]) - b.r - (i >= 3 ? ARMS_OUT : BARREL_R)), Infinity);
	}
	/**
	 * Every turn it makes on the spot, to face `to` (`turnTo`), and its turn onto a walk (the end of `windUp`,
	 * `onWalk`). Its wind-up key stands out behind its barrel at the height of a fox's head, and its arms as posed (on
	 * the keys at the desk, hanging, held out) reach past the barrel; a turn on the spot swings them round (`sweepGap`):
	 * so it turns the way whose arc keeps them out of the fox (and the key out of the desk and the rest), the short way
	 * if that does, else the long way round. Where both would hit, it first brings its arms up and in to its chest
	 * (`ARMS_IN`, down again once it has turned); where they still would, it steps back (as it faces, straight back or
	 * as near that as the desk and the rest leave it), the shortest step from which one way clears. Onto a walk, the
	 * plain short way is the walk's own, taken as it sets off. Turning to `pet` the fox it comes round as it steps
	 * (a pet is a beat in a scene, and step then turn took it 2.5 s), and its hands go on from the tuck without a wait.
	 */
	private *turnClear(to: number, onWalk: boolean, pet = false): Run {
		const m = this.mover;
		const sim = this.sim;
		const short = turnTo(m.h, to);
		const ways = [short, short - Math.sign(short) * 2 * Math.PI];
		const near = sim.solids.filter((q) => q.h > 0.3 && solidDist(q, m.x, m.z) < 1.2);
		const arc = (x: number, z: number, turn: number) => {
			let least = Infinity;
			for (let k = 0; k <= 16; k++) least = Math.min(least, this.sweepGap(x, z, m.h + (turn * k) / 16, near));
			return least;
		};
		// (A part already short of room where it stands, a fox's ear at its hand: a way that keeps that room will do.
		// Asked again once its arms are in: they are swept as posed.)
		const clears = (x: number, z: number) => {
			const need = Math.min(SWEEP_ROOM, this.sweepGap(m.x, m.z, m.h, near) - 0.005);
			return ways.find((w) => arc(x, z, w) >= need);
		};
		const sweeps = sim.fox.balls.length > 0 && Math.abs(short) > 1e-3;
		let way = sweeps ? clears(m.x, m.z) : short;
		let tucked = false;
		// (Only a fox in its arms' reach is what brings them in: against the desk or the stove, tucked arms fight it.)
		const foxBy = this.foxGap(m.x, m.z) < FOX_BY;
		if (way === undefined && foxBy) {
			// (From as far up as they are: a turn just made may be bringing them down still.)
			this.armsIn = [sim.time - ARMS_IN.dur * this.tuck(sim.time), Infinity];
			tucked = true;
			yield* this.wait(ARMS_IN.dur);
			way = clears(m.x, m.z);
		}
		if (way === undefined) {
			const fm = sim.fox.mover;
			const away = foxBy ? headingOf(m.x - fm.x, m.z - fm.z) : m.h + Math.PI;
			search: for (const out of [0.1, 0.2, 0.3, 0.4, 0.5])
				for (const dir of [away, away + 0.5, away - 0.5, away + 1, away - 1, m.h + Math.PI]) {
					const [dx, dz] = dirOf(dir);
					const x = m.x + dx * out;
					const z = m.z + dz * out;
					if (!this.free(x, z, m.h) || !this.free(m.x + dx * out * 0.5, m.z + dz * out * 0.5, m.h)) continue;
					way = clears(x, z);
					if (way === undefined) continue;
					// (To pet, it comes round as it steps, as far as the room where it is lets it: from (x, z) the whole turn
					// clears, so by the time it stands there the turn is done, or the rest of it is made there.)
					const need = Math.min(SWEEP_ROOM, this.sweepGap(m.x, m.z, m.h, near) - 0.005);
					const h0 = m.h;
					const w = way;
					const set = sim.time;
					m.sidle([x, z], h0, 0.4);
					while (!m.arrived && m.blocked < 0.6 && sim.time - set < STEP_TURN_MOST) {
						if (pet) {
							let k = 0;
							while (k < 16 && this.sweepGap(m.x, m.z, h0 + (w * (k + 1)) / 16, near) >= need) k++;
							m.face = h0 + (w * k) / 16;
						}
						yield;
					}
					m.halt();
					break search;
				}
		}
		// (Onto a walk, the short way it takes as it sets off; the long way round, or its arms in, it turns where it
		// stands first.)
		const long = way !== undefined && way !== short;
		if (onWalk && !long && !tucked) return;
		m.turn(to, long ? Math.sign(way as number) : 0);
		while (m.face !== null && m.blocked < 0.6) yield;
		m.halt();
		if (!tucked) return;
		// (Its arms down again, and its hands back on them, before what follows asks them anywhere: an act begun on arms
		// still coming out of the tuck has its hands off its places that while. The arm solver eases by places, so the hands
		// lag the tuck going down: it waits on them, not on a while. Not to `pet`: the pet starts from them.)
		this.armsIn = [this.armsIn[0], sim.time];
		if (pet) return;
		yield* this.wait(ARMS_IN.down);
		yield* this.until(() => this.handsSettled(ARMS_IN.settle), ARMS_IN.most);
	}
	/**
	 * The room of what a turn on the spot sweeps round, were it at (x, z) heading `h`, each part as it is posed now
	 * carried round its middle with it: its wind-up key (`keyBall`) and its arms (`limbs`) from the fox's head and body
	 * (not its tail: that gives way, body.ts `Give`) and from `solids`. (Its arms are solved round the solids as they
	 * go, `giveWay`, but an arm turned into the desk is held off it a long way from its pose, fighting it.)
	 */
	sweepGap(x: number, z: number, h: number, solids: readonly Solid[]): number {
		const f = this.sim.fox;
		const m = this.mover;
		const c = Math.cos(h - m.h);
		const sn = Math.sin(h - m.h);
		const at = (p: V3): V3 => [x + (p[0] - m.x) * c + (p[2] - m.z) * sn, p[1], z - (p[0] - m.x) * sn + (p[2] - m.z) * c];
		const fox = f.mover.level === m.level ? f.balls : [];
		const fromFox = (p: V3, r: number) => fox.reduce((least, b) => Math.min(least, Math.hypot(p[0] - b.p[0], p[1] - b.p[1], p[2] - b.p[2]) - b.r - r), Infinity);
		const k = at(this.keyBall.p);
		let room = solids.reduce((least, q) => Math.min(least, solidDist3(q, k) - KEY_BALL.r), fromFox(k, KEY_BALL.r));
		for (const b of this.limbs) {
			const p = at(b.p);
			room = solids.reduce((least, q) => Math.min(least, solidDist3(q, p) - b.r), Math.min(room, fromFox(p, b.r)));
		}
		return room;
	}
	override planDiscs(): Disc[] {
		const d = super.planDiscs();
		const f = this.sim.fox;
		// (The fox's head is out ahead of its circle, or laid to one side: that is gone round as well.)
		if (f && f.balls.length && !this.sim.plant.narrow && f.mover.level === this.mover.level) d.push({ x: f.balls[1].p[0], z: f.balls[1].p[2], r: this.cfg.r + 0.25 });
		return d;
	}
}

// ---------------------------------------------------------------- the fox

/** An arm carried: the hand up before the chest, clear of a desk's top (its pitch, spread and bend). */
const CARRY = arm(0.85, 0.4, 1.25);

/** The room a fox's spine keeps from things as it goes (its body sways a hand's breadth as it walks), and as it turns on the spot or steps with care. */
const BODY_GAP = 0.07;
const TURN_GAP = 0.03;
/** The room a search for its steps keeps: the turning gap and what its quick measure of room may be out by. */
const SEARCH_GAP = TURN_GAP + 0.03;
/** How far from its middle the robot's hanging hands reach as it walks. */
const ARMS_OUT = 0.47;
/**
 * The robot's wind-up key as a ball round it, in its body's frame from the key's place (rig.ts `RB.key`, drawn in
 * actors.ts): `along` its shaft, out from the barrel; `r`, its wings' reach as they turn about it.
 */
const KEY_BALL = { along: -0.17, r: 0.14 } as const;
/** The room what the robot's turn onto a walk sweeps keeps (`Robot.turnClear`). */
const SWEEP_ROOM = 0.03;
/** The longest a step back with its turn in it (`Robot.turnClear`) may take before the rest of the turn is made where it stands. */
const STEP_TURN_MOST = 3;
/** Where a pet's stance search starts: the fox's head this far from the robot's middle (`Robot.petStance`). */
const PET_REACH = 0.5;
/** The places on the fox's head a pet's hand goes (`Robot.petStance`): [along toward its nose, aside toward the robot], as the act's strokes and scratch. */
const PET_MARKS = [[0.05, 0], [-0.035, 0], [-0.12, 0], [-0.05, 0.06]] as const;
/** How much further than its balls the fox is drawn (hull.ts's head and ear capsules), for the arm's room from it. */
const PET_HULL = 0.018;
/** The room a pet's stance keeps its hanging arms and key from the fox and the world (`Robot.petStance`). */
const PET_ROOM = 0.01;
/** A fox this near (`foxGap`) is what a turn on the spot sweeps its arms through (`Robot.turnClear`). */
const FOX_BY = 0.3;
/** The thick of a tail held straight out behind: how far behind its middle, and its radius there. */
const TAIL_SWEEP: [number, number][] = [
	[0.47, 0.1],
	[0.64, 0.09],
];
/** A tail held up, a brush over its back: its swing at the root and the two joints, and their lifts. */
const TAIL_UP = [0, 0, 0, 1.35, 0.2, 0.2];
/** Breaths a second asleep: slow and deep (awake it breathes quicker, quicker still after a run). */
const SLEEP_BREATH = 0.28;
/**
 * The fox's outing up the machine (`Fox.roofOuting`): no sooner than `every` seconds after the last set out (days
 * apart: it is rare), at a free moment within `near` metres of its first jump with `need` seconds left before the
 * fire story's gathering, `odds` of the time then. The gathering calls it down from wherever it is up there (the story
 * starts once both are at their marks, `STORY_AT` at the soonest). On a morning with less than `cloud` over the sun
 * (cloud, or fog lying), it suns itself at the roof's edge, up to `sun` seconds.
 */
const ROOF = { every: 300, near: 3, need: 26, odds: 0.35, cloud: 0.3, sun: 9 } as const;
/** The ways a tail may lie out from its root: straight behind, or swung round to a side so far. */
/**
 * The nose's place among the head fit's points (`headMesh`'s: the head's mesh's foremost place, its muzzle's tip,
 * first): what scripts/hero-collide-check.ts holds to no pop and no shake as the nose.
 */
export const HEAD_FIT_NOSE = 0;
/** The head's mesh's furthest places each way (hull.ts `boneSupport`), its foremost first (`HEAD_FIT_NOSE`). */
const headSupport = (() => {
	let s: Float64Array | null = null;
	return (): Float64Array => {
		if (s) return s;
		const at = boneSupport(ABONE.foxHead);
		let f = 0;
		for (let i = 3; i < at.length; i += 3) if (at[i] > at[f]) f = i;
		const o = Array.from(at);
		const nose = o.splice(f, 3);
		s = Float64Array.from([...nose, ...o]);
		return s;
	};
})();
/** How far from the neck's base the head's mesh may reach, its ears' tips the furthest (`Fox.fitTail`'s box of solids). */
const HEAD_REACH = FX.neck + 0.035 + 0.45;
/** How near the ground (m, past `HEAD_SKIN`) the head as posed may come before its fit keeps it out of the ground. */
const HEAD_GROUND_NEAR = 0.05;
/** How far off a solid or the floor the head's mesh's places are kept (its fit's balls are points on the mesh). */
const HEAD_SKIN = 0.003;
/**
 * The head as drawn, for its frame (rig.ts `foxHead`'s `head`), its jaw's opening and its ears' angles: the places on
 * the head's, the jaw's and each ear's mesh furthest out each way (hull.ts `boneSupport`: however a bone is turned,
 * its furthest out any way is one of them, to a few millimetres), the jaw and the ears posed on the head as rig.ts
 * `foxBones` poses them. What its solver keeps out of things (`Fox.fitTail`): a face of a solid, the ground or a
 * place's top meets the mesh at one of them first. `k` (1) scales them about each bone's root (`Sim.plant.blind`).
 */
function headMesh(head: M4, jaw: number, earL: readonly [number, number], earR: readonly [number, number], k: number): V3[] {
	const out: V3[] = [];
	const put = (s: Float64Array, m: M4) => {
		for (let i = 0; i < s.length; i += 3) {
			const [x, y, z] = [s[i] * k, s[i + 1] * k, s[i + 2] * k];
			out.push([m[0] * x + m[4] * y + m[8] * z + m[12], m[1] * x + m[5] * y + m[9] * z + m[13], m[2] * x + m[6] * y + m[10] * z + m[14]]);
		}
	};
	put(headSupport(), head);
	put(boneSupport(ABONE.foxJaw), chain(head, translate(FX.jaw[0], FX.jaw[1], FX.jaw[2]), rotZ(-0.75 * jaw)));
	for (const [ear, side, bone] of [[earL, -1, ABONE.foxEarL], [earR, 1, ABONE.foxEarR]] as const)
		put(boneSupport(bone), chain(head, translate(FX.ear[0], FX.ear[1], side * FX.ear[2]), rotY(-side * ear[0]), rotZ(0.9 * ear[1]), rotX(side * 0.25 * ear[1])));
	return out;
}
/** Where each bone's places start among `headMesh`'s and where the last ends: the head's, the jaw's, each ear's. */
const headBones = (() => {
	let b: number[] | null = null;
	return (): readonly number[] => {
		if (b) return b;
		b = [0];
		for (const n of [headSupport().length, boneSupport(ABONE.foxJaw).length, boneSupport(ABONE.foxEarL).length, boneSupport(ABONE.foxEarR).length]) b.push(b[b.length - 1] + n / 3);
		return b;
	};
})();
/** The most a head place's ball may be (its skin and a `Give`'s slack, 0.008 at most) for `headSure` to answer for it. */
const HEAD_SURE = 0.02;
/**
 * Which of `pts` (`headMesh`'s, 1 each) a ball of up to `HEAD_SURE` at surely touches nothing of
 * the head fit's world: each bone's places in one ball round them, clear of every box of `among` and every plate
 * (Hull `ballClear`), above the ground under it (`floorUnder` of that ball holds each smaller ball inside it), and
 * off `others`' balls and posts. So a bone in the open costs a ball, not its dozens of places; a place marked is
 * one the full test would find clear (what the fit's `out` skips).
 */
function headSure(pts: readonly V3[], hull: Hull, among: readonly Solid[], others: Around): Uint8Array {
	const b = headBones();
	const sure = new Uint8Array(pts.length);
	for (let k = 0; k + 1 < b.length; k++) {
		const n = b[k + 1] - b[k];
		const c: V3 = [0, 0, 0];
		for (let i = b[k]; i < b[k + 1]; i++) for (let a = 0; a < 3; a++) c[a] += pts[i][a] / n;
		let r2 = 0;
		for (let i = b[k]; i < b[k + 1]; i++) {
			const [x, y, z] = [pts[i][0] - c[0], pts[i][1] - c[1], pts[i][2] - c[2]];
			r2 = Math.max(r2, x * x + y * y + z * z);
		}
		const r = Math.sqrt(r2) + HEAD_SURE;
		if (!hull.ballClear(c, r, among) || c[1] < floorUnder(c[0], c[2], r)) continue;
		const sq = (x: number, y: number, z: number, d: number) => x * x + y * y + z * z < d * d;
		if (others.balls.some((o) => sq(c[0] - o.p[0], c[1] - o.p[1], c[2] - o.p[2], o.r + r))) continue;
		if (others.posts.some((o) => c[1] - r < o.top && sq(c[0] - o.x, 0, c[2] - o.z, o.r + r))) continue;
		sure.fill(1, b[k], b[k + 1]);
	}
	return sure;
}
const TAIL_WAYS = [0, 1.25, -1.25, 1.8, -1.8];
/** A lying tail, as places down it from its root and the room each needs. */
const TAIL_LIE: [number, number][] = [
	[0.16, 0.11],
	[0.34, 0.12],
	[0.52, 0.09],
	[0.64, 0.05],
];
/**
 * The room a tail lying out behind a fox at (x, z) facing `h` has, swung so far round at its root from straight
 * behind (`TAIL_LIE`'s places down it, each with the room it needs): the least, over those places, of how far the
 * nearest solid is (`dist`) and how far the robot at `rm` is less its `reach` (its barrel and a hand's breadth, as the tail is fitted; its arms out, as a place is chosen), less that room. Below 0,
 * it would lie in something.
 */
function lieRoom(x: number, z: number, h: number, swing: number, dist: (x: number, z: number) => number, rm: { x: number; z: number }, reach: number, lie: readonly (readonly [number, number])[] = TAIL_LIE): number {
	const bx = x - Math.cos(h) * 0.29;
	const bz = z + Math.sin(h) * 0.29;
	const c = -Math.cos(h + swing);
	const s = Math.sin(h + swing);
	let room = Infinity;
	for (const [d, r] of lie) {
		const px = bx + c * d;
		const pz = bz + s * d;
		room = Math.min(room, dist(px, pz) - r, Math.hypot(px - rm.x, pz - rm.z) - reach - r);
	}
	return room;
}
/**
 * A fox's neck and head as they reach out before it standing: places ahead of its middle and the room each needs (its
 * drawn balls there, rig.ts `foxBones`, hull.ts); and how high over the ground they are at the least, nosing at
 * something (what is lower, a lump or the burrow's bank, they go over).
 */
const HEAD_LIE: [number, number][] = [
	[0.32, 0.12],
	[0.47, 0.13],
	[0.57, 0.05],
];
const HEAD_LOW = 0.25;
/** The room the neck and head of a fox at (x, z) facing `h` have before it (`HEAD_LIE`), from the nearest solid (`dist`): below 0, they would be in something. */
function headRoom(x: number, z: number, h: number, dist: (x: number, z: number) => number): number {
	let room = Infinity;
	for (const [d, r] of HEAD_LIE) room = Math.min(room, dist(x + Math.cos(h) * d, z - Math.sin(h) * d) - r);
	return room;
}
type Posture = 'stand' | 'sit' | 'lie' | 'curl';
const ORDER: Posture[] = ['stand', 'sit', 'lie', 'curl'];
/** Where the paws rest in each posture: [forward, right] of the middle; left fore, right fore, left hind, right hind. */
const HOMES: Record<Posture, P2[]> = {
	stand: FX.feet as P2[],
	sit: [[0.17, -0.06], [0.17, 0.06], [-0.07, -0.1], [-0.07, 0.1]],
	lie: [[0.36, -0.065], [0.36, 0.065], [-0.05, -0.13], [-0.05, 0.13]],
	curl: [[0.2, -0.1], [0.24, 0.04], [-0.02, -0.12], [-0.06, 0.1]],
};
/**
 * The most the ground under the fox's paws may differ, in any one posture, where it is put or lies down (metres). Grass
 * slopes 3 cm at most over its length; a paw down off a slab's edge is 6 to 9 cm below the rest, and the leg that
 * reached down to it lying is short of it sat up.
 */
const PAWS_LEVEL = 0.04;
/** How far a planted paw's sole may be lifted off where it was put down, its leg at full stretch, before it is put down again (metres). */
const PAW_SHORT = 0.002;
/**
 * How uneven the ground under its paws is at a pose: the most, in any posture (`HOMES`), between its highest paw and its
 * lowest; or, past `stop`, the first spread found over it (the place searches ask only whether it is over `PAWS_LEVEL`).
 */
function pawsSpread(x: number, z: number, h: number, level: Level = 0, stop = Infinity): number {
	let most = 0;
	for (const homes of Object.values(HOMES)) {
		let lo = Infinity;
		let hi = -Infinity;
		for (const [fwd, side] of homes) {
			const [px, pz] = placeOf({ x, z, h, vx: 0, vz: 0, omega: 0 }, fwd, side);
			const y = groundAt(px, pz, level);
			lo = Math.min(lo, y);
			hi = Math.max(hi, y);
			if (hi - lo > stop) return hi - lo;
		}
		most = Math.max(most, hi - lo);
	}
	return most;
}


export class Fox extends Walker {
	/**
	 * A fox is a metre long from its nose to the root of its tail, and it goes nowhere that length does not fit.
	 * The route across the yard is planned for the circle at its middle, as the robot's is (nav.ts `Grid`); the two
	 * ends of every walk, and any turn, are planned for its whole body at its heading (nav.ts `poseSearch`): it
	 * comes round to its way by turning where it has room to and by stepping out to where it has when it has not, it
	 * walks the route, and it comes onto its mark by whatever steps, forward, back or sideways, bring it there
	 * facing as it will stand. Where it is asked to stand somewhere its body would not fit (nose first against the
	 * robot's barrel, the stove, a crate) it stands at the nearest place and facing that it does.
	 */
	override *goTo(x: number, z: number, face: number | null, speed: number): Run<boolean> {
		if (this.sim.plant.narrow) return yield* super.goTo(x, z, face, speed);
		yield* this.rise();
		const m = this.mover;
		let why = 'stopped four times on the way';
		let waited = 0;
		for (let tries = 0; tries < 4; tries++) {
			const goal = this.fitPose(x, z, face);
			if (!goal) {
				why = 'no room to stand there';
				break;
			}
			if (Math.hypot(goal[0] - m.x, goal[1] - m.z) < 0.03 && Math.abs(turnTo(m.h, goal[2])) < 0.04) return true;
			const route = this.plan(goal[0], goal[1], this.other().mover.still || tries > 0);
			if (!route) {
				if (!this.grid.path([m.x, m.z], [goal[0], goal[1]], [])) {
					why = 'no way at all';
					break;
				}
				// The robot stands in the only way: wait for it to move on, as one does, before thinking of something else.
				why = 'no way round the other one';
				const o = this.other().mover;
				// (Longer where the other is right there in a narrow place, busy at something: it is plainly the
				// thing to wait for.)
				if (waited > (Math.hypot(o.x - m.x, o.z - m.z) < 2.5 ? 18 : 7)) break;
				this.look([o.x, 0.6, o.z], 0.7);
				yield* this.wait(0.5);
				waited += 0.5;
				tries--;
				continue;
			}
			if (m.still && tries === 0) yield* this.windUp(route);
			if (yield* this.along(route, goal, speed)) return true;
			why = `stopped four times (the last ${this.stage})`;
			m.halt();
			yield* this.wait(0.25 + 0.4 * this.r());
		}
		m.halt();
		this.failed++;
		const o = this.other().mover;
		this.gaveUp.push(`${this.sim.time.toFixed(1)} s: ${why}, from (${m.x.toFixed(2)}, ${m.z.toFixed(2)}) to (${x.toFixed(2)}, ${z.toFixed(2)}); the other at (${o.x.toFixed(2)}, ${o.z.toFixed(2)})${o.still ? ' standing' : ' moving'}`);
		if (this.gaveUp.length > 200) this.gaveUp.shift();
		return false;
	}
	/** What the last go at a walk was doing when it was stopped. */
	private stage = '';
	/** Its walking, for a trace. */
	get walkState(): string {
		const m = this.mover;
		return `${this.stage || 'no walk yet'}; making for ${m.making}; refused for ${m.blocked.toFixed(2)} s; room ${this.roomAt(m.x, m.z, m.h).toFixed(3)}`;
	}
	/** One go at a walk: round to the route, along it, and onto the goal pose. False if it was stopped. */
	private *along(route: P2[], goal: Pose, speed: number): Run<boolean> {
		const m = this.mover;
		const slow = Math.min(speed, 0.75);
		const stopped = () => m.blocked > (this.other().yields ? 3.5 : 0.6);
		// (A walk of a few steps is all close quarters: straight to the pose.)
		if (pathLength(route) > 1.0) {
			const way = route.map((q): P2 => [q[0], q[1]]);
			// The route is walked to within a body's length of its end, if its end can be seen from there.
			let cut = 0.6;
			while (cut > 0 && way.length >= 2) {
				const a = way[way.length - 2];
				const b = way[way.length - 1];
				const l = Math.hypot(b[0] - a[0], b[1] - a[1]);
				if (l > cut + 0.05) {
					way[way.length - 1] = [b[0] - ((b[0] - a[0]) * cut) / l, b[1] - ((b[1] - a[1]) * cut) / l];
					cut = 0;
				} else if (way.length > 2) {
					way.pop();
					cut -= l;
				} else break;
			}
			for (let rescues = 0; ; rescues++) {
				// Round to its way: on the spot if it has the room, else by stepping out to where it has.
				yield* this.ease();
				const first = yield* this.onto(way);
				if (first?.length) {
					this.stage = 'coming round to its way';
					m.follow(first, slow);
					while (!m.arrived && !stopped()) yield;
					if (!m.arrived) return false;
				}
				this.stage = 'on its way';
				m.go(way, null, speed);
				while (!m.arrived && m.blocked < 0.35) yield;
				if (m.arrived || Math.hypot(way[way.length - 1][0] - m.x, way[way.length - 1][1] - m.z) < 0.25) break;
				// Refused a step (its nose at something on a bend, or the robot come by): it works its way back onto
				// the route past that, twice; then thinks again.
				if (rescues >= 2) {
					while (!m.arrived && !stopped()) yield;
					if (!m.arrived) return false;
					break;
				}
				// (What is left of the way, from where it has got to.)
				let near = 0;
				let nd = Infinity;
				for (let i = 0; i < way.length; i++) {
					const d = Math.hypot(way[i][0] - m.x, way[i][1] - m.z);
					if (d < nd) {
						nd = d;
						near = i;
					}
				}
				way.splice(0, near);
				if (way.length < 2) way.unshift([m.x, m.z]);
			}
		}
		yield* this.ease();
		const last = yield* this.manoeuvre(goal);
		this.stage = last ? 'stepping onto its place' : 'finding no steps onto its place';
		if (!last) {
			// No way found onto the pose from here: as near as the route goes, facing as it can.
			m.go(route, null, slow);
			while (!m.arrived && !stopped()) yield;
			return m.arrived && Math.hypot(goal[0] - m.x, goal[1] - m.z) < 0.3;
		}
		m.follow(last, slow);
		while (!m.arrived && !stopped()) yield;
		return m.arrived;
	}
	/**
	 * Out of a tight place before anything else: stopped with its nose (or its rump, or its flank) nearly on
	 * something, it takes a short step the way that gives it most room, as many as three times, until it has a
	 * hand's breadth all round. From there a turn is free and a way out can be found.
	 */
	private *ease(): Run {
		const m = this.mover;
		for (let n = 0; n < 3; n++) {
			const here = this.roomAt(m.x, m.z, m.h);
			if (here >= SEARCH_GAP + 0.015) return;
			const c = Math.cos(m.h);
			const s = Math.sin(m.h);
			let best: Pose | null = null;
			let most = here + 0.01;
			for (const [f, r] of [[-0.1, 0], [0.1, 0], [0, 0.08], [0, -0.08], [-0.07, 0.07], [-0.07, -0.07]]) {
				const x = m.x + c * f + s * r;
				const z = m.z - s * f + c * r;
				// (The whole of the step must be an easing: its middle too.)
				const room = Math.min(this.roomAt(x, z, m.h), this.roomAt((x + m.x) / 2, (z + m.z) / 2, m.h) + 0.02);
				if (room > most && this.free(x, z, m.h)) {
					most = room;
					best = [x, z, m.h];
				}
			}
			if (!best) return;
			this.stage = 'easing out of a tight place';
			m.follow([best], 0.35);
			while (!m.arrived && m.blocked < 0.3) yield;
			if (!m.arrived) return m.halt();
		}
	}
	/** The poses that bring it from where it is onto `way`, heading along it; null if it is there already or no such steps were found. */
	private *onto(way: P2[]): Run<Pose[] | null> {
		const m = this.mover;
		const on = (x: number, z: number, h: number): boolean => {
			let s = 0;
			for (let i = 1; i < way.length && s < 1.6; i++) {
				const ax = way[i - 1][0];
				const az = way[i - 1][1];
				const dx = way[i][0] - ax;
				const dz = way[i][1] - az;
				const len = Math.hypot(dx, dz) || 1e-6;
				const t = clamp(((x - ax) * dx + (z - az) * dz) / (len * len));
				if (s + t * len > 0.12 && Math.hypot(x - ax - dx * t, z - az - dz * t) < 0.09 && Math.abs(turnTo(h, headingOf(dx, dz))) < 0.35) return true;
				s += len;
			}
			return false;
		};
		// (Heading the way the route goes a few steps on, it simply walks.)
		let ahead = way[way.length - 1];
		for (let i = 1, s = 0; i < way.length; i++) {
			s += Math.hypot(way[i][0] - way[i - 1][0], way[i][1] - way[i - 1][1]);
			if (s >= 0.35) {
				ahead = way[i];
				break;
			}
		}
		if (Math.abs(turnTo(m.h, headingOf(ahead[0] - m.x, ahead[1] - m.z))) < 0.35) return null;
		return yield* this.manoeuvre(on);
	}
	/** The room its whole length has at a pose, as a search asks it (thousands of times: from the grid's distances). */
	private roomFast = (x: number, z: number, h: number): number => {
		if (!within(this.grid.bounds, x, z, 0.12)) return -1;
		const rm = this.robotNear;
		const c = Math.cos(h);
		const s = Math.sin(h);
		let room = Infinity;
		for (const [d, r] of FOX_SPINE) {
			const px = x + c * d;
			const pz = z - s * d;
			// (As the step's own test has it, `free`: a gap from what stands as high as its body and from the robot;
			// off the footprint of what lies lower.)
			room = Math.min(room, this.deck.walls.at(px, pz) - r, Math.hypot(px - rm.x, pz - rm.z) - BARREL_R - r);
			// (Its feet, under its chest and its hips, with a little to spare for the measure.)
			if (Math.abs(d) <= 0.2) room = Math.min(room, this.deck.lows.at(px, pz) - r - 0.02 + SEARCH_GAP);
		}
		return room;
	};
	/** What a pose costs besides its length: a tail with nowhere to lie straight, and close quarters. */
	private tailCost = (x: number, z: number, h: number): number => {
		const c = Math.cos(h);
		const s = Math.sin(h);
		let cost = 0;
		for (const d of [-0.5, -0.7, -0.88]) cost += Math.max(0, 0.16 - this.deck.walls.at(x + c * d, z - s * d)) * 4;
		return cost;
	};
	/**
	 * The room the thick of its tail has behind it at a pose, held straight: what a turn sweeps round. (Its last
	 * third bends and lifts out of the way.)
	 */
	private tailSweep = (x: number, z: number, h: number): number => {
		const rm = this.robotNear;
		const c = Math.cos(h);
		const s = Math.sin(h);
		let room = Infinity;
		for (const [d, r] of TAIL_SWEEP) {
			const px = x - c * d;
			const pz = z + s * d;
			room = Math.min(room, this.deck.walls.at(px, pz) - r, Math.hypot(px - rm.x, pz - rm.z) - BARREL_R - r);
		}
		return room;
	};
	/**
	 * Whether its tail has somewhere to lie at a pose: straight out behind, or swung round to one side. (A place to
	 * stand or to turn to is one where it has: the tail is two thirds of a metre of brush, and does not fold into
	 * a hand's breadth between its rump and a wall.)
	 */
	private tailFits = (x: number, z: number, h: number): boolean => {
		for (const swing of TAIL_WAYS) if (this.tailRoom(x, z, h, swing) >= 0) return true;
		return false;
	};
	/** The room a tail has at a pose, lying out from its root swung so far round from straight behind (`lieRoom`, among the solids of its level and by the robot where it is). */
	private tailRoom(x: number, z: number, h: number, swing: number, lie: readonly (readonly [number, number])[] = TAIL_LIE): number {
		return lieRoom(x, z, h, swing, (px, pz) => this.deck.walls.at(px, pz), this.robotNear, BARREL_R + 0.05, lie);
	}
	/**
	 * How far to its right the tail lies now, metres (to its left, negative): the middle and end of it, off the line
	 * of its spine. The side a positive swing at the root would carry it to is the right. (Folded back on itself
	 * against a wall, its joints' angles sum to little: where it lies is the measure.)
	 */
	private tailLies(): number {
		const pts = this.tail.pts;
		if (!pts) return 0;
		const m = this.mover;
		const s = Math.sin(m.h);
		const c = Math.cos(m.h);
		let lat = 0;
		// (From the middle of its second length: `tailHull`.)
		for (let j = tailLiesFrom(); j < pts.length; j++) lat += (pts[j][0] - m.x) * s + (pts[j][2] - m.z) * c;
		return lat / (pts.length - tailLiesFrom());
	}
	/**
	 * The tail of a fox sat or lain down, round to its side: swung so far at the root and at each joint, and at the
	 * root further than that where something stands close behind (sat with its back to the cabinets, the tail
	 * leaves its rump sideways and not backward into them, to fold there).
	 */
	private curlTail(root: number, mid: number, end: number): [number, number, number] {
		const m = this.mover;
		const s = -this.side;
		let a = root;
		if (!this.sim.plant.tail && !this.sim.plant.narrow) {
			// (Carried round to that side as it stood, for want of room behind: it sits with its tail where it is, and
			// keeps it there while it sits. Brought back in behind it to curl, it would fold against the wall.)
			const held = this.tailWay === this.tailWay && Math.sign(this.tailWay) === s ? Math.abs(this.tailWay) : 0;
			const first = Math.max(root, held, this.curled);
			for (const w of [first, 1.3, 1.8, 2.2]) {
				a = Math.max(first, w);
				if (this.tailRoom(m.x, m.z, m.h, s * a, TAIL_LIE.slice(0, 2)) >= 0.015) break;
			}
			this.curled = a > root ? a : 0;
		}
		const k = root / a;
		return [s * a, s * mid * k, s * end * k];
	}
	/**
	 * How a standing fox holds its tail where it is: straight out behind (0), swung round to one side from the root
	 * (so many radians), or up over its back (NaN), by the room a tail lying each way would have. A fox backed up to
	 * a wall, or turning beside one, carries its tail aside before the wall is there to bend it; and it keeps to the
	 * way it has while that has room.
	 */
	private tailWay = 0;
	/**
	 * Being made at its place (the constructor's first poses): its tail lies whichever way has room from the first,
	 * there being no swing round from straight behind it to sweep. (Made by a wall, a tail swung only through open
	 * air has no way out from behind it, and would go up over its back and thrash.)
	 */
	private placing = true;
	/** How far round at the root a sitting or lying fox's tail is held, where that is further than its curl asks. */
	private curled = 0;
	/** Its tail up over its back as `tailHold` sends it (NaN), most of the way: from there it may come down any way with room. */
	/** Sent up over its back (`tailHold` NaN) and not yet down again where it is now sent: it swings round up there. */
	private tailDown = false;
	/** The way its tail was last carried, lying (`tailHold`, not NaN): sent up, it is lifted there. */
	private tailFrom = 0;
	private get tailIsUp(): boolean {
		return !this.tail.ang || this.tail.ang[3] >= TAIL_UP[3] * 0.8;
	}
	private tailHold(): number {
		const m = this.mover;
		const of = (w: number) => (w !== w ? 0.03 : this.tailRoom(m.x, m.z, m.h, w));
		const now = this.tailWay;
		this.curled = 0;
		// (Round to the side it lies on already, if it will go either way: it is not asked to cross behind itself.)
		const lat = this.tailLies();
		// (Only a way it can swing round to from where it lies, with room all the way: a tail does not pass through
		// a cabinet's corner to lie along its front, nor back through a crate to trail behind again. Where no way is
		// open it goes up over its back, and comes down from there: once it is up (`tailIsUp`). Sent up, it is still
		// where it lay till it gets there, and asked straight back down behind it would sweep through the crate that
		// shut its way.)
		const from = this.tail.ang ? clamp(this.tail.ang[0] + this.tail.ang[1], -1.8, 1.8) : now !== now ? 0 : now;
		const open = (w: number) => {
			if ((now !== now && this.tailIsUp) || this.placing) return true;
			const n = Math.ceil(Math.abs(w - from) / 0.3);
			for (let i = 1; i < n; i++) if (of(from + ((w - from) * i) / n) < -0.02) return false;
			return true;
		};
		if (of(0) >= (now === 0 ? 0.015 : 0.06) && (now === 0 || open(0))) return (this.tailWay = 0);
		// (It keeps to the way it has while that has room: unless, sat down meanwhile, its tail came to lie the other
		// side.)
		if (of(now) >= 0.015 && !(now === now && now !== 0 && Math.abs(lat) > 0.08 && Math.sign(now) !== Math.sign(lat))) return now;
		let best = Number.NaN;
		let most = 0.03;
		for (const w of TAIL_WAYS) {
			const r = of(w) - Math.abs(w) * 0.01 + (Math.abs(lat) > 0.05 && Math.sign(w) === Math.sign(lat) ? 0.06 : 0);
			if (w !== 0 && r > most && open(w)) {
				most = r;
				best = w;
			}
		}
		return (this.tailWay = best);
	}
	/** Steps for its whole body from where it is to a pose, or to any pose `goal` accepts (nav.ts `poseSearch`). */
	private *manoeuvre(goal: Pose | ((x: number, z: number, h: number) => boolean)): Run<Pose[] | null> {
		const m = this.mover;
		// (It stands the few steps the search takes: a moment's thought before a turn in a tight place.)
		return yield* poseSearch([m.x, m.z, m.h], this.roomFast, this.tailCost, goal, SEARCH_GAP, 1.3, 4000, this.tailSweep);
	}
	/**
	 * Where to stand for a wish to stand at (x, z) facing `face` (null: any way): there, if its whole length fits
	 * there; else the nearest facing, then the nearest place, at which it does. Null if nothing within half a metre
	 * will do.
	 */
	fitPose(x: number, z: number, face: number | null): Pose | null {
		const m = this.mover;
		const coming = Math.hypot(x - m.x, z - m.z) > 0.05 ? headingOf(x - m.x, z - m.z) : m.h;
		const f0 = face ?? coming;
		if (this.sim.story.phase !== 'none') return [x, z, f0];
		const need = TURN_GAP + 0.05;
		let best: Pose | null = null;
		let cost = Infinity;
		for (let ring = 0; ring <= 5 && !best; ring++) {
			const n = ring ? 12 : 1;
			for (let a = 0; a < n; a++) {
				const px = x + ring * 0.1 * Math.cos((a / n) * 2 * Math.PI);
				const pz = z + ring * 0.1 * Math.sin((a / n) * 2 * Math.PI);
				if (ring && !this.grid.open(px, pz)) continue;
				for (let k = 0; k <= 12; k++)
					for (const side of k ? [1, -1] : [1]) {
						const h = f0 + (side * k * Math.PI) / 12;
						const c = k * (face === null ? 0.01 : 0.05) + this.tailCost(px, pz, h) * 0.2;
						if (c >= cost || this.roomFast(px, pz, h) < need || !this.tailFits(px, pz, h)) continue;
						cost = c;
						best = [px, pz, h];
					}
			}
		}
		return best;
	}
	/** Turns to face `h`: on the spot the way round on which its whole length sweeps through nothing, or, where neither way is free, by stepping out to where it can turn and back. */
	override *turnTo(h: number): Run {
		yield* this.rise();
		const m = this.mover;
		if (this.sim.plant.narrow) return yield* super.turnTo(h);
		if (this.sim.story.phase !== 'none') this.turnVia(h);
		else {
			yield* this.ease();
			const to = m.h + turnTo(m.h, h);
			// Where a turn on the spot would leave its tail folded against something, it turns to that heading at the
			// nearest place where it does not.
			const here = this.roomFast(m.x, m.z, to) >= SEARCH_GAP && this.tailFits(m.x, m.z, to);
			let poses = here ? yield* this.manoeuvre([m.x, m.z, to]) : null;
			poses ??= yield* this.manoeuvre((x, z, hh) => Math.abs(turnTo(hh, to)) < 0.14 && this.roomFast(x, z, hh) >= SEARCH_GAP + 0.02 && this.tailFits(x, z, hh));
			if (poses) m.follow(poses, 0.6);
			else this.turnVia(h);
		}
		while (!m.arrived && m.blocked < 1.2) yield;
		if (!m.arrived) m.halt();
	}
	/**
	 * Starts a turn on the spot and returns at once (the story's turns run on its clock, at marks made for them):
	 * the way round on which its whole length sweeps through the least.
	 */
	private turnVia(h: number): void {
		const m = this.mover;
		if (this.sim.plant.narrow) return m.turn(h);
		const d = turnTo(m.h, h);
		const least = (dir: number) => {
			const span = dir * d > 0 ? Math.abs(d) : 2 * Math.PI - Math.abs(d);
			let room = Infinity;
			for (let a = 0.1; a < span; a += 0.1) room = Math.min(room, this.roomFast(m.x, m.z, m.h + dir * a));
			return room;
		};
		const short = Math.sign(d) || 1;
		m.turn(h, least(short) >= TURN_GAP || least(short) >= least(-short) ? short : -short);
	}
	/** Whether something stands within its tail's reach (as of its last pose). */
	private crowded = false;
	/** The head and neck as joints that give way. */
	readonly head = new Give([0.0006, 0.0006, 0.0004], 0.03);
	/** Its body as balls, as of its last pose (skull, muzzle, nose, neck, chest, belly, hips), and its tail's while that is being solved. */
	balls: Ball[] = [];
	tailBalls: Ball[] = [];
	/** `tailHull`'s scratch. */
	private tailBuf: number[] = [];
	/** The world's solids within its head's reach, this step (`fitTail`; scratch). */
	private headNear: Solid[] = [];
	/** The world's solids within its tail's reach, this step (`fitTail`; scratch). */
	private tailNear: Solid[] = [];
	/** The solids that are walls to it where it stands now. */
	private walls: Solid[] = [];
	/** The low things near it (a lump, a root), which its body passes over and its feet do not tread on. */
	private lows: Solid[] = [];
	/** The least room its whole length would have at a place and heading, among what is near it now. */
	roomAt(x: number, z: number, h: number, walls: readonly Solid[] = this.walls): number {
		const rm = this.robotNear;
		return foxRoom(x, z, h, walls, [{ x: rm.x, z: rm.z, r: BARREL_R, top: 1.4 }], this.robotLimbs);
	}
	/**
	 * The floor under a point of its body (its head, its tail): the top of the level it stands on. In a jump, the
	 * highest top of the two it is between that the point is over and not under (world.ts `TOP_DEPTH`), else the ground.
	 */
	private floorAt(p: V3): number {
		const m = this.mover;
		const f = m.flight;
		if (!f) return groundAt(p[0], p[2], m.level);
		let floor = groundAt(p[0], p[2]);
		for (const lv of [m.level, f.to]) {
			if (!lv || !within(SURFACES[lv].at, p[0], p[2], 0)) continue;
			const top = topAt(lv, p[0], p[2]);
			if (p[1] > top - TOP_DEPTH) floor = Math.max(floor, top);
		}
		return floor;
	}
	/**
	 * The floor under a point of its body as the picture draws it: on the ground, world.ts `drawnGroundAt` (the slabs'
	 * top to their own edge, what the collide check measures against); up on a level or in a jump, `floorAt`. What
	 * its trunk (`fitBody`) and its tail (`fitTail`) are kept over.
	 */
	private drawnFloorAt(p: V3): number {
		const m = this.mover;
		if (m.level || m.flight) return this.floorAt(p);
		// Slab-edge safe: a bone's bottom edge between two support vertices can overhang a slab step by ~3 cm.
		return Math.max(drawnGroundAt(p[0], p[2]), floorUnder(p[0], p[2], 0.035) - 0.035);
	}
	/**
	 * How high the middle of a ball of radius `R` at `p` must be to touch no floor as drawn: on the ground, hull.ts
	 * `floorUnder` (the earth under all of it, and a slab's edge by the ball's own curve); up on a level or in a
	 * jump, `floorAt` and its radius.
	 */
	private tailFloor(p: V3, R: number): number {
		const m = this.mover;
		return m.level || m.flight ? this.floorAt(p) + R : floorUnder(p[0], p[2], R);
	}
	/** What it has to keep out of on the level it stands on (`Sim.deck`). */
	private get deck(): Deck {
		return this.sim.deck(this.mover.level);
	}
	/** The robot where its ways and its room must keep from it: where it is, if the two are on one level; else nowhere near. */
	private get robotNear(): { x: number; z: number } {
		const rm = this.sim.robot.mover;
		return rm.level === this.mover.level ? rm : AWAY;
	}
	private get robotLimbs(): readonly Ball[] {
		return this.sim.robot.mover.level === this.mover.level ? this.sim.robot.limbs : [];
	}
	/** Every step and every turn is held to its whole length: nose to the root of its tail out of every wall and of the robot, or going that way. */
	/**
	 * Whether it may be at (x, z) heading `h`. Its body is its length at its heading, not a circle (side on to a
	 * wall it stands a hand's breadth off it; nose on, a head's length): every part of its spine keeps a gap from
	 * what stands as high as its body and from the robot, and off the footprint of what lies lower (a lump, a root:
	 * it does not tread on them). A pose with less room may only be left for one with more.
	 */
	override free(x: number, z: number, h: number): boolean {
		if (this.sim.plant.narrow) return super.free(x, z, h);
		const m = this.mover;
		// (On the ground its middle keeps in the clearing; up on a ledge, every paw keeps on it.)
		if (m.level) {
			const [c, s] = dirOf(h);
			if (!FX.feet.every(([a, b]) => within(SURFACES[m.level].at, x + a * c - b * s, z + a * s + b * c, 0))) return false;
		} else if (!within(this.grid.bounds, x, z, 0.12)) return false;
		// (Walking, its body sways a hand's breadth; turning where it stands, or stepping with care, it does not.)
		const gap = lerp(TURN_GAP, BODY_GAP, clamp((Math.hypot(x - m.x, z - m.z) / DT - 0.3) / 0.5));
		// (Its tail squeezed behind it with nowhere to go, it does not back onto it: no step that takes the root of its
		// tail nearer what squeezes it. For half a second, while the tail gets out of the way, up over its back; a
		// fox is not held where it stands by its own tail for longer.)
		if (this.tail.deep > 0.005 && m.blocked < 0.5 && (x - m.x) * Math.cos(m.h) - (z - m.z) * Math.sin(m.h) < -1e-4) {
			const f = this.deck.walls;
			const was = f.at(m.x - Math.cos(m.h) * 0.3, m.z + Math.sin(m.h) * 0.3);
			const will = f.at(x - Math.cos(h) * 0.3, z + Math.sin(h) * 0.3);
			if (will < was - 1e-4 && will < 0.5) return false;
		}
		// (And squeezed by the turn it is making, it stops turning till the tail has got out of the way: lifted over
		// its back, body.ts `Give`.)
		if (this.tail.deep > 0.002 && m.blocked < 0.5 && h !== m.h && x === m.x && z === m.z) return false;
		// Each of the three is held to on its own: room made from the robot is not to be spent on a wall.
		const rm = this.robotNear;
		const post = [{ x: rm.x, z: rm.z, r: BARREL_R, top: 1.4 }];
		// (What gives way to it, it keeps off as it goes, but is not held by: the robot's hands, which are solved
		// round a fox, and its own head against a wall, which turns aside. Stood refused by those alone for a moment,
		// it goes on for a second or two and they give. Wedged between a hand and a crate with the robot waiting on
		// it to move, it would otherwise stand there for good.)
		const giving = this.sim.time < this.pastSoft;
		const limbs = giving ? [] : this.robotLimbs;
		const ok = (will: number, was: () => number) => will >= gap || will > was() + 1e-5;
		if (
			!ok(foxRoom(x, z, h, this.walls, [], []), () => foxRoom(m.x, m.z, m.h, this.walls, [], [])) ||
			!ok(foxRoom(x, z, h, [], post, []), () => foxRoom(m.x, m.z, m.h, [], post, [])) ||
			!ok(foxRoom(x, z, h, this.lows, [], [], FOX_FEET) + gap, () => foxRoom(m.x, m.z, m.h, this.lows, [], [], FOX_FEET) + gap)
		)
			return false;
		let soft = limbs.length === 0 || ok(foxRoom(x, z, h, [], [], limbs), () => foxRoom(m.x, m.z, m.h, [], [], limbs));
		// (And its head as it really holds it, turned to look at something: a step or a turn does not swing its nose
		// into a wall or into the robot. Turned aside, its nose is a hand's length off the line of its spine.)
		if (soft && this.balls.length) {
			const [wall, bot] = this.headRoom(x, z, h);
			if (wall < 0.012 || bot < 0.012) {
				const [wall0, bot0] = this.headRoom(m.x, m.z, m.h);
				if (bot < 0.012 && bot <= bot0 + 1e-5) return false;
				if (!giving && wall < 0.012 && wall <= wall0 + 1e-5) soft = false;
			}
		}
		if (soft) return true;
		if (m.blocked > 0.4) {
			this.pastSoft = this.sim.time + 1.5;
			return true;
		}
		return false;
	}
	/** Until when it goes on past what gives way to it (the robot's hands, its own turned head by a wall). */
	private pastSoft = -1;
	/** The room its head, muzzle and nose would have, as they are held now, with its body at a pose: from the walls, and from the robot. */
	private headRoom(x: number, z: number, h: number): [walls: number, robot: number] {
		const m = this.mover;
		const rm = this.sim.robot.mover;
		const c = Math.cos(h - m.h);
		const s = Math.sin(h - m.h);
		let wall = Infinity;
		let bot = Infinity;
		for (let i = 0; i < 3; i++) {
			const b = this.balls[i];
			const rx = b.p[0] - m.x;
			const rz = b.p[2] - m.z;
			const p: V3 = [x + rx * c + rz * s, b.p[1], z - rx * s + rz * c];
			for (const w of this.walls) wall = Math.min(wall, solidDist3(w, p) - b.r);
			bot = Math.min(bot, Math.hypot(p[0] - rm.x, p[2] - rm.z) - b.r - BARREL_R);
		}
		return [wall, bot];
	}
	/** How much of the turn of its head it is let: less with its nose a hand off the robot's barrel. */
	private headIn = 1;
	/** How the tail is giving way, in words: for the nav check's `--why`. */
	get tailState(): string {
		const f = (v: readonly number[]) => v.map((x) => x.toFixed(2)).join(' ');
		const a = this.tail.ang;
		return `tail to side ${this.side}, held ${this.tailWay !== this.tailWay ? 'up' : this.tailWay} (room ${TAIL_WAYS.map((w) => this.tailRoom(this.mover.x, this.mover.z, this.mover.h, w).toFixed(2)).join(' ')}), ${this.tail.deep > 0 ? `${(this.tail.deep * 1000).toFixed(0)} mm in, ` : ''}${a ? `solved: swing ${f(a.slice(0, 3))}, lift ${f(a.slice(3))}` : 'as posed'}`;
	}
	/** The tail as joints that give way, and where its root and the hips' heading were a step ago. */
	// (Its tip goes no faster than four metres a second: a brush, not a whip.)
	readonly tail = new Give([0.002, 0.0006, 0.0006, 0.002, 0.0006, 0.0006], 0.055, true);
	private tBase: V3 = [0, 0, 0];
	private tHead = 0;
	private tailScratch: M4[] = [];
	/** The trunk's two ends raised off the ground (`FoxPose.lift`: chest, hips), as `fitBody` eases them. */
	private lift0: [number, number] = [0, 0];
	/**
	 * Each end of the trunk raised to clear the ground under it, where it lies, sits or curls over a slab's step or a
	 * rise its feet are not on (rig.ts `FoxPose.lift`): the lowest places of the chest and the upper fore legs (the
	 * front end), the hips and the upper hind legs (the back), and the belly (both; hull.ts `boneSupport`), kept 2 mm
	 * over the ground as drawn there (world.ts `drawnGroundAt`, what the picture and the collide check have; up on a
	 * level or in a leap, the level's top, `floorAt`). One rule for every posture: a standing body is well clear and
	 * nothing is raised. Up at once (a lift asked is a part in the ground now), down slowly. The lift is solved, not
	 * guessed: raised, an end's upper legs rise by less than it does (the paws stay put and the leg folds round its
	 * elbow or knee), so it is posed again with the lift found and raised by what is still short, a few times over.
	 */
	private fitBody(pose: FoxPose, dt: number) {
		const m0 = this.mover;
		const cur = this.lift0;
		const goal: [number, number] = [cur[0], cur[1]];
		// (Up to 8 rounds: a fore leg folding fast as the fox lies down rises by a small share of each, and 4 left it short.)
		for (let round = 0; round < 8; round++) {
			// (Posed with the lift found so far: what is asked is on top of that.)
			pose.lift = [goal[0], goal[1]];
			foxBones(pose, this.tailScratch);
			const want: [number, number] = [-Infinity, -Infinity];
			for (const [bone, ends] of [[ABONE.foxChest, [0]], [ABONE.foxLFu, [0]], [ABONE.foxRFu, [0]], [ABONE.foxBelly, [0, 1]], [ABONE.foxHips, [1]], [ABONE.foxLHu, [1]], [ABONE.foxRHu, [1]]] as const) {
				const sup = boneSupport(bone, bone === ABONE.foxHips);
				const m = this.tailScratch[bone];
				for (let k = 0; k < sup.length; k += 3) {
					const p = xform(m, [sup[k], sup[k + 1], sup[k + 2]]);
					const short = this.drawnFloorAt(p) + 0.003 - p[1];
					for (const e of ends) want[e] = Math.max(want[e], short);
				}
			}
			// (The first round as before: the lift it has and what is asked on top, down as well as up.)
			if (round === 0) for (const e of [0, 1]) goal[e] = Math.max(0, goal[e] + want[e]);
			else if (want[0] > 0.0005 || want[1] > 0.0005) for (const e of [0, 1]) goal[e] += Math.max(0, want[e]);
			else break;
			if (goal[0] <= cur[0] && goal[1] <= cur[1]) break;
		}
		// (Up at once: eased even over a few milliseconds, an eighth of a lift asked stayed in the ground for a step.)
		const next: [number, number] = [
			goal[0] > cur[0] ? goal[0] : ease(cur[0], goal[0], dt, 0.25),
			goal[1] > cur[1] ? goal[1] : ease(cur[1], goal[1], dt, 0.25),
		];
		// When an end eases downward (e.g. near a slab edge), verify the eased height stays clear of the floor.
		if (next[0] < cur[0] || next[1] < cur[1]) {
			pose.lift = [next[0], next[1]];
			foxBones(pose, this.tailScratch);
			const want: [number, number] = [-Infinity, -Infinity];
			for (const [bone, ends] of [[ABONE.foxChest, [0]], [ABONE.foxLFu, [0]], [ABONE.foxRFu, [0]], [ABONE.foxBelly, [0, 1]], [ABONE.foxHips, [1]], [ABONE.foxLHu, [1]], [ABONE.foxRHu, [1]]] as const) {
				const sup = boneSupport(bone, bone === ABONE.foxHips);
				const m = this.tailScratch[bone];
				for (let k = 0; k < sup.length; k += 3) {
					const p = xform(m, [sup[k], sup[k + 1], sup[k + 2]]);
					const short = this.drawnFloorAt(p) + 0.003 - p[1];
					for (const e of ends) want[e] = Math.max(want[e], short);
				}
			}
			for (const e of [0, 1]) if (want[e] > 0) next[e] += want[e];
		}
		this.lift0[0] = next[0];
		this.lift0[1] = next[1];
		pose.lift = [this.lift0[0], this.lift0[1]];
	}
	/**
	 * The tail meets things: where it would lie in a solid, in the robot or under the ground it swings round its
	 * root and lifts until it is clear (the least change that clears it, eased, started a few centimetres early so
	 * it bends away before it touches), with the far lengths curling on round. It falls back as the room returns.
	 */
	private fitTail(pose: FoxPose, dt: number) {
		const sim = this.sim;
		if (sim.plant.tail) return;
		const m = this.mover;
		const rm = this.robotNear;
		const deck = this.deck;
		// (In a leap between two levels, what stands on the level it lands on as well: jumping down off the drum, the
		// drum itself, which is no solid of the drum's top.)
		const landing = m.flight && m.flight.to !== m.level ? this.sim.deck(m.flight.to) : null;
		let near = (landing ? deck.solids.concat(landing.solids) : deck.solids).filter((s) => solidDist(s, m.x, m.z) < 1.0);
		const robot = Math.hypot(rm.x - m.x, rm.z - m.z) < 1.5;
		this.crowded = robot || near.some(deck.tall);
		// ---- the head and neck first: turned aside and lifted off whatever the skull, the muzzle or the nose would be in ----
		let base = foxBones(pose, this.tailScratch);
		// (The robot's arms and its barrel where it leans: taken a little big, for the step it takes before the fox's next.)
		// (Its shoes move a good deal faster than the rest of it.)
		// (Less the robot's hand laid on it in a scene, `Sim.touch`: the head leans into that hand, not away from it.)
		const laid = sim.touch ? (sim.touch.hand ? 5 : 2) : -1;
		const limbs = robot ? sim.robot.barrel.map((b) => ({ p: b.p, r: b.r + 0.02 })).concat(sim.robot.limbs.filter((_, k) => k !== laid).map((b) => ({ p: b.p, r: b.r + 0.025 }))).concat(sim.robot.shoes.map((b) => ({ p: b.p, r: b.r + 0.035 }))) : [];
		const around: Around = { solids: near, balls: limbs, posts: [] };
		const moved = (Math.hypot(m.vx, m.vz) + Math.abs(m.omega) * 0.7) * dt + 0.02;
		// It looks at the robot from a head's reach: where the turn of its head would put its nose to the barrel (the
		// robot come up beside it, or its own body turning), it turns its head less, before there is anything to
		// push it back. (A nose pointed straight at a barrel is the one way a neck cannot give: back along itself.)
		let let_ = 1;
		if (robot)
			for (const k of [1, 0.75, 0.5, 0.25, 0]) {
				let_ = k;
				const f = foxHead(base.neckBase, base.chestH, base.pitch, { headYaw: pose.headYaw * k, headPitch: pose.headPitch, neck: pose.neck, headRoll: pose.headRoll, bobF: pose.bobF });
				if (Math.hypot(f.nose[0] - rm.x, f.nose[2] - rm.z) - BARREL_R - HEAD_RS[2] >= 0.07 && Math.hypot(f.hp[0] - rm.x, f.hp[2] - rm.z) - BARREL_R - HEAD_RS[0] >= 0.05) break;
			}
		this.headIn = ease(this.headIn, let_, dt, let_ < this.headIn ? 0.04 : 0.3);
		pose.headYaw *= this.headIn;
		// The head as drawn (`headMesh`), kept out of the world as the check measures it (hull.ts `ballOut`: the
		// solids of every level as they stand there, each raised place's plate) within its reach of the neck's base,
		// off the robot, and over the ground: one shape and one world with the check, as the tail's.
		const nb = base.neckBase;
		const hAmong = this.headNear;
		hAmong.length = 0;
		sim.hull.solidsNear([nb[0] - HEAD_REACH, nb[1] - HEAD_REACH, nb[2] - HEAD_REACH], [nb[0] + HEAD_REACH, nb[1] + HEAD_REACH, nb[2] + HEAD_REACH], hAmong);
		const hOthers: Around = { solids: [], balls: around.balls, posts: around.posts };
		const shrink = sim.plant.blind ? 0.6 : 1;
		// (The ground is in no `hAmong`: it is near when the head as posed comes within `HEAD_GROUND_NEAR` of it, lying,
		// curled or nose down; up on a raised place its plate is a solid of `hAmong`. Reject fast by the head's 0.30 m
		// bounding sphere before allocating `headMesh`.)
		const grounded =
			hAmong.length === 0 &&
			!robot &&
			!sim.hull.levelAt(nb[0], nb[1], nb[2]) &&
			(() => {
				const fh = foxHead(nb, base.chestH, base.pitch, pose).head;
				if (fh[13] >= floorUnder(fh[12], fh[14], 0.3 + HEAD_SKIN + HEAD_GROUND_NEAR)) return false;
				return headMesh(fh, pose.jaw, pose.earL, pose.earR, shrink).some((p) => p[1] < floorUnder(p[0], p[2], HEAD_SKIN + HEAD_GROUND_NEAR));
			})();
		// (Each bone's places tried in one ball first: those it answers for need no test of their own, `headSure`. A
		// place the fit asks about is one of the last few calls' points: `Give.fit` tests what it just posed.)
		const tried: { pts: V3[]; sure: Uint8Array }[] = [];
		const hd = this.head.fit(
			[pose.headYaw, pose.headPitch, pose.neck],
			[-1.6, -1, -1],
			[1.6, 1, 1],
			(a) => {
				const pts = headMesh(foxHead(nb, base.chestH, base.pitch, { headYaw: a[0], headPitch: a[1], neck: a[2], headRoll: pose.headRoll, bobF: pose.bobF }).head, pose.jaw, pose.earL, pose.earR, shrink);
				tried.push({ pts, sure: headSure(pts, sim.hull, hAmong, hOthers) });
				if (tried.length > 4) tried.shift();
				return pts;
			},
			(p, j, slack) => {
				const R = HEAD_SKIN + slack;
				if (R <= HEAD_SURE)
					for (let q = tried.length - 1; q >= 0; q--)
						if (tried[q].pts[j] === p) {
							if (tried[q].sure[j]) return null;
							break;
						}
				const w = sim.hull.ballOut(p, R, hAmong);
				const pw: V3 = w ? [p[0] + w[0], p[1] + w[1], p[2] + w[2]] : p;
				// (Up on a raised place its plate is in `ballOut`; else the ground under it is its floor.)
				const o = pushOut(pw, R, hOthers, sim.hull.levelAt(pw[0], pw[1], pw[2]) ? null : floorUnder(pw[0], pw[2], R));
				return w ? (o ? ([w[0] + o[0], w[1] + o[1], w[2] + o[2]] as V3) : w) : o;
			},
			hAmong.length > 0 || robot || grounded,
			moved,
		);
		if (hd) {
			[pose.headYaw, pose.headPitch, pose.neck] = hd;
			base = foxBones(pose, this.tailScratch);
		}
		const at = (i: number, l: V3 = [0, 0, 0]): V3 => xform(this.tailScratch[i], l);
		this.balls = [
			{ p: base.head, r: HEAD_RS[0] },
			{ p: [base.head[0] + (base.nose[0] - base.head[0]) * 0.6, base.head[1] + (base.nose[1] - base.head[1]) * 0.6, base.head[2] + (base.nose[2] - base.head[2]) * 0.6], r: HEAD_RS[1] },
			{ p: base.nose, r: HEAD_RS[2] },
			{ p: at(ABONE.foxNeck, [FX.neck / 2, 0, 0]), r: 0.08 },
			{ p: at(ABONE.foxChest), r: 0.105 },
			{ p: at(ABONE.foxBelly), r: 0.1 },
			{ p: at(ABONE.foxHips), r: 0.105 },
		];
		// ---- the tail: a chain of three lengths, solved so that it cannot end inside anything (body.ts `Give`) ----
		// Its six angles are a swing and a lift at the root and at each joint. It starts each step where it was in the
		// world (the body turns under it), and is kept out of the solids, the ground, the robot and its hands, and its
		// own body. It bends as sharply as it must, lies along a face, drapes over a low thing's top, and with no room
		// curls by its body.
		const tail = this.tail;
		const tb = base.tailBase;
		const hH = base.hipsH;
		if (tail.ang) tail.ang[0] -= Math.atan2(Math.sin(hH - this.tHead), Math.cos(hH - this.tHead));
		const own: Around = { solids: [], balls: [ABONE.foxHips, ABONE.foxBelly, ABONE.foxChest, ABONE.foxHead].map((i) => ({ p: [this.tailScratch[i][12], this.tailScratch[i][13], this.tailScratch[i][14]] as V3, r: 0.07 })), posts: [] };
		// Over the floor as drawn, as the trunk is (`fitBody`): the tail as posed is lifted till the brush as drawn
		// clears it at each ball (`TAIL_LOW_RS`), the bend spread up the chain (`liftTail`), whether it is swept over the
		// grass or lying; and what it gives way to it gives way to over that same floor.
		pose.tailUp = liftTail(tb, hH, pose.tailYaw, pose.tailUp, (q, j) => this.tailFloor(q, TAIL_LOW_RS[j] * pose.fluff + 0.002));
		// What it gives way by is the tail as drawn: the balls that hold each of its bones' mesh (`tailHull`), the very
		// ones the drawn tail is measured by. (Thirteen balls of its own, inside the brush, let a curled tail its
		// solver called clear lie 50 mm into the stack.)
		const fl = pose.fluff;
		const rs = tailHull(tb, hH, pose.tailYaw, pose.tailUp, fl, this.tailBuf).radii;
		if (sim.plant.blind) for (let j = 0; j < rs.length; j++) rs[j] *= 0.6;
		// And out of the world as the check measures it (hull.ts `ballOut`): the solids of every level as they stand
		// there (the firebox's side under the roof's edge, the drum under its lid), within a tail's reach of its root.
		const TR = FX.tail[0] + FX.tail[1] + FX.tail[2] + 0.15;
		const among = this.tailNear;
		among.length = 0;
		sim.hull.solidsNear([tb[0] - TR, tb[1] - TR, tb[2] - TR], [tb[0] + TR, tb[1] + TR, tb[2] + TR], among);
		const others: Around = { solids: [], balls: around.balls, posts: around.posts };
		const th = tail.fit(
			[...pose.tailYaw, ...pose.tailUp],
			[-2.6, -2.4, -2.4, -1.3, -1.3, -1.3],
			[2.6, 2.4, 2.4, 1.45, 1.45, 1.45],
			(a) => tailHull(tb, hH, [a[0], a[1], a[2]], [a[3], a[4], a[5]], fl, this.tailBuf).at,
			(p, j, slack) => {
				const R = rs[j] + slack;
				const w = sim.hull.ballOut(p, R, among);
				const pw: V3 = w ? [p[0] + w[0], p[1] + w[1], p[2] + w[2]] : p;
				// (Up on a raised place its plate is in `ballOut`; else the ground under it is its floor.)
				const o = pushOut(pw, R, others, sim.hull.levelAt(pw[0], pw[1], pw[2]) ? null : floorUnder(pw[0], pw[2], R));
				const d = w ? (o ? [w[0] + o[0], w[1] + o[1], w[2] + o[2]] as V3 : w) : o;
				// (Its root's two bones are against its rump: kept out of its own body from the second length on.)
				if (j < tailOwnFrom()) return d;
				const q: V3 = d ? [p[0] + d[0], p[1] + d[1], p[2] + d[2]] : p;
				const e = pushOut(q, R, own, null);
				return e ? (d ? [d[0] + e[0], d[1] + e[1], d[2] + e[2]] : e) : d;
			},
			among.length > 0 || robot,
			Math.hypot(tb[0] - this.tBase[0], tb[1] - this.tBase[1], tb[2] - this.tBase[2]),
			// (With truly no room to lie behind it or beside it, it is held up: a brush over its back.)
			[[clamp(pose.tailYaw[0], -0.5, 0.5), ...TAIL_UP.slice(1)]],
		);
		this.tBase = tb;
		this.tHead = hH;
		if (th) {
			pose.tailYaw = [th[0], th[1], th[2]];
			pose.tailUp = [th[3], th[4], th[5]];
		}
		this.tailBalls = (tail.pts ?? []).map((p, j) => ({ p, r: rs[j] }));
	}
	override get tall(): number {
		return 0.6;
	}
	/**
	 * Its blinks: one every three to seven seconds, never on a beat, now and then two together; settled (down and
	 * still, nothing to do) most are slow, the lids taking half a second. (From the second, not its die: a blink
	 * changes nothing it does.)
	 */
	protected override blinkGap(t: number): [number, number] {
		const h = (k: number) => {
			const x = Math.sin(t * 12.9898 + k * 78.233) * 43758.5453;
			return x - Math.floor(x);
		};
		const settled = this.posture !== 'sit' && this.posture !== 'lie' ? false : this.mover.still && !this.act;
		return [t + (h(1) < 0.15 ? 0.14 : 3 + 4 * h(2)), settled && h(3) < 0.6 ? 0.5 : 0.16];
	}
	posture: Posture = 'sit';
	asleep = false;
	pose: FoxPose;
	/** How fast it is going, for the flame: metres a second, eased. */
	pace = 0;
	private rollH = 0;
	/** Which way it curls: 1 the head to its left. */
	side = 1;
	private sp = {
		// (Under-damped a little: it sits and lies down with a small settle.)
		sit: new Spring(1, 2.0, 0.7),
		lie: new Spring(0, 1.45, 0.68),
		curl: new Spring(0, 1.1, 0.9),
		bow: new Spring(0, 2.4, 0.6),
		hunker: new Spring(0, 2.6, 0.65),
		hy: new Spring(0, 2.3, 0.75),
		hp: new Spring(0, 2.6, 0.7),
		hr: new Spring(0, 2.6, 0.55),
		neck: new Spring(0.85, 1.7, 0.8),
		bend: new Spring(0, 1.5, 0.85),
		jaw: new Spring(0, 3, 0.8),
		fluff: new Spring(1, 3, 0.45),
		ty: [new Spring(0, 1.8, 0.55), new Spring(0, 1.5, 0.48), new Spring(0, 1.3, 0.42)],
		tu: [new Spring(0, 2.0, 0.6), new Spring(0, 1.7, 0.5), new Spring(0, 1.5, 0.45)],
		ear: [new Spring(0, 5, 0.6), new Spring(0, 5, 0.6), new Spring(0, 4, 0.7), new Spring(0, 4, 0.7)],
	};
	private gaitBlend = 0;
	private lagH: [number, number, number];
	private bobF = 0;
	private bobH = 0;
	private roll = 0;
	private rise0 = 0;
	/** How far it is reared up on its hind legs (rig.ts `FoxPose.rear`), eased. */
	private rear0 = 0;
	/** When it last went after a bird perched out of reach (`birdPart`), and which bird. */
	private birdLast = -1e9;
	private birdAt: 0 | 1 = 0;
	/** When it last chased the squirrel (`chasePart`); whether it is at that now (`chasing`), and running after it (`chaseOn`). */
	private chaseLast = -1e9;
	chasing = false;
	chaseOn = false;
	/** When it last stalked a bird on the ground (`stalkPart`), and whether it is at it now. */
	private stalkLast = -1e9;
	stalkOn = false;
	/** How long its leap in the air lasts (the paws' swing in it): a pounce's, or a dash's bound. */
	private airDur: number = POUNCE.air;
	private effort = 0;
	private breathT = 0;
	private flick = 0;
	private glanceAt = 1;
	private airborne = false;
	/** Since it last came down from a jump (`jump`): its hind paws, tucked in the air, come down `JUMP.tuck` after the fore. */
	private landT = Infinity;
	private wasDown = [true, true, true, true];
	/** Where the end of its tail has lately been (the newest first): the flame's sparks hang there when it trots. */
	wake: P2[] = [];
	/** Its tail flame's size: 1, smaller in the rain. */
	flame = 1;
	/** Lying close and curled round, as it does to watch the rain. */
	snug = false;

	/** Made at `at`, as `posture` has it (`Sim`'s `Starts`): its first poses made there (`placing`). */
	constructor(sim: Sim, at: Spot, posture: Posture) {
		super(sim, { r: FX.radius, top: 2.2, accel: 3.2, decel: 4.5, omega: 4.6, alpha: 26, burst: STALK.burst }, at, FX.feet, 23);
		this.posture = posture;
		this.lagH = [at.face, at.face, at.face];
		this.pose = this.makePose(DT);
		for (let i = 0; i < 120; i++) this.pose = this.makePose(DT);
		this.placing = false;
	}
	other(): Walker {
		return this.sim.robot;
	}
	get awake() {
		return !this.asleep && this.posture !== 'curl';
	}
	get yields() {
		// (Not up on its hind legs at a bird either: the robot goes round, or waits the few seconds.)
		return !this.ready && !this.inScene && this.sim.story.phase !== 'run' && !this.mover.leaping && this.act !== 'rearUp' && this.mover.level === 0;
	}
	/** A moment with a voice begins now (`FoxAct`): told to the ear, which plays it on the act's clock. */
	private voice(act: FoxAct, dur: number, strength = 1, time = this.sim.time) {
		this.sim.emit({ kind: 'fox', act, dur, x: this.mover.x, z: this.mover.z, time, strength });
	}
	override *play(name: string, dur: number): Run {
		if (FOX_ACTS.has(name)) this.voice(name as FoxAct, dur);
		yield* super.play(name, dur);
	}
	override hold(name: string, dur = 1e9) {
		// The fire catching: a start (the pose's first quarter second), ears flat.
		if (name === 'fluff' && this.act !== name) this.voice('flinch', 0.5);
		super.hold(name, dur);
	}
	/** The sky's flash it last answered, and the breath it last told (asleep). */
	private flashSeen = -1e9;
	private breathTold = 0;
	/**
	 * The moments the pose makes by itself: a flinch at the sky's flash (the pose ducks 0.12 s after it, less asleep);
	 * each breath asleep, told as the chest is at its lowest (the pose's `breath` is a sine of `breathT`).
	 */
	private voiceOwn() {
		const sim = this.sim;
		if (sim.flashAt !== this.flashSeen) {
			this.flashSeen = sim.flashAt;
			if (sim.time - sim.flashAt < 0.1) this.voice('flinch', 0.5, this.asleep ? 0.4 : 1, sim.flashAt);
		}
		const n = Math.floor(this.breathT + 0.25);
		if (n !== this.breathTold) {
			this.breathTold = n;
			if (this.asleep) this.voice('breath', 1 / SLEEP_BREATH);
		}
	}

	private aim: V3 = [0, 0, 0];
	private aimW = 0;
	/** In the middle of a leap nothing can call it away: what would have is kept until it lands. */
	private waiting: { first?: Run } | null = null;
	interrupt(first?: Run) {
		if (this.airborne) this.waiting = { first };
		else {
			// (Called away from a bird (a press, a poke, the rain): the robot it held still is let go.)
			if (this.sim.birdHold > this.sim.time) this.sim.birdHold = -1;
			this.chaseOn = false;
			this.chasing = false;
			this.stalkOn = false;
			// (Called away with its paw in the robot's hands: it keeps still, the paw held out and its head down out of the
			// way, while the robot lets go and rises (`Robot.interrupt`); only then up.)
			if (this.act === 'pawOut' && this.averted > 0.1) {
				const self = this;
				const sim = this.sim;
				const then = first;
				const [t0, d0] = [this.actT, this.actDur];
				first = (function* (): Run {
					const until = sim.time + ROBOT_ACTS.pawLet.dur;
					self.act = 'pawOut';
					self.actT = t0;
					self.actDur = d0;
					while (sim.time < until) yield;
					self.act = '';
					if (then) yield* then;
				})();
			}
			// (Called away up on the machine: down first, the way it came, from wherever it is up there.)
			super.interrupt(this.mover.level ? this.downFirst(first) : first);
		}
	}
	/**
	 * Which side its tail lies round to when it sits or lies (and which way it curls): the side where the tail,
	 * laid on the ground as it will be, is in nothing; the one it has if both do.
	 */
	private fitSide(): number {
		const sim = this.sim;
		const m = this.mover;
		const rm = this.robotNear;
		const deck = this.deck;
		const low = deck.solids.filter((s) => s.h > (m.level ? topAt(m.level, s.x, s.z) : FLOOR) + 0.02 && solidDist(s, m.x, m.z) < 1.0);
		const near = low.filter(deck.tall);
		const base = foxBones(this.pose, this.tailScratch);
		const into = (side: number) => {
			let sum = 0;
			for (const ty of [[-0.75, -0.85, -0.6], [-1.0, -1.0, -0.85]])
				tailPoints(base.tailBase, base.hipsH, ty.map((a) => side * a), [-0.1, 0, 0]).forEach((p, k) => {
					for (const s of near) sum += Math.max(0, TAIL_RS[k] + 0.03 - solidDist(s, p[0], p[2]));
					sum += Math.max(0, TAIL_RS[k] + BARREL_R + 0.1 - Math.hypot(p[0] - rm.x, p[2] - rm.z));
				});
			// (And its head, which curled up lies round to the other side of it.)
			const hx = m.x + 0.34 * Math.cos(m.h) - side * 0.25 * Math.sin(m.h);
			const hz = m.z - 0.34 * Math.sin(m.h) - side * 0.25 * Math.cos(m.h);
			for (const s of low) sum += Math.max(0, 0.12 - solidDist(s, hx, hz));
			return sum;
		};
		// (A tail that has already been pushed well round to one side stays on it: it does not cross under the body.)
		// (Round to a side by all its joints together: bent sharp at the second with the root straight, backed up to a
		// wall, it lies as far round as one swung from the root. And the further round it lies, the surer it stays.)
		const lat = this.tailLies();
		// (Carried round to one side as it stands, for want of room behind it: that is the side. To lie the other
		// way it would have to cross behind its rump, where the wall is.)
		if (this.tailWay === this.tailWay && this.tailWay !== 0 && Math.sign(lat) === Math.sign(this.tailWay)) return -Math.sign(this.tailWay);
		const lies = Math.abs(lat) > 0.05 ? -Math.sign(lat) : 0;
		const cost = (side: number) => into(side) + (lies === -side ? (Math.abs(lat) > 0.12 ? 0.2 : 0.04) : 0);
		const here = cost(this.side);
		return here > 0 && cost(-this.side) < here - 0.01 ? -this.side : this.side;
	}
	/** Goes from the posture it is in to `to`, by way of the ones between. */
	*settle(to: Posture): Run {
		let i = ORDER.indexOf(this.posture);
		const j = ORDER.indexOf(to);
		while (i !== j) {
			i += j > i ? 1 : -1;
			// (Not down onto a lump: sitting, lying or curled, its paws rest where that posture puts them, and are not
			// stepped off what is under them as a walking paw is. Where one would rest on a lump, it stays as it is.)
			if (ORDER[i] !== 'stand' && i > ORDER.indexOf(this.posture) && !this.pawsRest(ORDER[i])) return;
			const from = this.posture;
			if (from === 'stand' && !this.sim.plant.tail) this.side = this.fitSide();
			this.posture = ORDER[i];
			if (this.posture !== 'curl') this.asleep = false;
			const slow = from === 'curl' || this.posture === 'curl' ? 1.0 : from === 'lie' || this.posture === 'lie' ? 0.75 : 0.5;
			yield* this.wait(slow);
			// Let the paws find their new places before the next change.
			let guard = 0;
			while (!this.stepper.settled && guard++ < 90) yield;
		}
	}
	/** Whether each paw, where `to` rests it from where it is now, is off every lump and root (a paw's breadth clear). */
	private pawsRest(to: Posture): boolean {
		const m = this.mover;
		return HOMES[to].every(([fwd, side]) => {
			const [x, z] = placeOf({ x: m.x, z: m.z, h: m.h, vx: 0, vz: 0, omega: 0 }, fwd, side);
			return this.deck.lows.at(x, z) > 0.04;
		});
	}
	*rise(): Run {
		this.snug = false;
		if (this.posture !== 'stand') yield* this.settle('stand');
	}
	/**
	 * Full puddles, and what the robot has laid out or stood in the open grass (projects.ts `worksSoft(sim, true)`: the
	 * spinner's mast once planted and parts laid out, without disturbing the fox's ways round the stone's starting parts;
	 * the feeder post is already in `SOLIDS`): it goes round them when it can.
	 */
	protected soft(): Disc[] {
		const out: Disc[] = worksSoft(this.sim, true);
		if (this.sim.wx.pool < 0.3) return out;
		for (const h of POOLS) {
			const f = Math.sqrt(fillOf(h, this.sim.wx.pool));
			if (f < 0.3) continue;
			const n = Math.max(1, Math.round((h.rx - h.rz) / h.rz));
			for (let k = -n; k <= n; k++) out.push({ x: h.x + (k / n) * (h.rx - h.rz) * f * Math.cos(h.yaw), z: h.z - (k / n) * (h.rx - h.rz) * f * Math.sin(h.yaw), r: h.rz * f + 0.1 });
		}
		return out;
	}

	*life(): Run {
		const sim = this.sim;
		for (;;) {
			// (Up on the machine with nothing to do there: down, before anything else.)
			if (this.mover.level) {
				yield* this.climb(0);
				yield;
				continue;
			}
			if (sim.story.phase !== 'none' && !sim.story.foxDone) {
				yield* this.storyPart();
				yield;
				continue;
			}
			if (sim.storm && sim.fireLit) {
				yield* this.stormPart();
				yield;
				continue;
			}
			if (sim.isNight) {
				yield* this.nightPart();
				yield;
				continue;
			}
			if (sim.raining) {
				yield* this.shelterPart();
				yield;
				continue;
			}
			const left = sim.untilGather;
			const k = this.r();
			const robotOut = !sim.robot.mover.still || Math.hypot(sim.robot.mover.x - SPOTS.terminal.x, sim.robot.mover.z - SPOTS.terminal.z) > 0.8;
			// (The thorn's bandage worn its while: off with it, between one thing and the next, never cutting one short.)
			if (sim.thorn.worn && sim.time > sim.thorn.offAt) yield* this.bandageOff();
			// (Up the machine now and then, days apart; off exploring up the meadow on about half the mornings it is free to.)
			else if (!this.findsAhead && this.climbMay(false) && this.r() < ROOF.odds) yield* this.roofOuting();
			else if (this.mayRoam && (this.findsAhead || this.r() < 0.55)) yield* this.explore();
			// (The robot about to feed the tit: it sits back and watches, `Sim.palmKeep` off.)
			else if (sim.palmKeep()) yield* this.sitBy(3 + 3 * this.r());
			else if (robotOut && k < 0.6) yield* this.follow(5 + 4 * this.r());
			else if (k < 0.2 && left > 20) yield* this.nap(8 + 6 * this.r());
			else if (k < 0.48 && left > 13 && sim.night < 0.3) yield* this.watchFly();
			else if (k < 0.72 && left > 9) yield* this.sniffAbout(1 + Math.floor(this.r() * 2.2));
			else yield* this.sitBy(3.5 + 5 * this.r());
			yield;
		}
	}
	/** No part in a fire story is waiting for it. */
	get calm() {
		return this.sim.story.phase === 'none' || this.sim.story.foxDone;
	}
	/** After a bird (`birdPart`): the robot's quiet spells keep off while it is. */
	get stalking(): boolean {
		return this.sim.birdHold > this.sim.time || this.stalkOn;
	}

	/** Sits and looks about for `sec` seconds: at the robot, at what flies, at the pointer; a yawn, an ear turned. */
	*idleSit(sec: number, posture: Posture = 'sit'): Run {
		yield* this.settle(posture);
		const until = this.sim.time + sec;
		while (this.sim.time < until) {
			if (!this.calm && !this.ready) return;
			// (Too near the robot as it comes to feed the tit: up, to sit back (`sitBy`, `follow`). A step first, so a
			// caller that sits again at once does not go round without one.)
			const rm = this.sim.robot.mover;
			if (Math.hypot(rm.x - this.mover.x, rm.z - this.mover.z) < this.sim.palmKeep()) {
				yield;
				return;
			}
			const bird = this.sim.birdSight();
			if (bird) this.look(bird, 0.4);
			const k = this.r();
			if (k < 0.006) yield* this.play('yawn', 1.9);
			else if (k < 0.01) yield* this.play('scratchEar', 1.4);
			else yield;
		}
	}
	*sitBy(sec: number): Run {
		const s = this.sim.besideRobot(this);
		if (s && !(Math.hypot(s.x - this.mover.x, s.z - this.mover.z) < 0.25)) {
			const far = Math.hypot(s.x - this.mover.x, s.z - this.mover.z);
			if (!(yield* this.goTo(s.x, s.z, s.face, far > 2.2 ? 1.5 : 0.6))) {
				yield* this.idleSit(1.5);
				return;
			}
		}
		this.count('sitBy');
		yield* this.idleSit(sec);
	}
	/** Trots after the robot while it is out, and sits to watch when it stops. */
	*follow(sec: number): Run {
		const sim = this.sim;
		const until = sim.time + sec;
		this.count('follow');
		while (sim.time < until && this.calm) {
			const s = sim.besideRobot(this);
			if (!s) {
				yield* this.idleSit(1);
				continue;
			}
			const far = Math.hypot(s.x - this.mover.x, s.z - this.mover.z);
			if (far < 0.45) {
				// Near enough: sit and watch what it does.
				const rm = sim.robot.mover;
				if (this.posture !== 'sit') {
					yield* this.turnTo(headingOf(rm.x - this.mover.x, rm.z - this.mover.z));
					yield* this.settle('sit');
				}
				this.look([rm.x, 0.9, rm.z], 0.6);
				yield;
				continue;
			}
			yield* this.rise();
			const p = this.plan(s.x, s.z, sim.robot.mover.still);
			if (!p) {
				yield* this.idleSit(1.2);
				continue;
			}
			this.mover.go(p, s.face, far > 1.8 ? 1.45 : 0.62);
			// Walk a while on this plan, then look again where the robot has got to.
			const again = sim.time + 0.7;
			while (!this.mover.arrived && sim.time < again && this.mover.blocked < 0.5) yield;
			if (this.mover.blocked >= 0.5) {
				this.mover.halt();
				yield* this.wait(0.4);
			}
		}
		this.mover.halt();
	}
	/** To the warm slab: down, curled, asleep; then up with a stretch, a yawn and a shake. */
	*nap(sec: number, at: Spot = SPOTS.warm): Run {
		if (!this.open(at) || !(yield* this.goTo(at.x, at.z, at.face, 0.6))) {
			yield* this.idleSit(2);
			return;
		}
		this.count('nap');
		// Round once, the way they do, before lying down.
		yield* this.turnTo(at.face + 2.1);
		yield* this.turnTo(at.face + 4.2);
		yield* this.turnTo(at.face);
		yield* this.settle('lie');
		yield* this.play('yawn', 1.9);
		yield* this.settle('curl');
		this.asleep = true;
		const until = this.sim.time + sec;
		while (this.sim.time < until && !this.sim.isNight) yield;
		yield* this.wakeUp();
	}
	*wakeUp(): Run {
		this.asleep = false;
		yield* this.settle('lie');
		yield* this.wait(0.5);
		yield* this.settle('stand');
		yield* this.play('stretch', 2.3);
		if (this.r() < 0.7) yield* this.play('yawn', 1.8);
		yield* this.play('shake', 1.0);
	}
	/** Goes to where the butterfly plays, watches it, and now and then pounces. */
	*watchFly(): Run {
		const sim = this.sim;
		const s = SPOTS.watch;
		if (!this.open(s) || !(yield* this.goTo(s.x, s.z, s.face, 0.62))) {
			yield* this.idleSit(2);
			return;
		}
		this.count('watchFly');
		yield* this.settle('sit');
		const until = sim.time + 5 + 4 * this.r();
		let pounced = false;
		while (sim.time < until && this.calm) {
			const f = sim.fly;
			this.look([f.x, f.y, f.z], 0.4);
			const dx = f.x - this.mover.x;
			const dz = f.z - this.mover.z;
			const d = Math.hypot(dx, dz);
			if (!pounced && sim.time > until - 6 && d > 0.75 && d < 1.3 && f.y < 0.55 && this.r() < 0.05) {
				// Is there room to land? Every step of the jump must be free.
				const h = headingOf(dx, dz);
				const dir = dirOf(h);
				const jump = Math.min(0.8, d - 0.3);
				if (this.roomToPounce(dir, jump)) {
					pounced = true;
					if (!(yield* this.pounce(h, jump, () => (sim.fly.flee = 2.5)))) return;
					// Missed. It looks up after it.
					this.look([sim.fly.x, sim.fly.y, sim.fly.z], 1.6);
					yield* this.wait(1.2);
					yield* this.settle('sit');
				}
			}
			yield;
		}
	}
	/**
	 * A bird perched in sight, up out of reach, now and then (`Sim.direct` asks twice a second, as for a scene; a few
	 * times an hour of the page, never two within ten minutes): one at home on its perch, not far off, where the fox
	 * can stand to rear at it, and only when the whole of it fits: the bird sits on till the fox stirs it, the robot is
	 * free to keep still for it, and there is that long before the story (`seconds`, the estimate the robot holds still
	 * for: `Sim.birdHold`). Begun, nothing cuts it off: so it is never begun where something would. Which, or null.
	 */
	birdWanted(): { i: 0 | 1; spot: Spot; seconds: number } | null {
		const sim = this.sim;
		// (Asked for, `--scene bird@second`: at the first bird at home that fits, wherever it is.)
		const asked = sim.birdAsked <= sim.time;
		const rb = sim.robot;
		const left = sim.untilGather;
		// (The robot need not be standing: it stops where it is to watch, `Robot.watchBird`. The fox is out and about,
		// not asleep, not out exploring, not in the air, not at its own story or a scene.)
		if (left < 12 || !rb.calm || rb.inScene || rb.holding || sim.scene.name || !this.calm || this.inScene || !this.awake || this.asleep || this.roaming || this.airborne || sim.raining || sim.storm) return null;
		if (!asked && (sim.time - this.birdLast < 600 || sim.night > 0.3 || this.r() > 0.15)) return null;
		const m = this.mover;
		const home = ([0, 1] as const).filter((i) => asked || Math.hypot(PLACES.perches[i].at[0] - m.x, PLACES.perches[i].at[2] - m.z) < 4.2);
		if (!home.length) return null;
		const i = home[Math.floor(this.r() * home.length)];
		const spot = sim.birdSpot(i, this);
		if (!spot) return null;
		// (The walk there at its own pace, the creep the last metre, a second or two of settling and turning.)
		const far = Math.hypot(spot.x - m.x, spot.z - m.z);
		const walk = far > 1.4 ? (1.4 * (far - 1)) / (far > 2.5 ? 1.3 : 0.62) : 0;
		const seconds = walk + (1.2 * Math.min(far, 1)) / BIRD_CREEP.speed + 2 + EXCITED.dur + REAR.dur + HOPEFUL.dur;
		// (The bird sits till the second spring has stirred it: it does not fly off from under the fox's nose by itself.)
		if (left < seconds + 1.5 || sim.birdSitsFor(i) < seconds - HOPEFUL.dur - (REAR.dur - REAR.stir) + 1) return null;
		return { i, spot, seconds };
	}
	/**
	 * A bird up on its perch (the wire's, the rail's), out of reach: it freezes at the sight of it, ears up, the tail
	 * high and going; creeps under it, low; springs up at it twice on its hind legs, the fore legs reaching up and out,
	 * and drops back; at the second the bird, unbothered, hops along its perch or flutters up higher and settles (`Sim.stirBird`); down again, one more
	 * hopeful look up; then sits staring up at it, the tail swishing, or trots off about its business.
	 */
	*birdPart({ i, spot: s, seconds }: { i: 0 | 1; spot: Spot; seconds: number }): Run {
		const sim = this.sim;
		const m = this.mover;
		this.birdLast = sim.time;
		this.count('bird');
		this.birdAt = i;
		// The robot keeps still meanwhile (and watches), and no scene starts: nothing walks through it.
		sim.birdHold = sim.time + seconds;
		sim.robot.interrupt(sim.robot.watchBird(i));
		// (From further off it goes about its business that way first, at its own pace: the creep is the last metre.)
		const far = Math.hypot(s.x - m.x, s.z - m.z);
		if (far > 1.4) {
			const ax = s.x + ((m.x - s.x) * 1) / far;
			const az = s.z + ((m.z - s.z) * 1) / far;
			if (this.grid.open(ax, az) && !(yield* this.goTo(ax, az, null, far > 2.5 ? 1.3 : 0.62))) return void (sim.birdHold = -1);
		}
		yield* this.settle('stand');
		const p = sim.birdHead(i);
		yield* this.turnTo(headingOf(p[0] - m.x, p[2] - m.z));
		yield* this.play('excited', EXCITED.dur);
		// (An asked one is done once begun: one called away before this, by the robot coming by, is tried again.)
		sim.birdAsked = Infinity;
		this.hold('creep');
		if (!(yield* this.goTo(s.x, s.z, s.face, BIRD_CREEP.speed))) return void (sim.birdHold = -1);
		const q = sim.birdHead(i);
		yield* this.turnTo(headingOf(q[0] - m.x, q[2] - m.z));
		// Up at it, its moments told as they come: up, each hop; and the bird stirs.
		const marks = ([...REAR.springs.flatMap((h) => [[h, 'rear'], [h, 'hop']] as const), [REAR.stir, 'stir']] as const).slice().sort((a, b) => a[0] - b[0]);
		this.hold('rearUp');
		const t0 = sim.time;
		let told = 0;
		while (sim.time - t0 < REAR.dur) {
			for (; told < marks.length && sim.time - t0 >= marks[told][0]; told++) {
				const what = marks[told][1];
				if (what === 'rear') this.voice('rear', REAR.lunge + REAR.top + REAR.drop);
				else if (what === 'hop') this.voice('hop', REAR.hopAir);
				else sim.stirBird(i, [m.x, 0, m.z]);
			}
			yield;
		}
		yield* this.play('hopeful', HOPEFUL.dur);
		sim.birdHold = -1;
		if (this.r() < 0.55 && sim.untilGather > 8) {
			yield* this.settle('sit');
			this.hold('gazeUp');
			yield* this.wait(3 + 3 * this.r());
		}
		this.rest();
	}
	/**
	 * The squirrel down on the ground and in sight, now and then (`Sim.direct` asks twice a second; foxacts.ts `CHASE`):
	 * the fox out and about on the ground, not asleep or out exploring, not at a scene, with time before the story; the
	 * squirrel there and not yet put up. One asked for (`chase@second`, squirrel.ts `SQ_ASKS`) at the first chance.
	 */
	chaseWanted(): boolean {
		const sim = this.sim;
		if (!this.huntMay(12) || this.mover.level !== 0 || sim.raining) return false;
		const sq = sim.squirrel;
		const now = sq.at(sim.time);
		if (now.where !== 'ground' || sq.fled) return false;
		const d = Math.hypot(now.p[0] - this.mover.x, now.p[2] - this.mover.z);
		// (One asked for: from wherever it is, the first chance it has a way at it.)
		if (sim.chaseAsked <= sim.time) return d >= CHASE.near && !!this.chaseWay([now.p[0], now.p[2]]);
		if (d > CHASE.far || d < CHASE.near) return false;
		// (Its own draws, `Sim.chaseR`: asking twice a second leaves the fox's other chances as they were.)
		return sim.time - this.chaseLast >= CHASE.gap && sim.chaseR() < CHASE.odds && !!this.chaseWay([now.p[0], now.p[2]]);
	}
	/** Its way at a run toward `at`, to `CHASE.under` short of it, round the robot (`wayNear`); null if there is none. */
	private chaseWay(at: P2): P2[] | null {
		const m = this.mover;
		const d = Math.hypot(at[0] - m.x, at[1] - m.z);
		const k = Math.max(0, d - CHASE.under) / Math.max(d, 1e-6);
		return this.wayNear(m.x + (at[0] - m.x) * k, m.z + (at[1] - m.z) * k);
	}
	/**
	 * A way round the robot to the open ground nearest (x, z), or else to (x, z) itself (the nearest open ground may be
	 * tucked between the crates and a post, with no way in). Open ground first: stopped where it may not stand, it would
	 * find no way on from there.
	 */
	private wayNear(x: number, z: number): P2[] | null {
		const to = this.grid.snap(x, z, this.planDiscs(), 1.2);
		return (to && this.plan(to[0], to[1], true)) || this.plan(x, z, true);
	}
	/**
	 * After the squirrel (`CHASE`): it freezes at the sight (`spot`), ears up, then goes for it flat out. The
	 * squirrel is away at once (squirrel.ts `Squirrel.threats`, `bolt`), up the ladder to the rail or onto the crates,
	 * or off into the wood, and scolds from up there, each burst with a flick of its tail. The fox pulls up under it,
	 * looks up hopeful, and sits watching it a while, or gives it up.
	 */
	*chasePart(): Run {
		const sim = this.sim;
		const sq = sim.squirrel;
		const m = this.mover;
		this.chaseLast = sim.time;
		sim.chaseAsked = Infinity;
		this.count('chase');
		this.chasing = true;
		const p1 = sq.at(sim.time).p;
		yield* this.settle('stand');
		yield* this.turnTo(headingOf(p1[0] - m.x, p1[2] - m.z));
		yield* this.play('spot', CHASE.spot);
		// (Then round the way it will go before it is off: a standing start into a turn at a run flings the tail.)
		const p2 = sq.at(sim.time).p;
		const lead = this.chaseWay([p2[0], p2[2]])?.find((q) => Math.hypot(q[0] - m.x, q[1] - m.z) > 0.3);
		if (lead) yield* this.turnTo(headingOf(lead[0] - m.x, lead[1] - m.z));
		// (Off after it now: the squirrel sees it go, squirrel.ts `SQ_CHASED`.)
		this.chaseOn = true;
		// (Aimed again as it goes, at where it is, or where it left the ground: short of that, and of it. A new way only
		// for an end moved on, and from where it is on, not the grid's point by it: a kink at a run jerks it, and its tail.)
		const t0 = sim.time;
		let aim: P2 | null = null;
		let aimed = -Infinity;
		let end: P2 | null = null;
		while (sim.time - t0 < CHASE.most) {
			const now = sq.at(sim.time);
			if (now.where === 'gone') break;
			if (now.where === 'ground') aim = [now.p[0], now.p[2]];
			if (!aim) break;
			const d = Math.hypot(aim[0] - m.x, aim[1] - m.z);
			if (d < CHASE.under + 0.05 || Math.hypot(now.p[0] - m.x, now.p[2] - m.z) < CHASE.keep) break;
			if (sim.time - aimed >= CHASE.aim) {
				aimed = sim.time;
				const way = this.chaseWay(aim);
				if (!way) break;
				const to = way[way.length - 1];
				if (!end || Math.hypot(to[0] - end[0], to[1] - end[1]) > 0.3) {
					end = to;
					const on = way.findIndex((q, i) => i > 0 && Math.hypot(q[0] - m.x, q[1] - m.z) > 0.3);
					m.go(on > 1 ? [[m.x, m.z], ...way.slice(on)] : way, null, CHASE.speed);
				}
			}
			yield;
		}
		m.halt();
		while (!m.still) yield;
		// (After it up there, or where it went into the wood.)
		const up = sq.at(sim.time);
		yield* this.turnTo(headingOf(up.p[0] - m.x, up.p[2] - m.z));
		yield* this.play('hopeful', HOPEFUL.dur);
		this.chaseOn = false;
		this.chasing = false;
		if (sq.at(sim.time).where !== 'gone' && this.r() < CHASE.sit && sim.untilGather > 8) {
			yield* this.settle('sit');
			this.hold('gazeUp');
			yield* this.wait(CHASE.watch[0] + (CHASE.watch[1] - CHASE.watch[0]) * this.r());
		}
		this.rest();
	}
	/**
	 * Whether the fox may start after something now (a bird to stalk, `stalkWanted`; the squirrel to chase): `room`
	 * seconds before the story at least, no scene, no storm; the fox calm, awake, not asleep, out exploring or in the air.
	 * The one home for these: each hunt adds only its own.
	 */
	huntMay(room: number): boolean {
		const sim = this.sim;
		return sim.untilGather >= room && !sim.scene.name && !sim.storm && this.calm && !this.inScene && this.awake && !this.asleep && !this.roaming && !this.airborne;
	}
	/**
	 * A bird on the ground to stalk now (birds.ts `groundBirds`)? (`Sim.direct` asks twice a second, as for a scene.)
	 * By day, the fox free and awake, no scene, the robot in no quiet spell, `STALK.room` seconds before the story at least; the
	 * nearest bird `STALK.far` metres off at most and outside the distance it would go at with its head up. Now and then
	 * (`STALK.gap`, `STALK.odds`); one asked for (`stalk@second`) at the first bird on the ground. Which, or null.
	 */
	stalkWanted(): { i: 0 | 1 } | null {
		const sim = this.sim;
		const asked = sim.stalkAsked <= sim.time;
		if (!this.huntMay(STALK.room) || sim.isNight || sim.robotSpell) return null;
		// (Its own draws, `Sim.stalkR`: asking twice a second leaves the fox's other chances as they were.)
		if (!asked && (sim.time - this.stalkLast < STALK.gap || sim.stalkR() > STALK.odds)) return null;
		const m = this.mover;
		const near = groundBirds(sim.time, sim.wx.wetAt, sim.birdMoves)
			.map((g) => ({ i: g.i, d: Math.hypot(g.x - m.x, g.z - m.z) }))
			.filter(({ i, d }) => d > birdFid(i, 1) + 0.1 && (asked || d < STALK.far))
			.sort((a, b) => a.d - b.d)[0];
		return near ? { i: near.i ? 1 : 0 } : null;
	}
	/**
	 * The stalk of a bird on the ground (`STALK`): round to it and down low; creeping while its head is down, frozen
	 * mid-step while it is up; at the edge of where it would go, the haunches wiggling, then the dash, bounds straight at
	 * where it was. The bird goes (the Sim flushes it, `Sim.stepBirds`); still near, it snaps and swipes up after it;
	 * then a skid, a look up after it, and a huff, or it sits staring up while the bird scolds. A bird that looks up
	 * while it is too near goes early (sometimes the fox dashes after it all the same, too late); one that goes about
	 * its own business leaves it stood looking.
	 */
	*stalkPart({ i }: { i: 0 | 1 }): Run {
		const sim = this.sim;
		const m = this.mover;
		this.stalkLast = sim.time;
		sim.stalkAsked = Infinity;
		this.count('stalk');
		this.stalkOn = true;
		this.low = true;
		this.birdAt = i;
		const bird = () => groundBirds(sim.time, sim.wx.wetAt, sim.birdMoves).find((g) => g.i === i) ?? null;
		const flushed = () => sim.birdMoves.some((mv) => mv.bird === i && mv.kind === 'flush' && mv.at > sim.time - 0.6);
		yield* this.rise();
		let b = bird();
		if (!b) return void (this.stalkOn = false);
		yield* this.turnTo(headingOf(b.x - m.x, b.z - m.z));
		this.voice('stalk', 1);
		this.lowFrom = sim.time;
		this.hold('stalk');
		let frozen = false;
		let how: 'gone' | 'early' | 'dash' = 'gone';
		// (How near it means to get before the dash, as a share of where the bird would go at a fox stood up: right in,
		// low as it is, or only part of the way.)
		// Right in, it waits just outside where the bird would go with its head up, and goes the moment it is down.
		const close = this.r() < STALK.inOdds;
		const near = close ? STALK.low : STALK.low + (1 - STALK.low) * (0.4 + 0.6 * this.r());
		let aim: P2 = [b.x, b.z];
		const until = sim.time + 30;
		// (A hop or a flutter takes it off the ground a moment: gone is off it for longer.)
		let lost = -1;
		// (Where the bird was a step ago: one on the run is not looking about.)
		let was: P2 = [b.x, b.z];
		for (;;) {
			b = bird();
			if (!b) {
				if (flushed()) {
					how = 'early';
					break;
				}
				if (lost < 0) lost = sim.time;
				if (sim.time - lost > 1) break;
				m.halt();
				yield;
				continue;
			}
			lost = -1;
			const runs = Math.hypot(b.x - was[0], b.z - was[1]) > STALK.runs * DT;
			was = [b.x, b.z];
			aim = [b.x, b.z];
			const d = Math.hypot(b.x - m.x, b.z - m.z);
			// (It goes from just outside where the bird would go as it is now: nearer while its head is down.)
			const stop = birdFid(i, close ? 1 : b.headUp) * near + STALK.margin;
			const there = d < stop + 0.03;
			if (there && (!close || b.headUp < STALK.freezeAt)) {
				how = 'dash';
				break;
			}
			if (sim.time > until || sim.untilGather < 4 || m.blocked > 1) break;
			// (Frozen while its head is up and the fox is in its sight, within `STALK.wary` of where it would go with its head
			// up and not on the run, or there and waiting for its head to go down; behind it, further off, or while it runs,
			// the creep goes on.)
			const watched = b.headUp > STALK.freezeAt && !runs && d < birdFid(i, 1) * STALK.wary && Math.abs(turnTo(b.heading, headingOf(m.x - b.x, m.z - b.z))) < STALK.view;
			if (there || watched) {
				if (!frozen) {
					// (Stock still at once, the paw that was coming forward held up where it was.)
					frozen = true;
					m.halt();
					const ft = this.stepper.feet;
					this.freezePaw = ft[0].swing >= ft[1].swing ? 0 : 1;
					this.voice('freeze', 0.5);
					this.hold('freeze');
				}
			} else {
				if (frozen) {
					frozen = false;
					this.hold('stalk');
				}
				// (Half a metre at a time along its way to it (round what is between), to where it would stop.)
				if (!m.path || sim.tick % 15 === 0) {
					const way = this.plan(b.x, b.z, true) ?? this.plan(b.x, b.z, false);
					if (!way) break;
					const part = along(way, Math.min(0.5, d - stop));
					if (part.length > 1) m.go(part, null, STALK.creep);
				}
			}
			yield;
		}
		m.halt();
		if (how === 'dash') {
			yield* this.turnTo(this.legTo(aim, STALK.bound));
			const [lo, hi] = close ? STALK.shimmyIn : STALK.shimmy;
			const wig = lo + (hi - lo) * this.r();
			this.voice('shimmy', wig);
			// (The bird going meanwhile sets it off at once: after it all the same, too late, not wiggling on at the
			// empty grass first.)
			this.hold('shimmy', wig);
			yield* this.until(() => !bird(), wig);
			const now = bird();
			if (now) aim = [now.x, now.z];
			// (Gone about its own business meanwhile, to the feeder or a perch: there is nothing to dash at, and it is
			// left stood looking after it.)
			if (!now && !flushed()) how = 'gone';
			else if (!(yield* this.dash(aim, Infinity))) return;
		} else if (how === 'early' && this.r() < 0.5 && !(yield* this.dash(aim, 2 * STALK.bound))) return;
		if (how !== 'gone') {
			if (this.inReach(i)) yield* this.play('snap', STALK.snap);
			yield* this.play('skid', STALK.skid);
		}
		// (Then a look up after it, and a huff or a sit and stare: as long as the story leaves it.)
		if (sim.untilGather > 3) yield* this.play('hopeful', 1 + 0.6 * this.r());
		if (sim.untilGather < 2) {
			// (Nothing more: the story's gathering comes for it.)
		} else if (this.r() < 0.55) yield* this.play('huff', STALK.huff);
		else if (sim.untilGather > 8) {
			yield* this.settle('sit');
			this.hold('gazeUp');
			yield* this.wait(2.5 + 2 * this.r());
		}
		this.stalkOn = false;
		this.rest();
	}
	/**
	 * How far off a bird on the ground sees it, as a share of its flight distance (`Sim.stepBirds`): `STALK.low` while
	 * it stalks low (creeping, frozen, the shimmy), else 1 (the dash is seen at once).
	 */
	get seen(): number {
		return this.stalkOn && this.low ? STALK.low : 1;
	}
	/** Low and stalking (`seen`): from the stalk's start to its dash's first bound. */
	private low = false;
	/** The heading of the first `len` metres of its way to `to` (round what is between; straight, if there is none). */
	private legTo(to: P2, len: number): number {
		const m = this.mover;
		const way = this.plan(to[0], to[1], true) ?? this.plan(to[0], to[1], false);
		const p = way ? along(way, len) : [];
		const q = p.length > 1 ? p[p.length - 1] : to;
		return headingOf(q[0] - m.x, q[1] - m.z);
	}
	/** Bird `i`'s head within `STALK.snapReach` of the fox's (low and a little ahead, as it dashes): one to snap at. */
	private inReach(i: 0 | 1): boolean {
		const m = this.mover;
		const q = this.sim.birdHead(i);
		return Math.hypot(q[0] - (m.x + Math.cos(m.h) * 0.4), q[1] - 0.35, q[2] - (m.z - Math.sin(m.h) * 0.4)) < STALK.snapReach;
	}
	/** The fore paw it froze with held up (`freeze`): 0 or 1, the one that was swinging. */
	private freezePaw = 0;
	/** How far up that paw is (0..1): it comes up as it freezes and goes down again as it goes on, not dropped in a step. */
	private freezeUp = 0;
	/** When it went down low for a stalk: the crouch is held from then on, through each freeze and creep, not begun again. */
	private lowFrom = 0;
	/**
	 * The dash at a bird: bounds straight at `to` (`STALK.bound` each, told `dash` at each), at most `most` metres, a
	 * quarter metre short of it, while there is room (`roomToPounce`). False if something called it away in the air: it
	 * has gone to that instead, and the caller stops.
	 */
	private *dash(to: P2, most: number): Run<boolean> {
		const m = this.mover;
		yield* this.turnTo(this.legTo(to, STALK.bound));
		let left = Math.min(most, Math.hypot(to[0] - m.x, to[1] - m.z) - 0.25);
		this.hold('dash');
		this.airDur = STALK.boundAir;
		while (left > 0.1) {
			const jump = Math.min(STALK.bound, left);
			// (Each bound along its way to it, round what is between: a bend of a bound's turn at most.)
			const h = this.legTo(to, jump);
			if (Math.abs(turnTo(m.h, h)) > STALK.bend) break;
			m.h = h;
			if (!this.roomToPounce(dirOf(m.h), jump)) break;
			this.low = false;
			this.voice('dash', STALK.boundAir);
			this.actT = 0;
			m.leap(jump, STALK.boundAir);
			this.airborne = true;
			while (m.leaping) yield;
			this.airborne = false;
			this.stepper.feet.forEach((ft) => {
				ft.planted = true;
				ft.y = 0;
				ft.swing = 0;
			});
			left -= jump;
			// (Up and going within reach of it: it stops for the snap.)
			if (this.inReach(this.birdAt) && this.sim.birdHead(this.birdAt)[1] > 0.25) left = 0;
			if (this.waiting) {
				const w = this.waiting;
				this.waiting = null;
				this.stalkOn = false;
				super.interrupt(w.first);
				return false;
			}
		}
		return true;
	}
	/** Noses about: a few places, a sniff at each. */
	*sniffAbout(n: number): Run {
		this.count('sniff');
		for (let i = 0; i < n && this.calm; i++) {
			const p = this.sim.somewhere(this);
			if (!p) break;
			if (!(yield* this.goTo(p[0], p[1], null, 0.6))) continue;
			yield* this.play('sniff', 1.6 + 1.4 * this.r());
			if (this.r() < 0.4) yield* this.idleSit(1 + 1.5 * this.r(), 'stand');
		}
	}
	/**
	 * When it last set out exploring (`explore`) and when it last turned for home from an outing; the finds still ahead
	 * on this one (`going`); the finds it has been to, the latest last.
	 */
	private outAt = -1e9;
	private backAt = -1e9;
	/**
	 * When it last set out for the machine's top (`roofOuting`) and when it was last back down from there. (As if just
	 * before it is first seen: its first is `ROOF.every` on, the opening minutes as they always were.)
	 */
	private upAt = 0;
	private downAt = 0;
	private going: FindName[] = [];
	private found: FindName[] = [];
	/**
	 * Out exploring with a find still ahead (`Sim.direct` starts no scene of the day then: the outing is the fox's own
	 * scene). Called away on the way (out of the robot's way, say), it takes it up again at its next idle moment
	 * (`life`); an outing is over a minute after it set out, whatever cut it short.
	 */
	get roaming(): boolean {
		return this.findsAhead || this.mover.level !== 0 || (this.upAt > this.downAt && this.sim.time - this.upAt < 60 && !this.inScene);
	}
	/** Out on the machine (`roofOuting`), from setting out till down again (90 s at most, whatever cut it short): projects.ts starts nothing meanwhile. */
	get outing(): boolean {
		return this.upAt > this.downAt && this.sim.time - this.upAt < 90;
	}
	/** Out exploring the meadow with a find still ahead (`roaming` counts the machine's top too). */
	private get findsAhead(): boolean {
		return this.going.length > 0 && this.outAt > this.backAt && this.sim.time - this.outAt < 60 && !this.inScene;
	}
	/**
	 * Whether it may set out exploring now, or take up an outing again: by day, in the dry, in no scene with the robot,
	 * not lately out (unless still out), and time in the day to get to a find before they set out for the fire story
	 * (which calls it home from wherever it is: it trots to its mark in the ten seconds the story gives them).
	 */
	get mayRoam(): boolean {
		const sim = this.sim;
		return !this.inScene && !sim.raining && !sim.storm && sim.night < 0.2 && (this.findsAhead || sim.time - this.outAt > 60) && sim.untilGather > this.roamTime(0) + 11;
	}
	/**
	 * About how long `n` finds take from where it is: there at a trot, then a trail and a find each. (The way home is not
	 * counted: see `mayRoam`.)
	 */
	private roamTime(n: number): number {
		const m = this.mover;
		const way = Math.hypot(m.x - FINDS.log.x, m.z - FINDS.log.z) < 2.5 ? null : this.grid.path([m.x, m.z], [SPOTS.log.x, SPOTS.log.z]);
		return (way ? pathLength(way) : 2) / 1.6 + n * 12 + 4;
	}
	/**
	 * Off up the meadow to explore (world.ts `FINDS`, the places worth finding): to one, or two when the day leaves
	 * room, never the one it saw last first. A trot to where the scent starts, then nose down along it in a zigzag,
	 * stopping with a paw lifted and its ears forward, looking back at the robot now and then; at the find, what that
	 * one asks for (a dig and a sneeze at the burrow, a pounce into the clover after the moth); then home to sit by
	 * the robot. It gives it up for the fire story, the rain or the dark, as for anything else. `to`: those finds, in that
	 * order, instead (hero-nav-check sends it to each). Still out (`roaming`), it goes on to the finds it had ahead.
	 */
	*explore(to?: readonly FindName[]): Run {
		const sim = this.sim;
		if (to || !this.findsAhead) {
			this.outAt = sim.time;
			const order = to ? [...to] : (Object.keys(FINDS) as FindName[]).filter((f) => f !== this.found[this.found.length - 1]);
			for (let i = order.length - 1; i > 0 && !to; i--) {
				const j = Math.floor(this.r() * (i + 1));
				[order[i], order[j]] = [order[j], order[i]];
			}
			this.going = order.slice(0, to ? to.length : sim.untilGather > this.roamTime(2) && this.r() < 0.55 ? 2 : 1);
			this.count('explore');
		}
		while (this.going.length) {
			const name = this.going[0];
			if (!this.calm || sim.raining || sim.night > 0.3 || sim.untilGather < this.roamTime(0) + 6) break;
			if (!(yield* this.scentTo(name))) break;
			this.going.shift();
			this.count(`find ${name}`);
			yield* this.atFind(name);
			this.found.push(name);
			if (this.found.length > 8) this.found.shift();
			// Between two: a look back at the robot, far off at its keys.
			yield* this.lookBack(1.2);
		}
		this.going = [];
		if (!this.calm) return;
		this.count('exploreHome');
		this.backAt = sim.time;
		yield* this.sitBy(2 + 3 * this.r());
	}
	/** A look back at the robot over its shoulder (the ears go with it), for about `sec` seconds, standing. */
	private *lookBack(sec: number): Run {
		const rm = this.sim.robot.mover;
		this.look([rm.x, 0.9, rm.z], sec + 0.2);
		yield* this.wait(sec);
	}
	/**
	 * To find `name` by its scent: a trot to where it catches it (a metre or so short, on this side), then along it nose
	 * down, side to side, at a walk, with a pause or two (a paw lifted, ears forward; a look back), to its spot. False
	 * if there was no way, or no time left.
	 */
	private *scentTo(name: FindName): Run<boolean> {
		const sim = this.sim;
		const m = this.mover;
		const s = SPOTS[name];
		if (!this.open(s)) return false;
		// Where the scent starts: as far short of it, along the way there, as is open (and the way it comes in by).
		const way = this.grid.path([m.x, m.z], [s.x, s.z]);
		if (!way) return false;
		const back = (d: number): P2 => {
			for (let i = way.length - 1; i > 0; i--) {
				const l = Math.hypot(way[i][0] - way[i - 1][0], way[i][1] - way[i - 1][1]);
				if (d <= l) return [lerp(way[i][0], way[i - 1][0], d / l), lerp(way[i][1], way[i - 1][1], d / l)];
				d -= l;
			}
			return way[0];
		};
		let a: P2 | null = null;
		for (let d = Math.min(1.35, pathLength(way) * 0.6); d > 0.6; d -= 0.25) {
			const p = back(d);
			if (this.grid.open(p[0], p[1])) {
				a = p;
				break;
			}
		}
		const far = a ? Math.hypot(a[0] - s.x, a[1] - s.z) : 1;
		const ux = a ? (a[0] - s.x) / far : 0;
		const uz = a ? (a[1] - s.z) / far : 0;
		if (a) {
			// Along it, a little to one side and then the other of the straight way: a trot to where it is caught, then
			// nose down at a walk (one leg more when the day leaves time), a pause after each.
			const legs = sim.untilGather - this.roamTime(0) > 17 ? 3 : 2;
			const side = this.r() < 0.5 ? 1 : -1;
			for (let k = 1; k < legs && this.calm; k++) {
				const bx = lerp(a[0], s.x, (k - 1) / (legs - 1));
				const bz = lerp(a[1], s.z, (k - 1) / (legs - 1));
				const off = (k % 2 ? 1 : -1) * side * (0.25 + 0.3 * this.r());
				let to: P2 = [bx, bz];
				for (const f of [1, 0.5])
					if (this.grid.open(bx - uz * off * f, bz + ux * off * f)) {
						to = [bx - uz * off * f, bz + ux * off * f];
						break;
					}
				if (k > 1) this.hold('trail');
				const went = yield* this.goTo(to[0], to[1], null, k > 1 ? 0.55 : 1.8);
				this.rest();
				if (!went) return false;
				if (sim.untilGather < 3) return false;
				// A pause: most often a sniff; now and then a paw lifted, still, ears forward; a look back at the robot.
				const k2 = this.r();
				if (k === 1 || k2 < 0.45) yield* this.play('sniff', 0.8 + 0.6 * this.r());
				else if (k2 < 0.75) {
					this.look([s.x, 0.15, s.z], 1.4);
					yield* this.play('pawLift', 0.9 + 0.5 * this.r());
				} else if (k2 < 0.85) yield* this.lookBack(0.8);
			}
		}
		this.hold('trail');
		const there = yield* this.goTo(s.x, s.z, s.face, a ? 0.45 : 1.2);
		this.rest();
		return there;
	}
	/** What it does at find `name`, standing at its spot: sniffs, and the rest by what it is and a little chance. */
	private *atFind(name: FindName): Run {
		const sim = this.sim;
		const f = FINDS[name];
		switch (name) {
			case 'burrow': {
				// A long sniff at the mouth; ears forward, a paw lifted; a dig; earth up its nose.
				yield* this.play('sniff', 1.6 + this.r());
				if (this.r() < 0.6) yield* this.play('pawLift', 0.9);
				yield* this.play('dig', 1.6 + 0.9 * this.r());
				if (this.r() < 0.75) yield* this.play('sneeze', 0.75);
				yield* this.play('sniff', 0.8 + 0.6 * this.r());
				break;
			}
			case 'log': {
				// Along the log to the mushrooms: a sniff, a paw lifted at them, a sneeze (spores), maybe a second sniff.
				yield* this.play('sniff', 1.4 + 0.8 * this.r());
				const end: V3 = [f.x + Math.cos(f.face) * f.len * 0.4, 0.3, f.z - Math.sin(f.face) * f.len * 0.4];
				this.look(end, 1.6);
				yield* this.play('pawLift', 1.2 + 0.4 * this.r());
				if (this.r() < 0.5) yield* this.play('sneeze', 0.75);
				else yield* this.play('sniff', 1 + 0.6 * this.r());
				break;
			}
			case 'clover': {
				// The moth over the clover: watched, stalked, pounced at. It gets away; the fox looks up after it.
				const mo = sim.moth;
				this.look([mo.x, mo.y, mo.z], 1.2);
				yield* this.play('pawLift', 0.8 + 0.5 * this.r());
				const m = this.mover;
				const h = headingOf(f.x - m.x, f.z - m.z);
				const jump = clamp(Math.hypot(f.x - m.x, f.z - m.z) - 0.3, 0.3, 0.7);
				if (this.calm && this.roomToPounce(dirOf(h), jump)) {
					if (!(yield* this.pounce(h, jump, () => (sim.moth.flee = 3)))) return;
					this.look([sim.moth.x, sim.moth.y + 0.4, sim.moth.z], 1.8);
					yield* this.wait(1.2);
					if (this.r() < 0.5) yield* this.play('sneeze', 0.75);
					else yield* this.play('sniff', 1 + 0.6 * this.r());
				} else yield* this.play('sniff', 1.6 + this.r());
				break;
			}
			case 'spanner': {
				// Something of the robot's, long lost: a sniff, a paw at it, and a look back at the robot.
				yield* this.play('sniff', 1.4 + 0.8 * this.r());
				yield* this.play('dig', 0.8 + 0.4 * this.r());
				yield* this.lookBack(1.4);
				if (this.r() < 0.4) yield* this.play('sneeze', 0.75);
				break;
			}
		}
	}
	/** Whether every step of a jump `jump` metres along `dir` from where it stands is free: of footprints and of the robot. */
	private roomToPounce(dir: P2, jump: number): boolean {
		const m = this.mover;
		const sim = this.sim;
		for (let q = 0.05; q <= jump + 0.12; q += 0.05) {
			const x = m.x + dir[0] * q;
			const z = m.z + dir[1] * q;
			if (!clear(x, z, this.cfg.r + 0.02, sim.solids) || Math.hypot(x - sim.robot.mover.x, z - sim.robot.mover.z) < this.cfg.r + RB.radius + 0.1) return false;
		}
		return true;
	}
	/**
	 * Whether it may set out up the machine now (`roofOuting`): as `mayRoam`, by day, in the dry, in no scene, with time
	 * before the gathering to go up and look round; and of itself (not `asked`, `--scene roof@second`) rarely and from
	 * near its first jump (`ROOF`).
	 */
	climbMay(asked: boolean): boolean {
		const sim = this.sim;
		const m = this.mover;
		const first = hopsFrom(0)[0].a;
		const now = !this.inScene && !sim.raining && !sim.storm && sim.night < 0.2 && sim.wx.rain < 0.05 && sim.untilGather > ROOF.need;
		return now && (asked || (sim.time - this.upAt > ROOF.every && Math.hypot(first[0] - m.x, first[1] - m.z) < ROOF.near));
	}
	/**
	 * Up onto the machine's overgrown top (world.ts `SURFACES`) by its jumps (`climb`: the drum, the catwalk, the
	 * firebox's roof), where it noses the moss, lies at the front edge peering down at the robot (on a clear morning
	 * curling up there in the sun a while), and sniffs at the stack's warm side and the steam chest; then down the same
	 * way. Each while there is time for it before the gathering, which calls it down from anywhere up there
	 * (`interrupt`: it comes down first).
	 */
	*roofOuting(): Run {
		const sim = this.sim;
		this.upAt = sim.time;
		this.count('climb');
		// (Time for `sec` more up here before the gathering: free, dry, by day.)
		const time = (sec: number) => this.calm && !sim.raining && sim.night < 0.3 && sim.untilGather > sec;
		if (yield* this.climb(levelOf('roof'))) {
			this.count('roof');
			// (A morning's outing has time for the edge or a nose round, seldom both: the half turn between them is slow
			// on the cramped roof. The edge first on a clear morning, for the sun; else either, by chance.)
			const sunny = Math.max(sim.wx.cloud, sim.wx.fog) < ROOF.cloud;
			if (sunny || this.r() < 0.5) {
				yield* this.atEdge(time, sunny);
				yield* this.noseRound(time);
			} else {
				yield* this.noseRound(time);
				yield* this.atEdge(time, sunny);
			}
		}
		yield* this.climb(0);
		this.downAt = sim.time;
	}
	/** To the place `name` on the level it is on (world.ts `Surface.spots`), facing as it says: whether it got there. */
	private *toPerch(name: PerchSpot['name']): Run<boolean> {
		const p = SURFACES[this.mover.level].spots.find((s: PerchSpot) => s.name === name);
		if (!p) throw new Error(`Fox.toPerch: no place "${name}" on the ${SURFACES[this.mover.level].name}`);
		if (!(yield* this.goTo(p.x, p.z, p.face, 0.6))) return false;
		yield* this.settle('stand');
		yield* this.turnTo(p.face);
		return true;
	}
	/** What its nose is at in front of the place `name` it stands at: as far ahead as its nose reaches, its head's height up. */
	private perchMark(name: PerchSpot['name']): V3 {
		const m = this.mover;
		const p = SURFACES[m.level].spots.find((s: PerchSpot) => s.name === name);
		if (!p) throw new Error(`Fox.perchMark: no place "${name}" on the ${SURFACES[m.level].name}`);
		const [c, s] = dirOf(p.face);
		return [p.x + 0.75 * c, groundAt(p.x, p.z, m.level) + 0.3, p.z + 0.75 * s];
	}
	/** Its nose up to `at` (the warm iron), sniffing; a paw lifted to it now and then. */
	private *sniffAt(at: V3): Run {
		const sec = 1.8 + this.r();
		this.look(at, sec);
		this.voice('sniff', sec);
		yield* this.wait(sec);
		if (this.r() < 0.35) yield* this.play('pawLift', 0.8);
	}
	/** The moss, the stack and the steam chest, all facing in from the landing, in no set order: each while there is time. */
	private *noseRound(time: (sec: number) => boolean): Run {
		const near = (['moss', 'chimney', 'vents'] as const).map((s) => ({ s, k: this.r() })).sort((a, b) => a.k - b.k);
		for (const { s } of near) {
			if (!time(3) || !(yield* this.toPerch(s))) continue;
			if (s !== 'moss') yield* this.sniffAt(this.perchMark(s));
			else {
				yield* this.play('sniff', 1.4 + this.r());
				if (this.r() < 0.5) yield* this.play('pawLift', 0.9);
			}
		}
	}
	/** The roof's front edge, facing out the way down: peering down at the robot, then (`sunny`) curled up in the sun. */
	private *atEdge(time: (sec: number) => boolean, sunny: boolean): Run {
		if (!time(4) || !(yield* this.toPerch('edge'))) return;
		yield* this.peerDown(sunny ? 1.5 + this.r() : 3 + 2 * this.r());
		if (sunny && time(3)) yield* this.sunOnRoof(time);
	}
	/** At the roof's edge: down, chin out over it, watching the robot below `sec` seconds. (It stays down: up again as it goes on, `rise`, or into the sun, `sunOnRoof`.) */
	private *peerDown(sec: number): Run {
		const rm = this.sim.robot.mover;
		this.count('peer');
		yield* this.settle('lie');
		const until = this.sim.time + sec;
		while (this.sim.time < until) {
			if (!this.gaze) this.look([rm.x, 0.85, rm.z], 1 + this.r());
			yield;
		}
	}
	/** In the sun on the warm roof: round, down, curled, eyes shut, while `time` says there is time; then up and a stretch. */
	private *sunOnRoof(time: (sec: number) => boolean): Run {
		this.count('sun');
		yield* this.settle('lie');
		yield* this.settle('curl');
		this.asleep = true;
		const until = this.sim.time + ROOF.sun * (0.6 + 0.4 * this.r());
		while (this.sim.time < until && time(2)) yield;
		yield* this.wakeUp();
	}
	/** Down to the ground (`climb`), then `then`: what calls it away up on the machine (`interrupt`). */
	private *downFirst(then?: Run): Run {
		yield* this.climb(0);
		if (then) yield* then;
	}
	/**
	 * Up or down the machine to level `to` (world.ts `SURFACES`), a jump at a time (`hopRoute`, `jump`), walking across
	 * each level between. False if a walk to a jump failed or something called it away: it has gone to that instead.
	 */
	*climb(to: Level): Run<boolean> {
		for (const l of hopRoute(this.mover.level, to)) if (!(yield* this.jump(l))) return false;
		return true;
	}
	/**
	 * One jump to another level (`Leap`): to where it goes from, round to where it lands, down in a crouch, the spring
	 * (`jump`, told as it leaves) up its arc (`Mover.hop`: up first onto a ledge, out first off one), down on its fore
	 * paws with the hind tucked under it (`landT`), and up. Nothing calls it away in the air (`airborne`): what would
	 * have waits till it lands; then it goes to that, and this is false.
	 */
	private *jump(l: Leap): Run<boolean> {
		const m = this.mover;
		// (A trot over the ground to the first; a walk along a ledge.)
		if (Math.hypot(l.a[0] - m.x, l.a[1] - m.z) > 0.05 && !(yield* this.goTo(l.a[0], l.a[1], headingOf(l.b[0] - l.a[0], l.b[1] - l.a[1]), m.level ? 1.1 : 1.5))) return false;
		yield* this.settle('stand');
		yield* this.turnTo(headingOf(l.b[0] - m.x, l.b[1] - m.z));
		// (Not come round to it, its tail or the place in the way: back to the mark and round again, once.)
		if (Math.abs(turnTo(m.h, headingOf(l.b[0] - m.x, l.b[1] - m.z))) > JUMP.twist && (yield* this.goTo(l.a[0], l.a[1], headingOf(l.b[0] - l.a[0], l.b[1] - l.a[1]), 0.6))) yield* this.turnTo(headingOf(l.b[0] - m.x, l.b[1] - m.z));
		// (Its eyes on where it will land: `gather`.)
		this.look([l.b[0], groundAt(l.b[0], l.b[1], l.to) + 0.1, l.b[1]], JUMP.crouch + 0.1);
		yield* this.play('gather', JUMP.crouch);
		const air = m.hop(l.to, l.b[0], l.b[1], l.clear);
		this.voice('jump', air);
		this.hold('jump', air + 0.02);
		this.airborne = true;
		while (m.hopping) yield;
		this.airborne = false;
		this.count('jump');
		yield* this.play('land', JUMP.land);
		if (this.waiting) {
			const w = this.waiting;
			this.waiting = null;
			this.interrupt(w.first);
			return false;
		}
		return true;
	}
	/**
	 * A pounce `jump` metres along heading `h` (`roomToPounce` has said it may): up, round to it, down in a crouch, the leap (`pounce`, told
	 * as it springs; `scare` the quarry then), down on its fore paws. False if something called it away in the air: it
	 * has gone to that instead, and the caller stops.
	 */
	private *pounce(h: number, jump: number, scare: () => void): Run<boolean> {
		yield* this.settle('stand');
		yield* this.turnTo(h);
		yield* this.play('crouch', 0.75);
		this.voice('pounce', POUNCE.air);
		this.hold('leap', POUNCE.air + 0.02);
		this.airDur = POUNCE.air;
		this.mover.leap(jump, POUNCE.air);
		scare();
		this.airborne = true;
		while (this.mover.leaping) yield;
		this.airborne = false;
		this.stepper.feet.forEach((ft) => {
			ft.planted = true;
			ft.y = 0;
			ft.swing = 0;
		});
		this.count('pounce');
		yield* this.play('land', 0.55);
		if (this.waiting) {
			const w = this.waiting;
			this.waiting = null;
			super.interrupt(w.first);
			return false;
		}
		return true;
	}
	/**
	 * A storm, and the fire is lit: to the fire's light, down on the dry stone at the door's near side, pressed round
	 * toward the warmth. A shiver now and then; a look up when the sky flashes (the flinch and the ears are the pose's).
	 */
	*stormPart(): Run {
		const sim = this.sim;
		const s = SPOTS.hearthDry;
		const m = this.mover;
		const rm = sim.robot.mover;
		const door = PLACES.door;
		// The robot's way to its place is past the fox's: it goes first, the fox watches it go.
		const since = sim.time;
		while (sim.storm && sim.fireLit && this.calm && rm.x > s.x - 0.8 && sim.time - since < 25) {
			if (!this.gaze) this.look([rm.x, 0.8, rm.z], 1.2);
			yield* this.idleSit(0.6);
		}
		if (!sim.storm || !sim.fireLit || !this.calm) return;
		if (Math.hypot(m.x - s.x, m.z - s.z) > 0.1) {
			yield* this.rise();
			if (!this.open(s) || !(yield* this.goTo(s.x, s.z, s.face, 1.5))) {
				yield* this.idleSit(1.5);
				return;
			}
			yield* this.play('shake', 1.0);
		}
		this.count('stormFire');
		yield* this.settle('lie');
		this.snug = true;
		let seen = sim.flashAt;
		let shiver = sim.time + 2 + 4 * this.r();
		while (sim.storm && sim.fireLit && this.calm) {
			if (sim.flashAt !== seen) {
				seen = sim.flashAt;
				this.look([m.x + 1.5, 4, m.z - 2.5], 1.5);
			} else if (sim.time > shiver) {
				yield* this.play('shiver', 0.9);
				shiver = sim.time + 4 + 6 * this.r();
			} else if (!this.gaze && this.r() < 0.01) this.look(this.r() < 0.6 ? [door[0], door[1] - 0.4, door[2] + 0.4] : [rm.x, 0.9, rm.z], 2 + 2 * this.r());
			yield;
		}
		this.snug = false;
	}
	/** Sent to look at a place on the ground. */
	*investigate(x: number, z: number): Run {
		// (The nearest place to it that it can get to: not a pocket among the crates, not where the robot stands.)
		const p = this.grid.reachable([this.mover.x, this.mover.z], x, z, this.planDiscs(), 2.5);
		this.count('sent');
		yield* this.rise();
		yield* this.play('alert', 0.4);
		this.look([x, 0.1, z], 2.5);
		if (!p || !this.plan(p[0], p[1], true)) {
			// Nowhere to go for it: a long look from where it stands.
			yield* this.turnTo(headingOf(x - this.mover.x, z - this.mover.z));
			yield* this.idleSit(1.6, 'stand');
			return;
		}
		if (yield* this.goTo(p[0], p[1], null, 1.5)) {
			yield* this.play('sniff', 2.0);
			yield* this.idleSit(1.8);
		}
	}
	/** Steps out of the robot's way. */
	*makeWay(to: P2): Run {
		this.count('madeWay');
		yield* this.goTo(to[0], to[1], null, 0.9);
		const rm = this.sim.robot.mover;
		// Side on to the robot (whichever way round is the less turning), its head turned to watch it by: nose on to
		// it, its head would be back in the robot's way.
		const toIt = headingOf(rm.x - this.mover.x, rm.z - this.mover.z);
		const side = Math.abs(turnTo(this.mover.h, toIt + Math.PI / 2)) < Math.abs(turnTo(this.mover.h, toIt - Math.PI / 2)) ? toIt + Math.PI / 2 : toIt - Math.PI / 2;
		if (Math.abs(turnTo(this.mover.h, side)) > 0.5) yield* this.turnTo(side);
		this.look([rm.x, 0.9, rm.z], 2);
		yield* this.idleSit(1.5 + this.r());
	}
	/** Rain: to the dry place at a trot, a shake, and down, curled round, to watch it. Out again when it stops. */
	*shelterPart(): Run {
		const sim = this.sim;
		const s = sim.dryPlace('fox');
		if (!s) {
			// Nothing to get under: it sits it out, ears back.
			yield* this.idleSit(2);
			return;
		}
		if (Math.hypot(this.mover.x - s.x, this.mover.z - s.z) > 0.1) {
			yield* this.rise();
			if (!this.open(s) || !(yield* this.goTo(s.x, s.z, s.face, 1.5))) {
				yield* this.idleSit(2);
				return;
			}
		}
		this.count('shelter');
		yield* this.rise();
		yield* this.play('shake', 1.1);
		yield* this.settle('lie');
		this.snug = true;
		while (sim.raining && this.calm && !sim.isNight) {
			// Watching it come down.
			if (!this.gaze && this.r() < 0.02) this.look([this.mover.x + 2.5 - 3 * this.r(), 0.2 + 1.2 * this.r(), this.mover.z + 2.5], 1.5 + 2 * this.r());
			if (this.r() < 0.0012) yield* this.play('yawn', 1.9);
			else if (this.r() < 0.003) yield* this.play('shiver', 0.9);
			yield;
		}
		if (sim.raining) return;
		yield* this.wait(0.8 + 1.5 * this.r());
		this.snug = false;
		yield* this.settle('stand');
		yield* this.play('stretch', 2.3);
		yield* this.play('shake', 1.0);
		yield* this.reflect();
	}
	/** To the edge of a puddle, to look at the fox in it. */
	*reflect(): Run {
		const s = SPOTS.pool;
		if (!this.calm || !this.open(s) || !(yield* this.goTo(s.x, s.z, s.face, 0.6))) return;
		this.count('reflect');
		yield* this.play('reflect', 3.4);
		yield* this.idleSit(1.2);
	}
	*nightPart(): Run {
		const sim = this.sim;
		// By the fire, at the robot's feet; under the tree if it rains; its old nest by the stove if the hearth is taken.
		const h = SPOTS.hearth;
		const byFire = !inWater(h.x, h.z, sim.wx.pool) && this.open(h) && this.plan(h.x, h.z, true) !== null;
		const s = (sim.raining ? sim.dryPlace('fox') : null) ?? (byFire ? h : SPOTS.nest);
		const at = Math.hypot(this.mover.x - s.x, this.mover.z - s.z) < 0.1;
		if (!at) {
			const far = Math.hypot(s.x - this.mover.x, s.z - this.mover.z);
			if (!this.open(s) || !(yield* this.goTo(s.x, s.z, null, far > 1.2 ? 1.4 : 0.62))) {
				yield* this.idleSit(2);
				return;
			}
			// Round once, the way they do, before lying down.
			yield* this.turnTo(s.face + 2.4);
			yield* this.turnTo(s.face);
		}
		if (!sim.isNight) return;
		yield* this.settle('lie');
		// (No time for a yawn if the night is half gone.)
		if (sim.night > 0.9 && sim.d < 49 && this.r() < 0.6) yield* this.play('yawn', 1.9);
		yield* this.settle('curl');
		this.asleep = true;
		this.count('nightSleep');
		while (sim.isNight) yield;
		yield* this.wakeUp();
	}
	/** Its part in the fire story: to its mark before the desk; up, the tail flicked back onto the terminal; round to the fire; the tail fluffed. */
	*storyPart(): Run {
		const st = this.sim.story;
		const t = SPOTS.mark;
		while (st.phase === 'gather') {
			const at = Math.hypot(this.mover.x - t.x, this.mover.z - t.z) < 0.06;
			if (!at) {
				this.ready = false;
				const far = Math.hypot(this.mover.x - t.x, this.mover.z - t.z);
				if (!(yield* this.goTo(t.x, t.z, t.face, far > 2 ? 1.5 : 0.62))) yield* this.wait(0.6);
				continue;
			}
			if (this.posture !== 'sit') {
				yield* this.turnTo(t.face);
				yield* this.settle('sit');
			}
			this.ready = true;
			const rm = this.sim.robot.mover;
			if (!this.gaze) this.look([rm.x + 0.4, 0.75, rm.z], 1.2);
			yield;
		}
		if (st.phase !== 'run') return;
		this.count('story');
		const rm = this.sim.robot.mover;
		const door = PLACES.door;
		this.hold('watchKeys');
		while (st.s < S.stand) yield;
		this.rest();
		this.posture = 'stand';
		this.hold('tailTouch', S.catch - S.stand);
		// Its tail goes up first, a brush over its back, and comes down onto the button from above: reached straight
		// back at its own height, it would have the desk's end to go through.
		this.tail.take(TAIL_UP, Math.round((S.touch - 0.5 - st.s) / DT));
		while (st.s < S.touch + 0.6) yield;
		// Up off the terminal again, and kept up while it turns.
		this.tail.take(TAIL_UP, Math.round((S.catch + 1.5 - st.s) / DT));
		yield* this.wait(0.15);
		// Round to the firebox: a few steps out from the desk's end first, to where a fox has room to turn (between
		// the desk and the lying drum its tail would sweep through both), then round.
		// (Side on to the eye, the head turned the rest of the way: seen from behind, its own tail would hide it.)
		this.hold('watchFire');
		const out = SPOTS.markOut;
		const toDoor = headingOf(door[0] - out.x, door[2] - out.z) - 0.8;
		this.mover.follow(
			[
				[out.x, out.z, this.mover.h],
				[out.x, out.z, this.mover.h + turnTo(this.mover.h, toDoor)],
			],
			0.9,
		);
		while (st.s < S.catch + 0.2) yield;
		this.hold('fluff');
		while (st.s < 6.3) yield;
		this.hold('happy');
		const toRobot = headingOf(rm.x - this.mover.x, rm.z - this.mover.z) + 0.8;
		this.turnVia(toRobot);
		while (st.s < 8.6) yield;
		this.rest();
		yield* this.settle('sit');
		st.foxDone = true;
		this.look([rm.x, 0.9, rm.z], 2);
		yield* this.idleSit(1.5);
	}
	*poked(): Run {
		this.count('poked');
		if (this.asleep) {
			// Half awake: the head comes up, an ear turns, a yawn, and back to sleep.
			yield* this.settle('lie');
			yield* this.play('sleepyLook', 1.6);
			yield* this.play('yawn', 1.8);
			yield* this.settle('curl');
			this.asleep = true;
			return;
		}
		// Awake: a curious chirp as it notices, up, and the bow and bounce.
		this.voice('chirp', 0.4);
		this.mover.halt();
		yield* this.rise();
		yield* this.play('happy', 1.7);
	}

	update(dt: number) {
		this.upkeep(dt);
		this.voiceOwn();
		const sim = this.sim;
		const rm = sim.robot.mover;
		const m = this.mover;
		// Out of the robot's way: if it is coming and this fox sits on its line, it gets up and moves over.
		if (rm.path && m.still && this.yields && sim.time - this.movedOver > 2.5) {
			const need = this.cfg.r + RB.radius + 0.06;
			// (Asleep, it is not woken by a robot that is only passing near: only by one that cannot get by.)
			for (let q = this.awake ? 0.2 : 1e9; q <= 1.5; q += 0.15) {
				const p = rm.pointAhead(q);
				if (Math.hypot(p[0] - m.x, p[1] - m.z) < need || (this.balls.length > 0 && Math.hypot(p[0] - this.balls[1].p[0], p[1] - this.balls[1].p[2]) < RB.radius + 0.2)) {
					const side = sim.aside(this, rm);
					if (side) {
						this.movedOver = sim.time;
						this.interrupt(this.makeWay(side));
					}
					break;
				}
			}
		}
		if (rm.path && (m.still ? rm.blocked > 0.25 : m.blocked > 0.3) && this.yields && sim.time - this.movedOver > 1.5 && (Math.hypot(rm.x - m.x, rm.z - m.z) < this.cfg.r + RB.radius + 0.3 || (this.balls.length > 0 && Math.hypot(rm.x - this.balls[1].p[0], rm.z - this.balls[1].p[2]) < RB.radius + 0.45))) {
			// The robot has walked up against it and stopped (or each has stopped the other): it gets up, asleep or
			// not, and lets the robot by.
			const side = sim.aside(this, rm);
			if (side) {
				this.movedOver = sim.time;
				this.interrupt(this.makeWay(side));
			}
		}
		this.advance();
		// Walking toward the robot's back, it holds off rather than crowd it.
		let slow = 1;
		if (!m.still) {
			const d = Math.hypot(rm.x - m.x, rm.z - m.z);
			const facing = Math.abs(turnTo(m.h, headingOf(rm.x - m.x, rm.z - m.z)));
			// (Not on the last steps to its own place, which may be beside the robot. And a robot that is going
			// somewhere: one stood at its desk is a thing to walk round, as the route does, not to wait behind.)
			if (facing < 0.9 && m.left > 0.35 && !rm.still) slow = clamp((d - (this.cfg.r + RB.radius + 0.12)) / 0.5);
			// Held up behind it for long is as good as stopped by it: the walk is thought over again.
			if (slow < 0.05 && m.path) m.blocked += dt;
		}
		// (With things in reach of its tail it turns at half its speed: the tail can then keep out of them.)
		m.turnCap = this.crowded && !sim.plant.tail ? 2.6 : Infinity;
		// (Held up by its own tail, squeezed behind it: the tail goes up over its back, and it goes on.)
		if (m.blocked > 0.15 && this.tail.deep > 0.002 && !sim.plant.narrow) this.tail.take(TAIL_UP, 100);
		const deck = this.deck;
		this.walls = deck.solids.filter((s) => deck.tall(s) && solidDist(s, m.x, m.z) < 1.15);
		this.lows = deck.solids.filter((s) => !deck.tall(s) && solidDist(s, m.x, m.z) < 1.15);
		const flying = m.flight;
		m.step(dt, (x, z, h) => this.free(x, z, h), slow);
		if (flying && !m.flight) this.landT = 0;
		else this.landT += dt;
		// Walk to trot as it speeds up; back again as it slows.
		this.gaitBlend = ease(this.gaitBlend, m.v > 0.95 ? 1 : 0, dt, 0.25);
		this.pace = ease(this.pace, m.v, dt, 0.2);
		this.flame = ease(this.flame, (1 - 0.4 * clamp(sim.wx.rain * 1.6)) * (this.act === 'sheepish' || this.act === 'fret' ? 0.5 : 1), dt, 0.8);
		const at = { x: m.x, z: m.z, h: m.h, vx: m.vx, vz: m.vz, omega: m.omega };
		const fl = m.flight;
		if (fl || this.landT < JUMP.tuck) {
			// A jump: the paws go with the body, tucked under it; the fore reach down for the landing, the hind stay tucked
			// and come down after.
			const u = fl ? fl.t / fl.dur : 1;
			const c = Math.cos(m.h);
			const s = Math.sin(m.h);
			this.stepper.feet.forEach((f, i) => {
				const hm = FX.feet[i];
				if (!fl && i < 2) {
					f.planted = true;
					f.y = 0;
					f.swing = 0;
					return;
				}
				const fwd = hm[0] + (i < 2 ? 0.05 * Math.sin(Math.PI * u) : -0.04 * Math.sin(Math.PI * u));
				f.x = f.tx = m.x + c * fwd + s * hm[1];
				f.z = f.tz = m.z - s * fwd + c * hm[1];
				f.y = i < 2 ? JUMP.foreTuck * Math.sin(Math.PI * clamp(u / 0.85)) : JUMP.hindTuck * smooth(0, 0.25, u) * (fl ? 1 : (1 - this.landT / JUMP.tuck) ** 2);
				f.yaw = m.h;
				f.planted = !fl && f.y < 1e-3;
				f.swing = fl ? u : 0.9;
			});
			if (!fl && this.landT + dt >= JUMP.tuck)
				for (const f of this.stepper.feet) {
					f.planted = true;
					f.y = 0;
					f.swing = 0;
				}
		} else if (this.airborne) {
			// In the air: the paws go with the body, fore reaching, hind trailing.
			const u = clamp(this.actT / this.airDur);
			const reach = Math.sin(Math.PI * u);
			this.stepper.feet.forEach((f, i) => {
				const hm = FX.feet[i];
				const fwd = hm[0] + (i < 2 ? 0.1 * reach + 0.06 * u : -0.12 * reach + 0.04 * u);
				const c = Math.cos(m.h);
				const s = Math.sin(m.h);
				f.x = m.x + c * fwd + s * hm[1];
				f.z = m.z - s * fwd + c * hm[1];
				f.y = (i < 2 ? 0.2 : 0.24) * Math.pow(Math.sin(Math.PI * clamp(i < 2 ? u * 1.08 : u * 0.96 + 0.04)), 0.9);
				f.yaw = m.h;
				f.planted = false;
				f.swing = u;
			});
		} else this.stepper.update(dt, at, this.stalkOn && this.low ? { ...foxGait(0, m.v), duty: STALK.duty } : foxGait(this.gaitBlend, m.v), HOMES[this.posture], 0.24, this.posture === 'stand' ? 2.4 : 1.7, this.posture === 'stand' ? 0.035 : 0.05, this.posture === 'stand' ? this.land : undefined, this.posture === 'stand' ? 0.15 : undefined);
		if (sim.tick % 5 === 0) {
			this.wake.unshift([m.x - Math.cos(m.h) * 0.62, m.z + Math.sin(m.h) * 0.62]);
			if (this.wake.length > 5) this.wake.pop();
		}
		this.stepper.feet.forEach((f, i) => {
			if (f.planted && !this.wasDown[i] && this.sore === 1 - i) this.soundDown = sim.time;
			if (f.planted && !this.wasDown[i] && (m.v > 0.05 || this.airborne) && !(this.sore === i && this.limpK > 0.5)) {
				sim.emit({ kind: 'paw', x: f.x, z: f.z, time: sim.time, strength: clamp(0.3 + 0.4 * m.v) });
				// (A print from the fore paws only: a fox's hind paw comes down in the fore paw's print. And a fox walks a
				// line, each paw set under its middle, so the print goes on the walk line: the trail is single file.)
				if (i < 2 && m.level === 0 && !inWater(f.x, f.z, sim.wx.pool)) {
					const lat = Math.sin(m.h) * (f.x - m.x) + Math.cos(m.h) * (f.z - m.z);
					sim.print(1, f.x - Math.sin(m.h) * lat, f.z - Math.cos(m.h) * lat, f.yaw, this.stepper.defs[i].side > 0);
				}
			}
			this.wasDown[i] = f.planted;
		});
		this.pose = this.makePose(dt);
		// A planted paw its leg does not reach (the sole lifted off where it was put down: sat up from lying with that
		// paw down off a slab's edge, or the body moved off it) is picked up and put down again under the body as it is,
		// whether the body moves or stands still. A place is not trusted to have its ground level.
		if (!fl && !this.airborne) {
			const soles = foxBones(this.pose, this.tailScratch).soles;
			this.stepper.feet.forEach((f, i) => {
				if (f.planted && soles[i][1] - (this.pose.ground[i] + f.y) > PAW_SHORT) this.stepper.replant(i, 0.02);
			});
		}
	}
	private movedOver = -1e9;

	// ---- the scenes (`SceneName`, `Sim.direct`): its part in each ----
	/**
	 * The thorn. Off at a trot into the long grass, it steps on one: a yelp, a start, the paw held up and shaken. It
	 * limps a few steps on three legs, sits and licks at the pad; then limps over to the robot and sits before it,
	 * holding the paw out, ears back, looking up at it with a whimper, and waits. It flinches at the tug and settles.
	 * Let go, wrapped, it stands, sets the paw down by itself, takes a careful step on it and then goes off on it
	 * sound; it comes back round to the robot and licks its hand.
	 */
	private *thornPart(): Run {
		const sim = this.sim;
		const sc = sim.scene;
		const th = sim.thorn;
		const m = this.mover;
		const on = () => sim.scene.name === 'thorn' && this.inScene === 'thorn';
		sc.phase = 'going';
		const g = sim.thornGrass();
		// (Into it, and turned there to face the way out it will limp: stung, it is out of the grass at once.)
		if (!g || !(yield* this.goTo(g.x, g.z, headingOf(g.lick.x - g.x, g.lick.z - g.z), 1.25)) || !on()) return;
		th.paw = this.r() < 0.5 ? 0 : 1;
		th.in = true;
		this.sore = th.paw;
		this.limpTo = 1;
		sc.phase = 'yelp';
		const Y = THORN.yelp;
		yield* this.playBeats('thornYelp', Y.dur, [[Y.at, 'thorn_yelp', Y.long], [Y.shake, 'paw_shake', Y.shakeDur]]);
		if (!on()) return;
		// Out of the long grass on three legs onto the bare ground (`thornLick`), where its limp is seen, and sat there to
		// lick at the pad; and where it will sit to ask the robot, on from there.
		// (The robot may have walked on while it trotted in: if there is now nowhere to ask it from that way out, another
		// way out, from where the robot is now.)
		let lick = g.lick;
		let a = sim.thornAsk(lick);
		if (!a) {
			const l = sim.thornLick(m.x, m.z);
			a = l && sim.thornAsk(l);
			if (l) lick = l;
		}
		if (!a) return;
		th.ask = a;
		th.came = sim.time;
		sc.phase = 'limp';
		// (Turned where it stands first: a limp round in an arc would be in the grass the longer.)
		const out = headingOf(lick.x - m.x, lick.z - m.z);
		if (Math.abs(Math.atan2(Math.sin(out - m.h), Math.cos(out - m.h))) > 0.3) yield* this.turnTo(out);
		yield* this.goTo(lick.x, lick.z, headingOf(a.x - lick.x, a.z - lick.z), THORN.limp.speed);
		if (!on()) return;
		yield* this.settle('sit');
		yield* this.playBeats('lickPaw', THORN.lick.dur, [[THORN.lick.at, 'paw_lick', THORN.lick.long]]);
		if (!on()) return;
		// On over to the robot on three legs, and sat before it, the paw held out.
		sc.phase = 'come';
		yield* this.settle('stand');
		if (!(yield* this.goTo(a.x, a.z, a.face, THORN.limp.speed)) || !on()) return;
		// (Squarely to the robot, as it was told where to stand: its last steps in may leave it a little round.)
		if (Math.abs(Math.atan2(Math.sin(a.face - m.h), Math.cos(a.face - m.h))) > 0.06) yield* this.turnTo(a.face);
		yield* this.settle('sit');
		this.hold('pawOut');
		sc.phase = 'ask';
		th.asked = sim.time;
		let whimpers = 0;
		while (on() && (sc.phase === 'ask' || sc.phase === 'take' || sc.phase === 'pull' || sc.phase === 'wrap') && sim.time - th.asked < 30) {
			// (A whimper as it sits, and again now and then while the robot is not yet here.)
			const due = THORN.ask.whimper + whimpers * 7;
			if (sim.time - th.asked >= due && (whimpers === 0 || sc.phase === 'ask')) {
				sim.beat(this, 'fox_whimper', THORN.ask.long, whimpers ? 0.7 : 1);
				whimpers++;
			}
			yield;
		}
		if (!on() || sc.phase !== 'done') return;
		this.sore = null;
		yield* this.settle('stand');
		yield* this.playBeats('pawTest', THORN.test.dur, [[THORN.test.at, 'paw_test']]);
		if (!on()) return;
		// Round to the robot's front, on it as if nothing were wrong, facing it: where its hand comes down to it.
		const rb = sim.robot;
		const rm = rb.mover;
		// (Already before it, where it sat to ask: it stays, and only turns its face up to it.)
		const here = Math.hypot(m.x - rm.x, m.z - rm.z);
		const off = Math.abs(turnTo(rm.h, headingOf(m.x - rm.x, m.z - rm.z)));
		let near: Spot | null = here > 0.6 && here < THORN_THANK + 0.2 && off < 0.8 ? { x: m.x, z: m.z, face: headingOf(rm.x - m.x, rm.z - m.z) } : null;
		if (!near)
		for (const side of [0.45, -0.45, 0.7, -0.7]) {
			const x = rm.x + Math.cos(rm.h + side) * THORN_THANK;
			const z = rm.z - Math.sin(rm.h + side) * THORN_THANK;
			if (!this.open({ x, z }) || !this.grid.path([m.x, m.z], [x, z], this.planDiscs())) continue;
			if (!near || Math.hypot(x - m.x, z - m.z) < Math.hypot(near.x - m.x, near.z - m.z)) near = { x, z, face: headingOf(rm.x - x, rm.z - z) };
		}
		if (!on() || !near) return;
		if (Math.hypot(near.x - m.x, near.z - m.z) > 0.05) {
			if (!(yield* this.goTo(near.x, near.z, near.face, 0.7))) return;
		} else if (Math.abs(turnTo(m.h, near.face)) > 0.3) yield* this.turnTo(near.face);
		if (!on()) return;
		sc.phase = 'thank';
		yield* this.until(() => rb.act === 'handLow' && rb.actT > 0.85, 5);
		if (!on()) return;
		yield* this.playBeats('handLick', THORN.thanks.dur, [[THORN.thanks.at[0], 'hand_lick'], [THORN.thanks.at[1], 'hand_lick', 0, 0.7]]);
		sc.phase = 'after';
		yield* this.play('happy', 1.4);
	}
	/** The bandage worn its while (`life`): sat, it takes it in its teeth, pulls it off, and drops it there (`Sim.thornTick`). */
	*bandageOff(): Run {
		this.count('bandageOff');
		yield* this.settle('sit');
		yield* this.play('bandagePull', THORN.off.dur);
	}
	/** How far the robot's hand on its back has soothed it (eased). */
	private soothed = 0;
	/**
	 * The thorn: the fore paw it is sore in (0 left, 1 right), held up as it goes on three legs; how far it holds it up
	 * (`limpK`, eased to `limpTo`; a careful step is a little); the last sore paw, for the easing out; when the sound
	 * fore paw last took its weight (the head's nod).
	 */
	sore: 0 | 1 | null = null;
	private limpTo = 1;
	private limpK = 0;
	private soreWas: 0 | 1 = 0;
	private soundDown = -1e9;
	/** Where its tail is swept to, along the dry grass behind it (the tail fire). */
	private fireAt: V3 = [0, 0, 0];
	*scenePart(name: SceneName): Run {
		this.inScene = name;
		this.count(`scene ${name}`);
		if (name === 'pet') yield* this.askPart();
		else if (name === 'comfort') yield* this.lowPart();
		else if (name === 'greet') yield* this.greetPart();
		else if (name === 'sleep') yield* this.sleepPart();
		else if (name === 'visitor') yield* this.visitorPart();
		else if (name === 'thorn') yield* this.thornPart();
		else yield* this.firePart();
		this.hackled = false;
		this.inScene = null;
	}
	private on(name: SceneName): boolean {
		return this.sim.scene.name === name;
	}
	/** To the robot at its keys: sits close and looks up, the tail sweeping the ground; a nudge at its leg; the hand. */
	private *askPart(): Run {
		const sim = this.sim;
		const sc = sim.scene;
		// (Once the robot is at its keys, and has typed a moment.)
		if (!(yield* this.until(() => !this.on('pet') || (sc.phase === 'typing' && sim.robot.act === 'type'), 14)) || !this.on('pet')) return;
		// A look across at it, busy; and it makes up its mind.
		const rm = sim.robot.mover;
		this.look([rm.x, 0.75, rm.z], 1);
		yield* this.wait(0.5 + 0.5 * this.r());
		if (!this.on('pet')) return;
		const s = sim.sceneSpot('near', this);
		if (!s) return;
		const far = Math.hypot(s.x - this.mover.x, s.z - this.mover.z);
		if (!(yield* this.goTo(s.x, s.z, s.face, far > 1.8 ? 1.3 : 0.62)) || !this.on('pet')) return;
		yield* this.settle('sit');
		sc.phase = 'beg';
		yield* this.playBeats('beg', BEG.dur, [[BEG.whine, 'fox_beg', BEG.whineDur]]);
		if (!this.on('pet')) return;
		yield* this.playBeats('nudge', NUDGE.dur, [[NUDGE.at[0], 'fox_nudge'], [NUDGE.at[1], 'fox_nudge', 0, NUDGE.second]]);
		sc.phase = 'nudged';
		this.hold('beg');
		if (!(yield* this.until(() => !this.on('pet') || sc.phase === 'pet', 6)) || !this.on('pet')) {
			yield* this.playBeats('sigh', SIGH.dur, [[SIGH.told, 'fox_sigh', SIGH.long]]);
			return;
		}
		// The hand coming: still looking up at it; then eyes shut, head up into it.
		yield* this.wait(LEAN.after);
		sim.beat(this, 'fox_lean', LEAN.long);
		this.hold('leanInto');
		yield* this.until(() => !this.on('pet') || sc.phase !== 'pet', 8);
		yield* this.play('content', LEAN.content);
		// Then down at its feet a while, or off about its business.
		if (this.r() < 0.65 && this.on('pet')) {
			yield* this.settle('lie');
			this.snug = true;
			yield* this.idleSit(5 + 4 * this.r(), 'lie');
			this.snug = false;
		}
	}
	/** Low: lies curled out by the cold hearth (or in the rain), sighing; the robot's hand; the head comes up and it presses close. */
	private *lowPart(): Run {
		const sim = this.sim;
		const sc = sim.scene;
		const m = this.mover;
		const rm = sim.robot.mover;
		// (A few steps off the robot, in the open: across the clearing its walk over would take the scene, and in a
		// corner it would have nowhere to sit by it.)
		const s = sim.sceneSpot('low', this);
		if (!s) return;
		// (A slow, low walk there.)
		this.hold('sad');
		if (!(yield* this.goTo(s.x, s.z, s.face, 0.42)) || !this.on('comfort')) return;
		yield* this.turnTo(s.face + 2.4);
		yield* this.turnTo(s.face);
		this.hold('sad');
		yield* this.settle('lie');
		yield* this.settle('curl');
		if (this.posture !== 'curl') yield* this.settle('lie');
		sc.phase = 'sad';
		sim.beat(this, 'fox_sad', SAD.long);
		let next = sim.time + 1.6;
		const end = sim.time + 24;
		while (this.on('comfort') && sc.phase === 'sad' && sim.time < end) {
			if (sim.time > next) {
				yield* this.playBeats('sigh', SIGH.dur, [[SIGH.told, 'fox_sigh', SIGH.long]]);
				this.hold('sad');
				next = sim.time + SAD.every + SAD.more * this.r();
			}
			yield;
		}
		if (!this.on('comfort') || sc.phase === 'sad') {
			yield* this.wakeUp();
			return;
		}
		// The hand on its back: a moment, eyes closing; then the head comes up and it leans into the robot.
		yield* this.wait(PRESS.after);
		this.hold('press');
		yield* this.settle('lie');
		sc.phase = 'press';
		sim.beat(this, 'fox_press', PRESS.long);
		yield* this.until(() => !this.on('comfort') || sc.phase === 'release', 9);
		yield* this.wait(0.6);
		this.rest();
		yield* this.settle('stand');
		yield* this.play('shake', 1.0);
		yield* this.play('happy', 1.5);
	}
	/** Of a morning: runs to the robot, all of its back end wagging; patted; a bounce. */
	/** Its hackles are up (`visitorPart`): the fur along its back raised, the tail bushed. */
	private hackled = false;
	/** How far they are up, eased (rig.ts `FoxPose.hackles`): up fast, down slowly (`HACKLES`). */
	private hackles0 = 0;
	/**
	 * A visitor's eyes in the dark (`Sim.visitor`): it sees them, stands, turns to them stiff and staring, hackles up,
	 * tail low and bushed; growls, low; when they come nearer, one sharp bark, and it backs off to the robot (as foxes
	 * do from a coyote) and stares on from there till they are gone; then a shake, and to the robot for a pat.
	 */
	private *visitorPart(): Run {
		const sim = this.sim;
		const sc = sim.scene;
		const v = sim.visitor;
		const on = () => this.on('visitor');
		const here = () => on() && sim.visitorHere;
		sc.phase = 'eyes';
		this.look(sim.visitorLook(), VISITOR.notice + 0.5);
		yield* this.wait(VISITOR.notice);
		if (!here()) return;
		if (this.posture !== 'stand') yield* this.settle('stand');
		const at = sim.visitorLook();
		yield* this.turnTo(headingOf(at[0] - this.mover.x, at[2] - this.mover.z));
		if (!here()) return;
		sc.phase = 'hackles';
		this.hackled = true;
		this.voice('hackles', HACKLES.rise);
		this.hold('hackles');
		yield* this.wait(VISITOR.growl);
		if (!here()) return;
		sc.phase = 'growl';
		yield* this.play('growl', GROWL.dur);
		this.hold('hackles');
		// Nearer: a bark, and back to the robot.
		yield* this.until(() => !here() || v.near > VISITOR.barkAt, 8);
		if (here()) {
			sc.phase = 'bark';
			yield* this.play('bark', BARK.dur);
			sc.phase = 'back';
			const n = sim.sceneSpot('shelter', this);
			if (n) yield* this.goTo(n.x, n.z, n.face, 0.9);
			if (on()) sc.phase = 'by';
			this.hold('hackles');
			yield* this.until(() => !here(), 12);
		}
		if (!on()) return;
		// Gone: a long look after them, the fur going down; a shake.
		yield* this.wait(0.9);
		this.hackled = false;
		this.rest();
		yield* this.wait(0.5);
		yield* this.play('shake', 1.0);
		// And to the robot for a pat, if it is not in reach already (by it, from the shelter).
		const rm = sim.robot.mover;
		const n = on() && Math.hypot(rm.x - this.mover.x, rm.z - this.mover.z) > VISITOR_REACH - 0.1 ? sim.sceneSpot('near', this) : null;
		if (n && !(yield* this.goTo(n.x, n.z, n.face, 0.62))) return;
		if (!on()) return;
		sc.phase = 'calm';
		yield* this.until(() => !on() || sc.phase === 'done', 6);
		yield* this.play('content', 1.5);
	}
	private *greetPart(): Run {
		const sim = this.sim;
		const sc = sim.scene;
		const s = sim.sceneSpot('near', this);
		if (!s || !(yield* this.goTo(s.x, s.z, s.face, 1.7)) || !this.on('greet')) return;
		sc.phase = 'here';
		sim.beat(this, 'fox_wiggle', WIGGLE.long);
		this.hold('wiggle');
		yield* this.until(() => !this.on('greet') || sc.phase === 'done', 7);
		yield* this.play('happy', 1.4);
	}
	/** Nightfall: curls up against the robot's feet by the fire, and sleeps there till dawn. */
	private *sleepPart(): Run {
		const sim = this.sim;
		const sc = sim.scene;
		const rm = sim.robot.mover;
		// (The robot first: where it watched the fire, or its place by the firebox.)
		yield* this.until(() => !this.on('sleep') || (sc.phase === 'settled' && rm.still), 14);
		const s = this.on('sleep') ? sim.sceneSpot('curl', this) : null;
		if (!s || !(yield* this.goTo(s.x, s.z, s.face + 0.5, 0.62)) || !this.on('sleep')) return;
		// Round on the spot, and down, curled along its feet.
		yield* this.turnTo(s.face);
		yield* this.settle('lie');
		sim.beat(this, 'fox_snuggle', SNUGGLE.long);
		yield* this.settle('curl');
		this.asleep = true;
		sc.phase = 'curl';
		this.count('nightSleep');
		while (sim.isNight) yield;
		// It sleeps in: on past dawn until the robot has risen beside it and stretched, and a breath or two more.
		yield* this.until(() => !this.on('sleep') || sc.phase === 'morning', 12);
		yield* this.wait(0.5 + 0.7 * this.r());
		yield* this.wakeUp();
	}
	/** The tail fire: sat in the dry grass, the tail sweeping behind it; it catches; a jump back; then sorry. */
	private *firePart(): Run {
		const sim = this.sim;
		const sc = sim.scene;
		const b = sim.blaze;
		const s = sim.sceneSpot('fire', this);
		if (!s || !(yield* this.goTo(s.x, s.z, s.face, 0.62)) || !this.on('tailFire')) return;
		yield* this.settle('sit');
		this.fireAt = [s.x - Math.cos(s.face) * 0.42 + Math.sin(s.face) * 0.12, FLOOR + 0.05, s.z + Math.sin(s.face) * 0.42 + Math.cos(s.face) * 0.12];
		// (One act, held on as it catches: played and then held again it would start over, the tail let go for a step.)
		this.hold('tailSweep');
		yield* this.wait(TAIL_FIRE.sweep);
		// It catches where the tip lies.
		const tip = foxBones(this.pose, this.tailScratch).tailTip;
		b.x = tip[0];
		b.z = tip[2];
		b.lit = sim.time;
		b.out = -1e9;
		sim.beat(this, 'tail_ignite');
		yield* this.wait(TAIL_FIRE.grow);
		sim.beat(this, 'fire_grow', TAIL_FIRE.growDur);
		// A sniff of smoke, a look round, and up and away from it.
		this.look([b.x, 0.1, b.z], 3);
		yield* this.wait(TAIL_FIRE.jump);
		sc.phase = 'fire';
		sim.beat(this, 'fox_startle');
		const m = this.mover;
		const ux = m.x - b.x;
		const uz = m.z - b.z;
		const ul = Math.hypot(ux, uz) || 1;
		const away = { x: m.x + (ux / ul) * 0.7, z: m.z + (uz / ul) * 0.7 };
		this.posture = this.posture === 'sit' ? 'stand' : this.posture;
		this.hold('startle');
		if (this.open(away) && this.grid.open(away.x, away.z)) yield* this.goTo(away.x, away.z, headingOf(b.x - away.x, b.z - away.z), 2);
		this.hold('fret');
		yield* this.until(() => !this.on('tailFire') || sc.phase === 'out', 30);
		if (!this.on('tailFire')) return;
		yield* this.wait(TAIL_FIRE.sorry);
		// Sheepish, to the robot's side (its left: the kettle is in its right hand).
		sim.beat(this, 'fox_sheepish', TAIL_FIRE.sheepish);
		this.hold('sheepish');
		const n = sim.sceneSpot('near', this);
		if (n) yield* this.goTo(n.x, n.z, n.face, 0.4);
		this.hold('sheepish');
		sc.phase = 'sorry';
		yield* this.until(() => !this.on('tailFire') || sc.phase === 'forgiven', 7);
		yield* this.play('content', 1.5);
	}

	/**
	 * The feet with fore paw `i` held up off the ground: `fwd` forward of its home (rig.ts `FX.feet`, drawn in toward
	 * the middle by `inward`), its ankle's base `up` over the ground; `k` of the way from where the stepper has it.
	 */
	private heldPaw(feet: readonly Foot[], i: number, fwd: number, up: number, k: number, inward = 0.2): Foot[] {
		const m = this.mover;
		const c = Math.cos(m.h);
		const sn = Math.sin(m.h);
		const f0 = FX.feet[i][0] + fwd;
		const sd = FX.feet[i][1] * (1 - inward);
		return feet.map((f, j) => (j === i ? { ...f, x: lerp(f.x, m.x + c * f0 + sn * sd, k), z: lerp(f.z, m.z - sn * f0 + c * sd, k), y: lerp(f.y, up, k), planted: k < 0.01 && f.planted } : f));
	}
	private readonly thornBuf: M4[] = [];
	/** How far its head is turned away from its paw in the robot's hands (scene `thorn`), eased. */
	private averted = 0;
	/**
	 * In a jump, the ground under each paw: the arc (`arcY`) where the body's middle is, the fore paws higher and the
	 * hind lower by its slope over a tenth of the jump (no more than `JUMP.pitch`), so the body leaves nose up and
	 * lands nose down; tipped up over the first third, level again by the landing.
	 */
	private flightGround(f: Flight): number[] {
		const u = f.t / f.dur;
		const mid = arcY(f, u);
		const tip = smooth(0, 0.3, u) * (1 - smooth(0.7, 1, u)) * clamp((arcY(f, clamp(u + 0.1)) - arcY(f, clamp(u - 0.1))) / 2, -JUMP.pitch, JUMP.pitch);
		return [mid + tip, mid + tip, mid - tip, mid - tip];
	}
	private makePose(dt: number): FoxPose {
		const m = this.mover;
		const sim = this.sim;
		const t = sim.time;
		const feet = this.stepper.feet;
		// (Down from a jump this step: its paws are on the top it landed on, to the millimetre, and go on from there.)
		if (!m.flight && this.landT === 0) this.footing.set(feet.map((f) => groundAt(f.x, f.z, m.level)));
		const lift = feet.map((f) => (f.planted ? 0 : Math.sin(Math.PI * f.swing)));
		const moving = clamp(m.v / 0.35);
		const trot = this.gaitBlend * moving;
		const a = this.act;
		const u = clamp(this.actT / this.actDur);
		const at = this.actT;
		const P = this.posture;
		const standing = P === 'stand';
		// ---- posture ----
		let sit = P === 'sit' ? 1 : 0;
		let lie = P === 'lie' || P === 'curl' ? 1 : 0;
		const curl = P === 'curl' ? 1 : 0;
		let bow = 0;
		let hunker = 0;
		let rise = 0;
		/** Reared on its hind legs (rig.ts `FoxPose.rear`), and its fore paws' batting (`paw`). */
		let rear = 0;
		let paw = 0;
		let roll = 0;
		let bend = clamp(m.omega * 0.2, -0.6, 0.6) * (standing ? 1 : 0);
		if (standing) {
			// The spine follows the feet: each girdle turns toward its leading foot, so the body snakes a little
			// as it walks and bends through a turn on the spot.
			const fx = Math.cos(m.h);
			const fz = -Math.sin(m.h);
			const lead = (a: number, b: number) => (feet[b].x - feet[a].x) * fx + (feet[b].z - feet[a].z) * fz;
			bend += clamp(0.55 * (lead(0, 1) - lead(2, 3)), -0.3, 0.3) * (1 - 0.5 * trot);
		}
		// ---- head and neck ----
		let neck = standing ? lerp(0.82, 0.5, moving) - 0.14 * trot : P === 'sit' ? 0.95 : P === 'lie' ? 0.72 : -0.72;
		let hy = 0;
		let hp = standing ? -0.08 * moving : 0;
		let hr = 0;
		let jaw = 0;
		let shut = 0;
		let earBack = 0.12 * trot;
		let earTurn: [number, number] = [0, 0];
		let fluff = 1;
		let lookFree = 1;
		// ---- tail: how it is carried ([lift at each joint], [swing at each joint]) ----
		let tu: [number, number, number] = [-0.55, 0.3, 0.22];
		let ty: [number, number, number] = [0, 0, 0];
		let wag = 0;
		let wagHz = 1.0;
		/** Where the tail's tip is wanted, and how much that counts over the pose (the story's touch). */
		let aim: V3 | null = null;
		let aimW = 0;
		if (standing) {
			tu = [lerp(-0.55, -0.25, moving) + 0.3 * trot, lerp(0.3, 0.18, moving) + 0.02 * trot, 0.22 - 0.1 * trot];
			// (With no room for it straight behind, it is carried round to a side, or up: `tailHold`.)
			const way = this.sim.plant.tail || this.sim.plant.narrow ? 0 : this.tailHold();
			if (way !== way) {
				// (Up over its back: lifted at the way it had, and swung in over the middle once it is up, not swept round
				// low through what stands beside it.)
				tu = [TAIL_UP[3], TAIL_UP[4], TAIL_UP[5]];
				if (!this.tailIsUp) ty = [this.tailFrom, 0, 0];
				this.tailDown = true;
			} else {
				this.tailFrom = way;
				if (way) {
					ty = [way, 0, 0];
					tu = [-0.3, 0.12, 0.1];
				}
				// (Down from up over its back: swung round over the way it is sent first, still up, then lowered there.)
				if (this.tailDown && this.tail.ang && Math.abs(this.tail.ang[0] + this.tail.ang[1] - way) > 0.4) tu = [TAIL_UP[3], TAIL_UP[4], TAIL_UP[5]];
				else this.tailDown = false;
			}
			wag = lerp(0.16, 0.2, moving) - 0.06 * trot;
			wagHz = lerp(0.4, this.stepper.rate || 1, moving);
		} else if (P === 'sit') {
			// Sitting, the tail lies round to one side along the ground, its tip by the fore paws.
			tu = [-0.12, 0.02, 0.04];
			ty = this.curlTail(0.75, 0.85, 0.6);
			wag = 0.03;
		} else if (P === 'lie') {
			tu = [-0.02, 0.0, 0.02];
			ty = this.curlTail(0.5, 0.7, 0.6);
			wag = 0.03;
		} else {
			tu = [0.02, 0.0, 0.0];
			ty = this.curlTail(1.0, 1.0, 0.85);
		}
		if (this.snug && P === 'lie') {
			// Lying close: bent round a little, the tail drawn up along its side, chin up.
			bend = this.side * 0.6;
			ty = [this.side * -0.9, this.side * -0.95, this.side * -0.8];
			neck = 0.6;
			hy = this.side * -0.35;
		}
		if (curl) {
			// Curled: the spine bent round, nose to the root of its tail, eyes shut.
			bend = this.side * 1.3;
			hy = this.side * 1.0;
			hp = -0.22;
			hr = this.side * -0.25;
			shut = 1;
			earBack = 0.35;
			lookFree = 0;
		}
		// Walking, the head goes first into the turn.
		if (standing && m.path && m.v > 0.05) {
			const p = m.pointAhead(0.7);
			hy += 0.6 * clamp(turnTo(m.h, headingOf(p[0] - m.x, p[1] - m.z)), -0.8, 0.8) * moving;
		}
		// The tip twitches now and then when it is at rest.
		if (t > this.flick + 0.5) this.flick = t + 2 + 5 * this.r();
		const tw = t >= this.flick ? Math.sin((Math.PI * (t - this.flick)) / 0.5) : 0;
		// Ears: one or the other swivels by itself.
		const e0 = bump((t * 0.31 + 0.2) % 1, 0.5, 0.06);
		const e1 = bump((t * 0.23 + 0.7) % 1, 0.5, 0.05);
		earTurn = [0.7 * e0, 0.7 * e1];
		// ---- the scenes' acts: what they look at, and a sigh's heave ----
		let heave = 0;
		const rmv = sim.robot.mover;
		const rp = sim.robot.pose;
		const rh = robotHead(rp, robotBody(rp));
		/** The robot's face, and the side of it (1 left of its heading, -1 right) the robot is on. */
		const face: V3 = [rh[12], rh[13] + 0.1, rh[14]];
		const robotSide = Math.sign(turnTo(m.h, headingOf(rmv.x - m.x, rmv.z - m.z))) || 1;
		/** Turns its head to a place (yaw and pitch, from the body's middle), by `k`. */
		const toward = (p: V3, k: number) => {
			const dx = p[0] - m.x;
			const dz = p[2] - m.z;
			hy = lerp(hy, clamp(turnTo(m.h + bend / 2, headingOf(dx, dz)), -1.45, 1.45), k);
			hp = lerp(hp, clamp(Math.atan2(p[1] - 0.45, Math.hypot(dx, dz)), -0.6, 0.8), k);
		};
		/** Its head tipped up to a place high over it (a bird perched): as `toward`, but the head goes further back. */
		const upTo = (p: V3, k: number) => {
			const dx = p[0] - m.x;
			const dz = p[2] - m.z;
			hy = lerp(hy, clamp(turnTo(m.h + bend / 2, headingOf(dx, dz)), -1.45, 1.45), k);
			hp = lerp(hp, clamp(Math.atan2(p[1] - 0.45 - 0.35 * this.rear0, Math.hypot(dx, dz)), -0.6, 1.0), k);
		};
		const sc = sim.scene;
		/** The feet as drawn: the stepper's, but for a fore paw an act lifts off the ground (`pawLift`, `dig`). */
		let paws = feet;
		switch (a) {
			case 'beg': {
				// Sat close, looking up into its face; ears up, a tilt of the head this way and that; the tail sweeping the
				// ground behind; a little bounce. Waiting, after the nudge: the same, keener.
				const k = smooth(0, 0.45, at);
				const keen = sc.phase === 'nudged' ? 1 : 0;
				toward(face, k);
				hr += (0.24 + 0.08 * keen) * Math.sin(at * 1.25) * k;
				neck = lerp(neck, 1.05, k);
				ty = [ty[0] + 0.32 * Math.sin(at * BEG.sweep) * k, ty[1] + 0.38 * Math.sin(at * BEG.sweep - 0.9) * k, ty[2] + 0.3 * Math.sin(at * BEG.sweep - 1.8) * k];
				wag = 0;
				rise = (0.01 + 0.008 * keen) * Math.abs(Math.sin(at * BEG.sweep)) * k;
				earBack = 0;
				earTurn = [0, 0];
				lookFree = 0;
				break;
			}
			case 'nudge': {
				// Twice: the nose into the robot's leg, low, eyes half shut, and back.
				const n = clamp(bump(at, NUDGE.at[0], 0.17) + 0.75 * bump(at, NUDGE.at[1], 0.15));
				const leg: V3 = [rmv.x + (m.x - rmv.x) * 0.3, 0.3, rmv.z + (m.z - rmv.z) * 0.3];
				toward(lerp3(face, leg, smooth(0, 0.3, at)), 1);
				bow = 0.32 * n;
				neck = lerp(1, 0.5, n);
				hp -= 0.12 * n;
				shut = 0.5 * n;
				earBack = 0.3 * n;
				ty = [ty[0] + 0.25 * Math.sin(at * 3), ty[1], ty[2]];
				lookFree = 0;
				break;
			}
			case 'leanInto': {
				// The hand on its head: eyes shut, ears laid back with it, the head ducked a little into the hand (the
				// crown and the back of the neck given to it from above, the robot's shoulder over them) and rolled toward
				// it, a slow wag; leant a little into the robot.
				const k = smooth(0, 0.5, at);
				toward(face, 0.55 * k);
				hp += -0.2 * k;
				hr += 0.3 * robotSide * k + 0.05 * Math.sin(at * 1.4) * k;
				neck = lerp(neck, 0.7, k);
				shut = 0.92 * k;
				earBack = 0.8 * k;
				earTurn = [0, 0];
				roll = 0.05 * robotSide * k;
				wag = 0.16 * k;
				wagHz = 0.65;
				fluff = 1 + 0.08 * k;
				lookFree = 0;
				break;
			}
			case 'content': {
				// Eyes opening slow, a lick of the lips, the tail going.
				const k = span(at, 0, this.actDur, 0.3);
				shut = 0.6 * (1 - smooth(0.2, 1.0, at));
				jaw = 0.3 * bump(at, 0.55, 0.1);
				toward(face, 0.6 * k);
				hr += 0.12 * robotSide * k;
				wag = 0.3 * k;
				wagHz = 1.8;
				earBack = 0.3 * (1 - smooth(0.4, 1.2, at));
				earTurn = [0, 0];
				lookFree = 0;
				break;
			}
			case 'sad':
			case 'sigh': {
				// Low: ears back and down, eyes open (curled, it does not sleep), the head low. Its hand on it: the eyes
				// close. A sigh: a big breath in, the head lifting with it, out, and down lower.
				this.soothed = ease(this.soothed, sc.phase === 'touch' ? 1 : 0, dt, 0.6);
				const touched = this.soothed;
				shut = curl ? lerp(0.32, 0.78, touched) : lerp(0.25, 0.7, touched);
				earBack = 0.95 - 0.25 * touched;
				earTurn = [-0.15, -0.15];
				hp -= standing ? 0.3 : 0.08;
				if (standing) {
					neck = lerp(neck, 0.35, 0.8);
					tu = [-0.85, 0.05, 0.1];
					wag = 0;
				}
				if (a === 'sigh') {
					heave = bump(at, SIGH.inhale, 0.38) - 0.4 * bump(at, SIGH.exhale, 0.3);
					hp += 0.14 * bump(at, SIGH.inhale - 0.05, 0.3) - 0.06 * bump(at, SIGH.exhale, 0.3);
					shut = Math.max(shut, 0.7 * bump(at, 1.1, 0.4));
				}
				lookFree = 0;
				break;
			}
			case 'press': {
				// Head up off its paws and into the robot's side, the cheek rubbed against it; eyes shut; curled round toward it.
				const k = smooth(0, 0.6, at);
				const side: V3 = [rmv.x + (m.x - rmv.x) * 0.2, 0.42, rmv.z + (m.z - rmv.z) * 0.2];
				toward(side, k);
				hr += (0.35 * robotSide + 0.08 * Math.sin(at * 1.6)) * k;
				neck = lerp(neck, 0.95, k);
				bend = lerp(bend, 0.4 * robotSide, k);
				shut = 0.8 * k;
				earBack = 0.6 * k;
				wag = 0.12 * k;
				wagHz = 0.7;
				lookFree = 0;
				break;
			}
			case 'wiggle': {
				// Every part of its back end going: hips swung side to side, the tail a blur, a play bow; ears back, eyes
				// squeezed, looking up at it. (Calmer under the hand.)
				const k = smooth(0, 0.3, at);
				const calm = sc.phase === 'pat' ? 0.4 : 1;
				const w = at * Math.PI * 2 * WIGGLE.hz;
				bend += 0.34 * Math.sin(w) * k * calm;
				roll = 0.08 * Math.sin(w + 1) * k * calm;
				bow = 0.22 * k;
				rise = 0.02 * Math.abs(Math.sin(w)) * k * calm;
				tu = [0.35, 0.25, 0.2];
				wag = 0.75 * k * calm;
				wagHz = 3.8;
				earBack = 0.55 * k;
				shut = 0.35 * k + 0.4 * (1 - calm);
				toward(face, k);
				hr += 0.15 * Math.sin(w * 0.5) * k;
				fluff = 1 + 0.12 * k;
				lookFree = 0;
				break;
			}
			case 'tailSweep': {
				// Sat in the grass, idle: the tail swept to and fro along the ground behind it.
				const k = span(at, 0.3, this.actDur + 10, 0.5);
				const sw = 0.15 * Math.sin(at * 2.4) * (1 - smooth(TAIL_FIRE.sweep - 0.6, TAIL_FIRE.sweep, at));
				aim = [this.fireAt[0] + Math.sin(m.h) * sw, this.fireAt[1], this.fireAt[2] + Math.cos(m.h) * sw];
				aimW = 0.8 * k;
				break;
			}
			case 'startle': {
				// A jump: ears flat, fur and tail up, eyes on the fire.
				const st = bump(at, 0.12, 0.12);
				rise = 0.1 * st;
				hunker = 0.55 * smooth(0, 0.15, at);
				earBack = 1;
				fluff = 1 + 0.45 * smooth(0, 0.2, at);
				tu = [0.25, 0.15, -0.1];
				// (A tail still laid where it swept, as it caught, is let go of over a moment, not flung up in a step.)
				aimW = this.aimW * (1 - smooth(0, 0.4, at));
				toward([sim.blaze.x, 0.15, sim.blaze.z], smooth(0, 0.12, at));
				lookFree = 0;
				break;
			}
			case 'fret': {
				// From the fire to the robot and back: low, ears flat, tail down.
				const k = smooth(0, 0.3, at);
				const which = Math.floor(at / 1.3) % 2;
				toward(which ? face : [sim.blaze.x, 0.15, sim.blaze.z], 0.85 * k);
				hunker = 0.35 * k;
				earBack = 0.9 * k;
				tu = [-0.7, 0.1, 0.15];
				wag = 0;
				fluff = 1 + 0.2 * k;
				lookFree = 0;
				break;
			}
			case 'sheepish': {
				// Sorry: head low, looking up at it from under its brows, ears back, tail tucked, the flame small.
				const k = smooth(0, 0.5, at);
				toward(face, 0.55 * k);
				hp -= 0.32 * k;
				neck = lerp(neck, 0.45, k);
				earBack = 0.8 * k;
				earTurn = [-0.2 * k, -0.2 * k];
				tu = [-0.9, -0.05, 0.05];
				wag = 0.04;
				hr += 0.12 * robotSide * k;
				lookFree = 0;
				break;
			}
			case 'yawn': {
				// The head goes back, the mouth wide, eyes shut, ears flat; then a lick of the lips.
				const k = span(at, YAWN.open, YAWN.shut, YAWN.ease);
				jaw = k + 0.25 * bump(at, YAWN.lick, 0.07);
				hp += 0.42 * k;
				neck += 0.1 * k;
				shut = smooth(0.2, 0.5, at) * (1 - smooth(1.3, 1.6, at));
				earBack = Math.max(earBack, 0.7 * k);
				bow += standing ? 0.12 * k : 0;
				lookFree = 0;
				break;
			}
			case 'stretch': {
				// Fore paws out, chest to the ground, tail up; then forward over them with the hind legs long. (Not down
				// onto a lump before it: with one under its nose the bow is a shallow one.)
				const room = clamp((this.deck.lows.at(m.x + 0.3 * Math.cos(m.h), m.z - 0.3 * Math.sin(m.h)) - 0.05) / 0.2);
				const front = span(at, 0.1, 1.3, 0.35) * room;
				const back = span(at, 1.25, 2.2, 0.3);
				bow = front;
				hunker = back * 0.9;
				hp += 0.25 * front + 0.15 * back;
				neck = lerp(neck, 0.35, front);
				tu = [0.5 * front + 0.1, 0.25, 0.2];
				earBack = 0.5 * front;
				shut = 0.8 * front;
				jaw = 0.25 * bump(at, 0.9, 0.2);
				lookFree = 0;
				break;
			}
			case 'shiver': {
				// Cold and wet: a quick tremble, fur up, down a little on its legs.
				const k = span(at, 0, this.actDur, SHIVER.ease);
				const w = at * SHIVER.swing;
				roll = 0.045 * k * Math.sin(w);
				hr += 0.07 * k * Math.sin(w + 1);
				fluff = 1 + 0.16 * k;
				earBack = Math.max(earBack, 0.5 * k);
				hunker = 0.25 * k;
				break;
			}
			case 'shake': {
				// A shake that starts at the nose and runs down to the tail.
				const k = Math.pow(Math.sin(Math.PI * u), 0.6);
				const w = at * SHAKE.swing;
				hr += 0.55 * k * Math.sin(w);
				roll = 0.22 * k * Math.sin(w - 1.0);
				ty = [0.5 * k * Math.sin(w - 2.0), 0.6 * k * Math.sin(w - 2.8), 0.6 * k * Math.sin(w - 3.6)];
				earBack = 0.5 * k;
				shut = k;
				fluff = 1 + 0.35 * k;
				lookFree = 0;
				break;
			}
			case 'sniff': {
				// Nose to the ground, working from side to side.
				const k = span(at, 0, this.actDur, SNIFF.ease);
				neck = lerp(neck, -0.86, k);
				hp += -0.5 * k + 0.05 * Math.sin(at * SNIFF.bob) * k;
				hy += 0.4 * Math.sin(at * 2.6) * k;
				tu = [lerp(tu[0], -0.2, k), 0.15, 0.1];
				wag = 0.1;
				wagHz = 2.2;
				lookFree = 0;
				break;
			}
			case 'trail': {
				// On a scent, walking: nose low and working it from side to side, ears forward, the tail out level.
				const k = smooth(0, 0.4, at);
				neck = lerp(neck, -0.45, k);
				hp += (-0.4 + 0.05 * Math.sin(at * SNIFF.bob)) * k;
				hy += 0.3 * Math.sin(at * 2.2) * k;
				earTurn = [0, 0];
				tu = [lerp(tu[0], -0.12, k), 0.15, 0.12];
				wag = 0.08;
				wagHz = 1.8;
				lookFree = 1 - k;
				break;
			}
			case 'pawLift': {
				// Stock still, one fore paw held up and drawn back, ears forward, head up and a little cocked: listening.
				const k = span(at, 0, this.actDur, PAWLIFT.ease);
				const i = (this.actDur * 7) % 2 < 1 ? 0 : 1;
				if (standing && !m.path)
					paws = feet.map((f, j) => (j === i ? { ...f, x: f.x - Math.cos(m.h) * 0.035 * k, z: f.z + Math.sin(m.h) * 0.035 * k, y: f.y + PAWLIFT.lift * k, planted: false } : f));
				neck = lerp(neck, 0.95, k);
				hp += 0.08 * k;
				hr += (i ? 0.14 : -0.14) * k;
				earTurn = [0, 0];
				earBack = 0;
				tu = [lerp(tu[0], 0.05, k), 0.2, 0.15];
				wag = 0;
				lookFree = 1;
				break;
			}
			case 'dig': {
				// Head down at it, the fore paws scraping back in turn, the tail up and going.
				const k = span(at, 0, this.actDur, DIG.ease);
				bow = 0.4 * k;
				neck = lerp(neck, -0.6, k);
				hp += -0.45 * k + 0.04 * Math.sin(at * DIG.stroke * 2) * k;
				earTurn = [0, 0];
				tu = [lerp(tu[0], 0.35, k), 0.2, 0.15];
				wag = 0.15 * k;
				wagHz = 2.4;
				lookFree = 0;
				if (standing && !m.path)
					paws = feet.map((f, j) => {
						if (j > 1) return f;
						const w = at * DIG.stroke + j * Math.PI;
						const back = 0.05 * Math.cos(w) * k;
						return { ...f, x: f.x - Math.cos(m.h) * back, z: f.z + Math.sin(m.h) * back, y: f.y + 0.05 * Math.max(0, Math.sin(w)) * k, planted: k < 0.02 && f.planted };
					});
				break;
			}
			case 'sneeze': {
				// A breath in, the head drawn back and up, eyes screwing shut; snapped down at `SNEEZE.at` (the sneeze);
				// a shake of the head after.
				const back = smooth(0.05, SNEEZE.at, at) * (1 - smooth(SNEEZE.at, SNEEZE.at + SNEEZE.snap, at));
				const down = smooth(SNEEZE.at, SNEEZE.at + SNEEZE.snap, at) * (1 - smooth(SNEEZE.at + 0.15, this.actDur, at));
				const shake = smooth(SNEEZE.at + 0.1, SNEEZE.at + 0.2, at) * (1 - smooth(SNEEZE.at + 0.2, this.actDur, at));
				neck = lerp(lerp(neck, 0.9, back), 0.2, down);
				hp += 0.35 * back - 0.5 * down;
				hr += 0.25 * Math.sin((at - SNEEZE.at) * 30) * shake;
				jaw = 0.3 * back;
				shut = Math.max(back, down);
				earBack = 0.6 * Math.max(back, down);
				bow = 0.15 * down;
				lookFree = 0;
				break;
			}
			case 'reflect': {
				// Head down over the water; a tilt one way, then the other; an ear turned; a paw is not risked.
				const k = span(at, 0, this.actDur, 0.5);
				neck = lerp(neck, -0.55, k);
				hp += -0.55 * k;
				hr += 0.32 * Math.sin(at * 2.1) * k;
				tu = [lerp(tu[0], 0.1, k), 0.2, 0.15];
				wag = 0.12 * k;
				wagHz = 1.4;
				earTurn = [0, 0];
				lookFree = 0;
				break;
			}
			case 'hackles':
			case 'growl':
			case 'bark': {
				// At the eyes in the dark (`visitorPart`): stood stiff, a little crouched, the head level and thrust at them,
				// ears pricked forward, the tail held low and still, bushed. A growl: the head lower, the lips drawn back a
				// little, ears half back, the jaw working with it. A bark: the head jerked up and forward, the mouth snapped
				// open and shut.
				const k = smooth(0, 0.25, at);
				if (sim.visitorHere) toward(sim.visitorLook(), k);
				neck = lerp(neck, 0.55, k);
				hunker = 0.14 * k;
				earBack = 0;
				earTurn = [0, 0];
				tu = [-0.62, 0.02, 0.06];
				wag = 0;
				if (a === 'growl') {
					const g = span(at, 0, this.actDur, GROWL.ease);
					hp -= 0.14 * g;
					neck = lerp(neck, 0.4, g);
					earBack = 0.35 * g;
					jaw = (0.05 + 0.025 * Math.sin(at * 31) * Math.sin(at * 7)) * g;
					hunker += 0.08 * g;
				} else if (a === 'bark') {
					const b = bump(at, BARK.at, BARK.open);
					hp += 0.22 * b;
					neck = lerp(neck, 0.8, b);
					jaw = 0.32 * b;
					hunker = Math.max(0, hunker - 0.1 * b);
				}
				lookFree = 0;
				break;
			}
			case 'alert': {
				neck = 1;
				earTurn = [0, 0];
				tu = [0.3, 0.3, 0.2];
				lookFree = 1;
				break;
			}
			case 'scratchEar':
			case 'sleepyLook': {
				const k = span(at, 0, this.actDur, 0.4);
				neck = lerp(neck, 0.6, k);
				hr += 0.2 * k;
				shut = 0.55 * k;
				earTurn = [0.6 * k, 0];
				lookFree = k * 0.7;
				break;
			}
			case 'excited': {
				// Stock still at the sight of it: tall, ears pricked forward, the head tipped back to it, mouth a little
				// open; the tail up high and going hard.
				const k = smooth(0, 0.2, at);
				upTo(sim.birdHead(this.birdAt), k);
				neck = lerp(neck, 1, k);
				jaw = 0.12 * k;
				earBack = 0;
				earTurn = [0, 0];
				tu = [0.75, 0.45, 0.3];
				wag = 0.3 * k;
				wagHz = EXCITED.wagHz;
				lookFree = 0;
				break;
			}
			case 'spot': {
				// At the sight of the squirrel (`Fox.chasePart`): stock still and tall, the head to it, ears pricked, the
				// tail held still; let go again over the last fifth of a second, as it is off after it.
				const k = span(at, 0, this.actDur, 0.2);
				const p = sim.squirrel.at(sim.time).p;
				upTo([p[0], p[1] + 0.12, p[2]], k);
				neck = lerp(neck, 1, k);
				jaw = 0.1 * k;
				earBack *= 1 - k;
				earTurn = [earTurn[0] * (1 - k), earTurn[1] * (1 - k)];
				wag *= 1 - k;
				lookFree *= 1 - k;
				break;
			}
			case 'creep': {
				// Closer under it, low on bent legs, the head up to it all the way; the tail still high and going.
				upTo(sim.birdHead(this.birdAt), 1);
				hunker = 0.45;
				neck = lerp(neck, 0.85, 0.8);
				earBack = 0;
				earTurn = [0, 0];
				tu = [0.55, 0.35, 0.25];
				wag = 0.2;
				wagHz = 6;
				lookFree = 0;
				break;
			}
			case 'rearUp': {
				// Twice a spring: the weight back onto the haunches, a quick lunge up off the hind legs with the fore legs
				// reaching up and out at it, the head and neck stretched up to it, a pause at the top swiping the air, and
				// a drop back onto the fore paws, sinking into the landing; the tail out behind and low, sweeping, to
				// balance it; eyes on the bird all the while.
				let up = 0;
				for (const sp of REAR.springs) {
					const u = sp + REAR.lunge + REAR.top;
					up = Math.max(up, smooth(sp, sp + REAR.lunge, at) * (1 - smooth(u, u + REAR.drop, at)));
					const load = smooth(sp - REAR.load, sp - 0.05, at) * (1 - smooth(sp, sp + 0.06, at));
					const land = smooth(u + REAR.drop * 0.6, u + REAR.drop + 0.08, at) * (1 - smooth(u + REAR.drop + 0.1, u + REAR.drop + 0.45, at));
					hunker = Math.max(hunker, 0.75 * load, 0.4 * land);
					rise += 0.07 * Math.sin(Math.PI * clamp((at - sp) / REAR.hopAir));
				}
				rear = up;
				paw = at * REAR.batHz;
				upTo(sim.birdHead(this.birdAt), 1);
				neck = 1;
				jaw = (0.15 + 0.1 * Math.sin(at * 7)) * up;
				earBack = 0;
				earTurn = [0, 0];
				tu = [lerp(0.6, -0.05, up), lerp(0.4, 0.08, up), lerp(0.3, 0.12, up)];
				ty = [0.22 * Math.sin(at * 4.5) * up, 0.3 * Math.sin(at * 4.5 - 0.8) * up, 0.35 * Math.sin(at * 4.5 - 1.6) * up];
				wag = 0;
				lookFree = 0;
				break;
			}
			case 'hopeful': {
				// Down again: one more look up at it, the head cocked one way and the other, ears up; the tail slow.
				const k = smooth(0, 0.3, at);
				upTo(sim.birdHead(this.birdAt), k);
				hr += 0.3 * Math.sin(at * 2.4) * k;
				neck = lerp(neck, 1, k);
				earBack = 0;
				earTurn = [0, 0];
				tu = [0.35, 0.25, 0.2];
				wag = 0.12;
				wagHz = 3;
				lookFree = 0;
				break;
			}
			case 'gazeUp': {
				// Sat staring up at it, the tail swishing along the ground behind.
				const k = smooth(0, 0.5, at);
				upTo(sim.birdHead(this.birdAt), k);
				neck = lerp(neck, 1, k);
				earTurn = [0, 0];
				ty = [ty[0] + 0.3 * Math.sin(at * 2.2) * k, ty[1] + 0.35 * Math.sin(at * 2.2 - 0.9) * k, ty[2] + 0.3 * Math.sin(at * 2.2 - 1.8) * k];
				lookFree = 0;
				break;
			}
			case 'thornYelp': {
				// Stepped on it: a start and a yelp, a little hop off the paw, the paw snatched up and shaken; the head down to it.
				const Y = THORN.yelp;
				const i = sim.thorn.paw;
				const up = smooth(Y.at, Y.at + 0.1, at) * (1 - smooth(this.actDur - 0.35, this.actDur, at));
				const shake = span(at, Y.shake, Y.shake + Y.shakeDur, 0.1);
				rise += 0.04 * Math.sin(Math.PI * clamp((at - Y.at) / (2 * (Y.hop - Y.at))));
				hunker += 0.2 * bump(at, Y.at + 0.03, 0.08);
				if (standing) paws = this.heldPaw(feet, i, -0.03 + 0.022 * Math.sin(at * Y.shakeHz) * shake, 0.09 + 0.018 * Math.sin(at * Y.shakeHz + 1.3) * shake, up);
				const look = smooth(Y.at + 0.15, Y.at + 0.45, at);
				hy = lerp(hy, i === 0 ? 0.55 : -0.55, look);
				hp = lerp(hp, -0.45, look);
				neck = lerp(neck, 0.55, look);
				jaw = 0.32 * bump(at, Y.at + 0.07, 0.09);
				shut = 0.8 * bump(at, Y.at + 0.07, 0.1);
				earBack = 0.75 * smooth(Y.at, Y.at + 0.08, at) * (1 - 0.4 * smooth(1.0, this.actDur, at));
				tu = [lerp(tu[0], -0.75, up), 0.15, 0.1];
				wag = 0;
				lookFree = 0;
				break;
			}
			case 'lickPaw': {
				// Sat, the sore paw up to its muzzle, the head down over it, licking at the pad.
				const L = THORN.lick;
				const i = sim.thorn.paw;
				const k = span(at, 0, this.actDur, 0.4);
				paws = this.heldPaw(feet, i, 0.1, 0.1, k, 0.5);
				hy = lerp(hy, i === 0 ? 0.3 : -0.3, k);
				hp = lerp(hp, -0.62, k);
				neck = lerp(neck, 0.35, k);
				jaw = 0.13 * Math.max(0, Math.sin((at - L.at) * L.hz)) * span(at, L.at, L.at + L.long, 0.1);
				shut = 0.55 * k;
				earBack = 0.35 * k;
				lookFree = 0;
				break;
			}
			case 'pawOut': {
				// Sat before the robot, the sore paw held out to it as far as it goes, ears back, looking up at it from under
				// its brows, the head a little on one side; the tail flat. Once the robot has the paw it turns its head right
				// away from it, up and round over its far shoulder, the side away from the eye (as a dog does while its paw is
				// seen to, wincing; and so from the eye, which the robot faces over the paw, nothing is before the paw, the
				// robot's fingers at it or the thorn coming out: turned to the eye instead, its face would be right over
				// them). At the tug a flinch: eyes shut tight, ears flat, the head further round (the paw kept where it is); then it settles, eyes soft.
				const i = sim.thorn.paw;
				const k = smooth(0, 0.9, at);
				paws = this.heldPaw(feet, i, THORN_PAW[0] - FX.feet[i][0], THORN_PAW[1] - FX.ankle, k, 0.4);
				// (The paw held out gives way to the robot's arms and barrel, where they do not have it in hand: it walking off
				// past it once it has let go swept an elbow through it. It is let down toward where it stood, by as much as
				// keeps it a little off them.)
				const holds = sim.robot.act;
				if (holds !== 'pawTake' && holds !== 'thornPull' && holds !== 'bandageWrap' && holds !== 'pawLet' && sim.robot.mover.level === m.level) {
					const held = this.heldPaw(feet, i, THORN_PAW[0] - FX.feet[i][0], THORN_PAW[1] - FX.ankle, 1, 0.4)[i];
					const py = groundAt(held.x, held.z, m.level) + held.y + 0.03;
					let room = Infinity;
					for (const b of sim.robot.limbs.concat(sim.robot.barrel)) room = Math.min(room, Math.hypot(b.p[0] - held.x, b.p[1] - py, b.p[2] - held.z) - b.r - 0.03);
					const give = clamp((room - 0.015) / 0.06);
					if (give < 1) paws = this.heldPaw(feet, i, THORN_PAW[0] - FX.feet[i][0], THORN_PAW[1] - FX.ankle, k * give, 0.4);
				}
				const since = t - sim.thorn.tugAt;
				const flinch = smooth(0, 0.07, since) * (1 - smooth(0.25, THORN.pull.relax, since));
				const eased = smooth(0.3, THORN.pull.relax, since);
				const ra = sim.robot.act;
				this.averted = ease(this.averted, ra === 'pawTake' || ra === 'thornPull' || ra === 'bandageWrap' || ra === 'pawLet' || sim.robot.pose.lean > 0.3 ? 1 : 0, dt, 0.2);
				const av = smooth(0, 1, this.averted);
				toward(face, k * (1 - av));
				// (Round to its side away from the eye, which looks from +x+z: heading -π/4.)
				const eyeSide = Math.sign(turnTo(m.h, -Math.PI / 4)) || 1;
				hy = lerp(hy, -eyeSide * (THORN_AWAY + 0.2 * flinch), k * av);
				hp = lerp(hp, 0.2, k * av);
				hp += -0.12 * k * (1 - av) - 0.1 * flinch;
				neck = lerp(neck, 0.8, k) + 0.1 * av - 0.12 * flinch;
				hr += 0.2 * k * (1 - eased);
				shut = Math.max(0.15 * k, flinch, 0.35 * eased);
				earBack = Math.min(1, (0.55 - 0.3 * eased) * k + 0.4 * flinch + 0.6 * av);
				earTurn = [0, 0];
				tu = [-0.15, 0.0, 0.02];
				wag = 0.02 + 0.05 * eased;
				lookFree = 0;
				break;
			}
			case 'pawTest': {
				// Stood, it looks down at the paw and sets it down by itself, carefully: touched down at `THORN.test.at`, its
				// weight on it after.
				const i = sim.thorn.paw;
				const down = smooth(0.1, THORN.test.at, at);
				if (standing) paws = this.heldPaw(feet, i, -0.03 * (1 - down), THORN.limp.lift * (1 - down), at < THORN.test.at ? 1 : 0);
				hy = lerp(hy, i === 0 ? 0.35 : -0.35, smooth(0, 0.3, at));
				hp = lerp(hp, -0.4, smooth(0, 0.3, at));
				neck = lerp(neck, 0.6, smooth(0, 0.3, at));
				earBack = 0;
				earTurn = [0, 0];
				tu = [lerp(tu[0], -0.35, 0.5), tu[1], tu[2]];
				lookFree = 0;
				break;
			}
			case 'handLick': {
				// Its tongue to the robot's hand held down to it: twice, eyes half shut, the tail going.
				const rb = robotBones(rp, this.thornBuf);
				const hand = sim.robot.leadR ? rb.handR : rb.handL;
				toward(hand, smooth(0, 0.3, at));
				neck = lerp(neck, 0.45, smooth(0, 0.3, at));
				const lick = Math.max(bump(at, THORN.thanks.at[0], 0.08), 0.8 * bump(at, THORN.thanks.at[1], 0.08));
				jaw = 0.2 * lick;
				hp += 0.08 * lick;
				shut = 0.45;
				earBack = 0.2;
				wag = 0.35;
				wagHz = 2.6;
				lookFree = 0;
				break;
			}
			case 'bandagePull': {
				// Sat, the bandaged paw up to its mouth; it takes the strip in its teeth (`bite`), pulls it off with a toss
				// of its head (`pull`), holds it a moment, and drops it (`drop`), the paw back down.
				const O = THORN.off;
				const i = sim.thorn.paw;
				const k = span(at, 0, O.pull + 0.25, 0.4);
				paws = this.heldPaw(feet, i, 0.1, 0.1, k, 0.5);
				const pulled = smooth(O.pull - 0.1, O.pull + 0.15, at) * (1 - smooth(O.drop, this.actDur, at));
				hy = lerp(lerp(hy, i === 0 ? 0.3 : -0.3, k), i === 0 ? -0.5 : 0.5, pulled);
				hp = lerp(lerp(hp, -0.6, k), 0.15, pulled);
				neck = lerp(lerp(neck, 0.35, k), 0.85, pulled);
				jaw = 0.16 * smooth(0.3, O.bite - 0.15, at) * (1 - smooth(O.bite - 0.15, O.bite, at)) + 0.05 * pulled + 0.22 * bump(at, O.drop + 0.05, 0.1);
				shut = 0.3 * k;
				earBack = 0.2;
				wag = 0.1 * pulled;
				lookFree = 0;
				break;
			}
			case 'stalk':
			case 'freeze': {
				// Stalking a bird on the ground (`stalkPart`): down low on bent legs, chest and hips a quarter lower than
				// stood, the chest a little the lower; the head level and thrust at it, ears forward; the tail low and
				// straight but for its tip twitching. Frozen: stock still mid-step, the fore paw that was coming forward held
				// up (`freezeUp`), not a twitch. (The crouch is timed from `lowFrom`: a freeze or a creep does not begin it again.)
				const fz = a === 'freeze';
				const k = smooth(0, 0.35, t - this.lowFrom);
				hunker = 1 * k;
				bow = 0.45 * k;
				toward(sim.birdHead(this.birdAt), k);
				hp = lerp(hp, -0.05, 0.5 * k);
				neck = lerp(neck, 0.3, k);
				earBack = 0;
				earTurn = [0, 0];
				tu = [lerp(tu[0], -0.02, k), 0, 0.03];
				ty = [0, 0, fz ? 0 : 0.35 * Math.sin(at * 11) * Math.max(0, Math.sin(at * 1.7))];
				wag = 0;
				lookFree = 0;
				break;
			}
			case 'shimmy': {
				// Before the dash: from the stalk's crouch the chest goes lower still and the haunches up, wiggling side to
				// side, the head level and still on it; the tail low and twitching.
				const k = smooth(0, 0.25, at);
				bow = lerp(0.45, 0.8, k);
				hunker = lerp(1, 0.6, k);
				bend += 0.12 * Math.sin(at * 22) * smooth(0.15, 0.4, at);
				toward(sim.birdHead(this.birdAt), 1);
				neck = lerp(neck, 0.2, k);
				earBack = 0;
				earTurn = [0, 0];
				tu = [0.02, 0.02, 0.05];
				ty = [0.2 * Math.sin(at * 22), 0.1 * Math.sin(at * 22 - 1), 0.3 * Math.sin(at * 13)];
				wag = 0;
				lookFree = 0;
				break;
			}
			case 'dash': {
				// Bounding at it: up and stretched out in the air, gathered as it comes down; ears back, the tail out behind.
				const v = clamp(at / this.airDur);
				rise = 0.1 * Math.sin(Math.PI * v);
				bow = -0.35 * Math.sin(Math.PI * v) + 0.2 * smooth(0.7, 1, v);
				toward(sim.birdHead(this.birdAt), 1);
				neck = 0.45;
				earBack = 0.5;
				tu = [0.25, 0.1, 0.05];
				ty = [0, 0, 0];
				wag = 0;
				lookFree = 0;
				break;
			}
			case 'snap': {
				// At it as it goes up: the jaws snapped up after it and a fore paw swiped, half up off the ground.
				const up = Math.sin(Math.PI * clamp(at / this.actDur));
				rear = 0.35 * up;
				paw = at * REAR.batHz;
				upTo(sim.birdHead(this.birdAt), 1);
				hp += 0.25 * up;
				neck = 1;
				jaw = 0.5 * Math.max(0, Math.sin(Math.PI * clamp(at / 0.25)));
				earBack = 0;
				earTurn = [0, 0];
				tu = [0.3, 0.15, 0.1];
				wag = 0;
				lookFree = 0;
				break;
			}
			case 'skid': {
				// Pulled up: braced back on its fore legs, the head coming up after it.
				const k = 1 - smooth(0.2, this.actDur, at);
				bow = -0.3 * k;
				hunker = 0.3 * k;
				upTo(sim.birdHead(this.birdAt), smooth(0, 0.3, at));
				neck = lerp(neck, 0.9, smooth(0, 0.3, at));
				earBack = 0.2 * k;
				tu = [0.35, 0.2, 0.1];
				lookFree = 0;
				break;
			}
			case 'huff': {
				// A huff: a short snort and a shake of the head, ears back a moment, the tail flicked down.
				const k = span(at, 0, this.actDur, 0.15);
				hp += -0.15 * k;
				hr += 0.25 * Math.sin(at * 20) * (1 - smooth(0.1, this.actDur, at)) * k;
				jaw = 0.08 * Math.sin(Math.PI * clamp(at / 0.2));
				earBack = 0.45 * k;
				tu = [lerp(tu[0], 0.05, k), 0.05, 0];
				wag = 0;
				lookFree = 1 - k;
				break;
			}
			case 'crouch': {
				// The wind-up: chest low, haunches up and wriggling, eyes on it.
				const k = smooth(0, 0.3, at);
				bow = 0.75 * k;
				hunker = 0.25 * k;
				bend += 0.14 * Math.sin(at * 30) * smooth(0.25, 0.6, at);
				neck = lerp(neck, 0.25, k);
				hp += 0.2 * k;
				tu = [0.1, 0.1, 0.1];
				ty = [0.25 * Math.sin(at * 30), 0, 0];
				earTurn = [0, 0];
				lookFree = 1;
				break;
			}
			case 'gather': {
				// The gathering before a jump up or down the machine (`jump`): low on its haunches and still, its head
				// held on where it will land (`gaze`), whatever else would have its eye.
				const k = smooth(0, 0.3, at);
				bow = 0.6 * k;
				hunker = 0.3 * k;
				neck = lerp(neck, 0.4, k);
				const g = this.gaze;
				if (g) {
					const dx = g[0] - m.x;
					const dz = g[2] - m.z;
					hy = lerp(hy, clamp(turnTo(m.h, headingOf(dx, dz)), -0.4, 0.4), k);
					hp = lerp(hp, clamp(Math.atan2(g[1] - raised(m.level, m.x, m.z) - 0.45, Math.hypot(dx, dz)), -0.5, 0.7), k);
				}
				tu = [0.1, 0.1, 0.1];
				earTurn = [0, 0];
				lookFree = 0;
				break;
			}
			case 'jump': {
				// Up and down the machine (`jump`): stretched out off the hind legs, gathered over the top, reaching down to land.
				const v = m.flight ? m.flight.t / m.flight.dur : 1;
				bow = -0.35 * Math.sin(Math.PI * Math.min(1, v * 1.5)) + 0.45 * smooth(0.7, 1, v);
				neck = 0.5;
				hp += 0.15 - 0.45 * smooth(0.55, 1, v);
				tu = [0.45, 0.2, 0.1];
				earBack = 0.5;
				lookFree = 0;
				break;
			}
			case 'leap': {
				const v = clamp(at / 0.4);
				rise = 0.24 * Math.sin(Math.PI * v);
				bow = -0.5 * Math.sin(Math.PI * Math.min(1, v * 1.4)) + 0.55 * smooth(0.6, 1, v);
				neck = 0.55;
				hp += 0.1 - 0.5 * smooth(0.5, 1, v);
				tu = [0.5, 0.2, 0.1];
				earBack = 0.6;
				lookFree = 0;
				break;
			}
			case 'land': {
				// Down on the fore paws, then up, looking for where it went.
				const k = 1 - smooth(0, 0.5, at);
				bow = 0.7 * k;
				neck = lerp(neck, 0.1, k);
				hp += -0.5 * k;
				tu = [0.6, 0.3, 0.2];
				lookFree = 1 - k;
				break;
			}
			case 'watchKeys': {
				neck = 1;
				earTurn = [0, 0];
				hr += 0.14 * Math.sin(at * 1.4);
				lookFree = 1;
				break;
			}
			case 'tailTouch': {
				// Up; a look back over its shoulder; the tail lifts, hangs, and flicks back onto the terminal.
				const s = sim.story.s;
				const up = smooth(S.stand + 0.25, S.touch - 0.3, s);
				// Poised over the button, then onto it in a tenth of a second, a moment's rest there, and off.
				const hit = smooth(S.touch - 0.1, S.touch, s) * (1 - smooth(S.touch + 0.14, S.touch + 0.3, s));
				const down = smooth(S.touch + 0.2, S.touch + 0.9, s);
				const k = up * (1 - down);
				tu = [lerp(-0.4, 0.62, k), 0.3 * k, 0.2 * k];
				ty = [0, 0, 0];
				wag = 0;
				aim = [TAIL_TOUCH[0] + 0.02 * (1 - hit), TAIL_TOUCH[1] + 0.13 * (1 - hit), TAIL_TOUCH[2] + 0.13 * (1 - hit)];
				aimW = k;
				hy += -1.25 * k;
				hp += 0.15 * k;
				neck = 0.9;
				bow = 0.2 * hit;
				hunker = -0.25 * hit;
				earTurn = [0, 0];
				earBack = 0.3 * hit;
				fluff = 1 + 0.25 * hit;
				lookFree = 0;
				break;
			}
			case 'watchFire': {
				const d = PLACES.door;
				neck = 1;
				earTurn = [0, 0];
				tu = [0.1, 0.25, 0.2];
				hy += clamp(turnTo(m.h, headingOf(d[0] - m.x, d[2] - m.z)), -1.2, 1.2) * 0.9;
				hp += 0.1;
				lookFree = 0;
				break;
			}
			case 'fluff': {
				// The fire catches: a start, ears flat then high, the tail straight up and twice its size.
				const st = bump(at, 0.12, 0.12);
				const k = smooth(0, 0.25, at);
				rise = 0.07 * st;
				hunker = 0.5 * st;
				earBack = 0.8 * st;
				fluff = 1 + 0.62 * k * (1 - 0.35 * smooth(1, 1.9, at));
				tu = [1.05 * k, 0.3 * k, -0.35 * k];
				ty = [0.08 * Math.sin(at * 24) * k, 0.1 * Math.sin(at * 24 - 1), 0.1 * Math.sin(at * 24 - 2)];
				wag = 0;
				neck = 1;
				hy += clamp(turnTo(m.h, headingOf(PLACES.door[0] - m.x, PLACES.door[2] - m.z)), -1.2, 1.2) * 0.9;
				hp += 0.2;
				lookFree = 0;
				break;
			}
			case 'happy': {
				// A bow, a bounce, the tail going like a flag.
				const k = span(at, 0, this.actDur, HAPPY.ease);
				bow = 0.5 * k * (0.5 + 0.5 * Math.sin(at * 5));
				rise = 0.035 * k * Math.abs(Math.sin(at * HAPPY.bounce));
				tu = [0.85, 0.2, 0.15];
				wag = 0.4 * k;
				wagHz = 2.6;
				neck = 0.95;
				hy += clamp(turnTo(m.h, headingOf(sim.robot.mover.x - m.x, sim.robot.mover.z - m.z)), -1.2, 1.2) * 0.9;
				hp += 0.3;
				hr += 0.18 * Math.sin(at * 3);
				earTurn = [0, 0];
				fluff = 1.15;
				lookFree = 0;
				break;
			}
		}
		// ---- a stalk's freeze (`stalkPart`): the fore paw that was coming forward held up, eased up as it freezes and down
		// again as it goes on (a step of its own after), never dropped in one frame ----
		this.freezeUp = clamp(this.freezeUp + ((a === 'freeze' && standing ? dt : -dt) / 0.15));
		if (this.freezeUp > 0 && standing && paws === feet) {
			const lift = smooth(0, 1, this.freezeUp);
			const i = this.freezePaw;
			paws = feet.map((f, j) => (j === i ? { ...f, x: f.x - Math.cos(m.h) * 0.03 * lift, z: f.z + Math.sin(m.h) * 0.03 * lift, y: f.y + 0.05 * lift, planted: false } : f));
		}
		// ---- the thorn: the sore fore paw held up and tucked as it goes on three legs; the head nods as the sound fore
		// paw takes its weight, the chest leant over it ----
		if (this.sore !== null) this.soreWas = this.sore;
		this.limpK = ease(this.limpK, this.sore !== null && standing ? this.limpTo : 0, dt, 0.1);
		if (this.limpK > 0.002 && paws === feet && standing) {
			const i = this.soreWas;
			const k = this.limpK;
			paws = this.heldPaw(feet, i, -0.035, THORN.limp.lift * k + 0.008 * Math.sin(t * 4.2) * k, 1);
			const nod = bump(t - this.soundDown, 0.09, 0.1) * moving * k;
			hp -= THORN.limp.dip * 2.2 * nod;
			neck -= THORN.limp.dip * 2.5 * nod;
			roll += (i === 0 ? 1 : -1) * THORN.limp.lean * k * (0.5 + 0.5 * moving);
			earBack += 0.15 * k;
		}
		if (this.inScene && t - sc.poked[0] < 1.8) {
			const k = span(t - sc.poked[0], 0, 1.8, 0.35);
			hy = lerp(hy, clamp(turnTo(m.h, -Math.PI / 4), -1.3, 1.3), 0.7 * k);
			hp += 0.15 * k;
			earTurn = [0, 0];
			wag = Math.max(wag, 0.3 * k);
			wagHz = Math.max(wagHz, 2.2);
		}
		// ---- gait: the body rides its feet ----
		const fl = (lift[0] + lift[1]) * moving;
		const hl = (lift[2] + lift[3]) * moving;
		this.bobF = ease(this.bobF, -0.012 * fl + 0.018 * trot * (lift[0] + lift[1] > 0.6 ? 1 : -0.3), dt, 0.05);
		this.bobH = ease(this.bobH, -0.012 * hl + 0.018 * trot * (lift[2] + lift[3] > 0.6 ? 1 : -0.3), dt, 0.05);
		// Each girdle tips over the leg that carries it: shoulders and hips rise and fall by themselves.
		this.roll = ease(this.roll, 0.11 * (lift[0] - lift[1]) * moving * (1 - 0.6 * trot), dt, 0.07);
		this.rollH = ease(this.rollH, 0.11 * (lift[2] - lift[3]) * moving * (1 - 0.6 * trot), dt, 0.07);
		this.rise0 = ease(this.rise0, rise, dt, 0.03);
		this.rear0 = ease(this.rear0, rear, dt, 0.05);
		// ---- breath: quicker after a run, slow and deep asleep ----
		this.effort = ease(this.effort, m.v > 0.95 ? 1 : 0, dt, m.v > 0.95 ? 1.2 : 3.5);
		const rate = this.asleep ? SLEEP_BREATH : 0.45 + 1.3 * this.effort;
		this.breathT += dt * rate;
		const breath = 1 + (this.asleep ? 0.055 : 0.02 + 0.02 * this.effort) * Math.sin(this.breathT * Math.PI * 2);
		if (this.asleep) earTurn = [0.5 * e0, 0];

		// ---- the look: the pointer, or whatever has its eye ----
		const hC = m.h + bend / 2;
		if (!this.gaze && t > this.glanceAt && lookFree > 0.5 && !this.act) {
			// Left to itself it glances about: at the robot, at the butterfly, at nothing.
			const k = this.r();
			const rm = sim.robot.mover;
			this.look(k < 0.4 ? [rm.x, 0.85, rm.z] : k < 0.6 && sim.night < 0.3 ? [sim.fly.x, sim.fly.y, sim.fly.z] : sim.randomSight(m), 0.8 + 1.6 * this.r());
			this.glanceAt = t + 1.6 + 3 * this.r();
		}
		const sight = sim.attend > 0.3 && lookFree > 0 ? sim.pointer : this.gaze;
		if (sight && lookFree > 0) {
			const dx = sight[0] - m.x;
			const dz = sight[2] - m.z;
			const yaw = turnTo(hC, headingOf(dx, dz));
			const w = lookFree * (sight === sim.pointer ? sim.attend : 1);
			hy = lerp(hy, clamp(yaw, -1.45, 1.45), w);
			// (From its head's height over what it stands on, up on the machine too: `raised`.)
			hp = lerp(hp, clamp(Math.atan2(sight[1] - raised(m.level, m.x, m.z) - 0.45, Math.hypot(dx, dz)), -0.5, 0.7), w * 0.8);
			// The ears get there first.
			earTurn = [clamp(yaw, -0.2, 0.8) * w, clamp(-yaw, -0.2, 0.8) * w];
		}
		const sp = this.sp;
		// ---- wind and thunder: ears flatten into a wind, the tail streams down it; a flash makes it duck ----
		// (And the splice's fizz, when it is near it: `Sim.fizzAt`.)
		const zap = bump(t - sim.fizzAt, 0.1, 0.14) * (1 - smooth(1.2, 3, Math.hypot(m.x - PLACES.splice[0], m.z - PLACES.splice[2])));
		const flash = Math.max(bump(t - sim.flashAt, 0.12, 0.12), 0.8 * zap) * (this.asleep ? 0.4 : 1);
		// (The wind where it stands, in fronts, as the grass round it shows: `Sim.windOn`.)
		const wind = sim.windOn(m.x, m.z);
		const W = wind.dir;
		const wf = (W[0] * Math.cos(hC) - W[1] * Math.sin(hC)) * wind.gust;
		const wr = (W[0] * Math.sin(m.h) + W[1] * Math.cos(m.h)) * wind.gust;
		// A hard gust (a fair one's push and up): it squints, lays its ears flat and tucks its tail, its fur ruffled.
		const hard = this.awake ? smooth(0.9, 1.6, wind.push) : 0;
		// (In a storm the gusts lay them flat.)
		earBack += 0.45 * Math.max(0, -wf) + 0.08 * wind.gust * Math.sin(t * 17) + 0.9 * flash + (sim.storm ? 0.6 * wind.gust : 0) + 0.5 * hard;
		fluff += 0.05 * hard * (1 + Math.sin(t * 11));
		hunker += 0.6 * flash * (standing ? 1 : 0);
		// ---- tail: each length lags the body's turn a little more than the one before ----
		const lagT = [0.1, 0.2, 0.32];
		const tailYaw: [number, number, number] = [0, 0, 0];
		const tailUp: [number, number, number] = [0, 0, 0];
		const ph = standing && moving > 0.2 ? this.stepper.phase * Math.PI * 2 : t * Math.PI * 2 * wagHz;
		let prevLag = 0;
		for (let i = 0; i < 3; i++) {
			this.lagH[i] = easeAngle(this.lagH[i], m.h, dt, lagT[i] * (standing ? 1 : 0.3));
			const lag = clamp(turnTo(m.h, this.lagH[i]), -0.9, 0.9);
			const sway = wag * Math.sin(ph * (standing && moving > 0.2 ? 1 : 1) - i * 0.9) * (0.6 + 0.4 * i);
			const blown = standing ? wr * (0.22 + 0.1 * i) + 0.05 * wind.gust * Math.sin(t * 9 - i) : 0;
			tailYaw[i] = sp.ty[i].to(ty[i] + (lag - prevLag) * 1.6 + sway + blown + (i === 2 ? 0.3 * tw * (standing ? 0 : 1) : 0), dt);
			// (A wave runs down it from the hips' bounce, each length later than the one before.)
			tailUp[i] = sp.tu[i].to(tu[i] + (standing ? 0.14 * moving * Math.sin(2 * ph - 0.6 - i * 1.1) - 0.2 * hard : 0) + (i === 2 ? 0.25 * tw : 0), dt);
			prevLag = lag;
		}
		this.hackles0 += clamp((this.hackled ? 1 : 0) - this.hackles0, -dt / HACKLES.fall, dt / HACKLES.rise);
		// ---- the lids: shut asleep; half down against rain; a little down, soft, sitting by the robot ----
		if (this.asleep) shut = 1;
		shut = Math.max(shut, 0.5 * clamp(sim.wx.rain * 2.5), 0.45 * hard);
		const robot = sim.robot.mover;
		if (!standing && !this.act && Math.hypot(robot.x - m.x, robot.z - m.z) < 1.1) shut = Math.max(shut, 0.3);
		const ears = [sp.ear[0].to(earTurn[0], dt), sp.ear[1].to(earTurn[1], dt), sp.ear[2].to(earBack + 0.3 * shut * (curl ? 0 : 0.3), dt), sp.ear[3].to(earBack, dt)];
		const pose: FoxPose = {
			x: m.x,
			z: m.z,
			h: m.h,
			ground: (m.flight ? this.footing.set(this.flightGround(m.flight)) : this.footing.update(feet, dt, m.level)) as [number, number, number, number],
			feet: paws,
			bend: sp.bend.to(bend, dt),
			sit: sp.sit.to(sit, dt),
			lie: sp.lie.to(lie, dt),
			bow: sp.bow.to(bow, dt),
			hunker: sp.hunker.to(hunker, dt),
			rise: this.rise0,
			rear: this.rear0,
			paw,
			bobF: this.bobF,
			bobH: this.bobH,
			roll: this.roll + roll,
			rollH: this.rollH + roll * 0.7,
			headYaw: sp.hy.to(hy, dt),
			headPitch: sp.hp.to(hp, dt),
			headRoll: sp.hr.to(hr, dt),
			neck: sp.neck.to(neck, dt),
			jaw: sp.jaw.to(jaw, dt),
			blink: Math.max(this.blink, shut),
			earL: [ears[0], ears[2]],
			earR: [ears[1], ears[3]],
			tailYaw,
			tailUp,
			fluff: sp.fluff.to(fluff + (HACKLES.fluff - 1) * this.hackles0, dt),
			breath,
			hackles: this.hackles0,
			lift: [this.lift0[0], this.lift0[1]],
		};
		pose.breath += 0.075 * heave;
		if (aim) this.aim = aim;
		this.aimW = ease(this.aimW, aimW, dt, 0.06);
		if (this.aimW > 0.002) {
			// The tail's tip is wanted at a place: the angles that put it there, from where the body really is.
			// (The pull is let go of over a moment, whatever calls the fox away.)
			const b = foxBones(pose, SCRATCH);
			const to = tailTo(b.tailBase, b.hipsH, this.aim);
			for (let i = 0; i < 3; i++) {
				tailUp[i] = lerp(tailUp[i], to.up[i], this.aimW);
				tailYaw[i] = lerp(tailYaw[i], to.yaw[i], this.aimW);
			}
		}
		this.fitBody(pose, dt);
		this.fitTail(pose, dt);
		return pose;
	}
}

// ---------------------------------------------------------------- the places

/**
 * The tail as its solver holds it (`Fox.fitTail`): rig.ts `tailPoints`' seven places and one between each two. Seven
 * balls leave a waist between each two that a shoe or a crate's edge slips into, in the tail as drawn; thirteen
 * leave none worth the name.
 */
function tailFitPoints(p: readonly V3[]): V3[] {
	const out: V3[] = [p[0]];
	for (let i = 1; i < p.length; i++) out.push([(p[i - 1][0] + p[i][0]) / 2, (p[i - 1][1] + p[i][1]) / 2, (p[i - 1][2] + p[i][2]) / 2], p[i]);
	return out;
}
/** The tail's bones, root to tip, in the order rig.ts `tailFrames` gives their frames. */
const TAIL_BONES = [ABONE.foxTail1, ABONE.foxTailA, ABONE.foxTail2, ABONE.foxTailB, ABONE.foxTail3] as const;
/** How many of `tailHull`'s balls each tail bone has (hull.ts `boneBalls`). */
const tailBallCount = (() => {
	let n: number[] | null = null;
	return (): number[] => (n ??= TAIL_BONES.map((b) => boneBalls(b, IDENT, []).length / 4));
})();
/** `tailHull`'s balls from here on are kept out of its own body: those past its root's length and the link after it. */
const tailOwnFrom = () => tailBallCount()[0] + tailBallCount()[1];
/** `tailHull`'s balls from the middle of its second length on (`Fox.tailLies`). */
const tailLiesFrom = () => tailOwnFrom() + Math.floor(tailBallCount()[2] / 2);
/**
 * The tail as drawn, for a tail base, the hips' heading, the tail's angles and its fluff: the balls that hold each of
 * its bones' mesh (hull.ts `boneBalls`, the ones the check measures the drawn tail by), root to tip, their middles
 * and their radii. What its solver keeps out of things (`Fox.fitTail`). `buf` is scratch.
 */
function tailHull(tb: V3, hH: number, yaw: readonly number[], up: readonly number[], fluff: number, buf: number[]): { at: V3[]; radii: number[] } {
	const fr = tailFrames(tb, hH, yaw, up);
	const fl = scale(1, fluff, fluff);
	buf.length = 0;
	for (let i = 0; i < TAIL_BONES.length; i++) boneBalls(TAIL_BONES[i], mul(fr[i], fl), buf);
	const at: V3[] = [];
	const radii: number[] = [];
	for (let k = 0; k < buf.length; k += 4) {
		at.push([buf[k], buf[k + 1], buf[k + 2]]);
		radii.push(buf[k + 3]);
	}
	return { at, radii };
}
/**
 * How high over the floor each of `tailFitPoints`' balls keeps its middle (before the fluff): the deepest the brush is
 * drawn below its middle line (rig.ts `TAIL_THICK` by its cross-section's height, `TAIL_SECTION`) anywhere from the
 * ball before it to the ball after it (the first, from the root). Over flat ground two balls that high keep all of the
 * brush between them over it, its thick root of the last length too, which no ball sits on. What the tail keeps over
 * the floor (`Fox.fitTail`).
 */
const TAIL_LOW_RS = (() => {
	const [l1, l2, l3] = FX.tail;
	const k = TAIL_LINK;
	// The brush's pieces along the straight tail: where each starts, how long it is and how thick.
	const pieces: [number, number, (t: number) => number][] = [[0, l1 - k, TAIL_THICK.one], [l1 - k, 2 * k, TAIL_THICK.linkA], [l1 + k, l2 - 2 * k, TAIL_THICK.two], [l1 + l2 - k, 2 * k, TAIL_THICK.linkB], [l1 + l2 + k, l3 - k, TAIL_THICK.three]];
	const deep = (a: number) => {
		const [s0, len, f] = pieces.findLast(([s0]) => a >= s0) ?? pieces[0];
		return TAIL_SECTION.height * f(Math.min(1, (a - s0) / len));
	};
	// (`tailPoints`' seven places along it, and one between each two.)
	const at7 = [(l1 - k) / 2, l1 - k, l1 + k + (l2 - 2 * k) / 2, l1 + l2 - k, l1 + l2 + k + (l3 - k) / 2, l1 + l2 + k + 0.75 * (l3 - k), l1 + l2 + l3];
	const at = at7.flatMap((a, i) => (i ? [(at7[i - 1] + a) / 2, a] : [a]));
	return at.map((a, j) => {
		const lo = j ? at[j - 1] : 0;
		const hi = at[Math.min(j + 1, at.length - 1)];
		let d = 0;
		for (let i = 0; i <= 64; i++) d = Math.max(d, deep(lo + ((hi - lo) * i) / 64));
		return d;
	});
})();

/**
 * A tail's lifts (`up`, rig.ts `tailFrames`) raised so that each of `tailFitPoints`' balls is at least `least(p, j)`
 * high: each of the three (at the root, at the two joints) takes what the balls between it and the next need, and its
 * share of what those beyond need (a third at the root, half at the first joint), so the bend is spread up the chain
 * and not one kink at the last joint. Never lowered; within the lifts' limit.
 */
function liftTail(tb: V3, hH: number, yaw: readonly number[], up: readonly number[], least: (p: V3, j: number) => number): [number, number, number] {
	const u: [number, number, number] = [up[0], up[1], up[2]];
	// (Each lift's first ball: `tailFitPoints` puts the joints at 2 and 6.)
	const FROM = [0, 3, 7];
	for (let pass = 0; pass < 3; pass++) {
		let moved = false;
		for (let k = 0; k < 3; k++) {
			const pts = tailFitPoints(tailPoints(tb, hH, yaw, u));
			const piv = k === 0 ? tb : pts[k === 1 ? 2 : 6];
			let need = 0;
			for (let j = FROM[k]; j < pts.length; j++) {
				const q = pts[j];
				const want = least(q, j);
				if (q[1] >= want) continue;
				const hd = Math.hypot(q[0] - piv[0], q[2] - piv[2]);
				const dist = Math.hypot(hd, q[1] - piv[1]);
				if (dist < 1e-4) continue;
				const d = Math.asin(clamp((want - piv[1]) / dist, -1, 1)) - Math.atan2(q[1] - piv[1], hd);
				need = Math.max(need, k < 2 && j >= FROM[k + 1] ? d / (3 - k) : d);
			}
			const d = Math.min(need, 1.45 - u[k]);
			if (d > 1e-4) {
				u[k] += d;
				moved = true;
			}
		}
		if (!moved) break;
	}
	return u;
}
/** A spot as near (x, z) as a body of radius `r` can stand. */
function stand(x: number, z: number, face: number, r: number): Spot {
	if (clear(x, z, r + 0.01)) return { x, z, face };
	for (let d = 0.04; d < 1.2; d += 0.04)
		for (let k = 0; k < 16; k++) {
			const a = (k / 16) * Math.PI * 2;
			if (clear(x + Math.cos(a) * d, z + Math.sin(a) * d, r + 0.01)) return { x: x + Math.cos(a) * d, z: z + Math.sin(a) * d, face };
		}
	return { x, z, face };
}
/**
 * A place of the fox's: as near (x, z) as it can stand (`stand`), facing `face` as nearly as gives its whole length
 * room: its tail lying one of its `ways` (`lieRoom`: 3 cm, clear of the solids and of the robot at its keys with an
 * upper arm held straight out, which its acts swing through; `Fox.tailHold` finds that way) and its neck and head
 * before it (`headRoom`: 1 cm, from what stands higher than `HEAD_LOW`), and its paws on level ground in each posture
 * (`pawsSpread`: none down off a slab's edge).
 * Turned and stepped back as little as does that (2 cm back costing as much as a twentieth of a radian turned), within
 * a quarter turn either way and half a metre back; at a find (`nose`, its nose to something) it turns no more than a
 * little before each step back. A fox is put there and comes there standing, and sits,
 * lies and curls there from that: a tail with no way to lie starts in the crate or the robot beside it, and is
 * swung out of it only as the solver can reach in a step; a head with no room is in the log it noses at.
 */
function foxSpot(x: number, z: number, face: number, nose = false, ways: readonly number[] = TAIL_WAYS): Spot {
	const near = (solids: readonly Solid[]) => (px: number, pz: number) => solids.reduce((d, k) => Math.min(d, solidDist(k, px, pz)), Infinity);
	const dist = near(SOLIDS);
	const high = near(SOLIDS.filter((k) => k.h - heightAt(k.x, k.z) > HEAD_LOW));
	const rm = { x: ROBOT[0], z: ROBOT[2] };
	// (Turns of a twentieth of a radian and steps back of 2 cm, the fewest first: at a find, a step back costs more than
	// any turn it is let, so it turns before it steps back; elsewhere each costs one, and a step back of a few
	// centimetres off a slab's edge comes before a turn of a third of a circle.)
	const turns = nose ? 6 : 31;
	const back = nose ? turns + 1 : 1;
	// (Each step back's standing place found once; the paws, cheapest, tried first. Away from a find a step back is
	// for the paws alone, so it is tried only on a heading whose paws are uneven where it stands: the site's start
	// finds every place this way, and a place that turns far would otherwise try each step back on each turn.)
	const stood: Spot[] = [];
	// (Whether the paws are level on each turn where it stands: 0 not asked yet, 1 level, 2 not; by turn, + then -.)
	const level0 = new Uint8Array(2 * turns + 2);
	for (let c = 0; c <= 25 * back + turns; c++)
		for (let b = Math.max(0, Math.ceil((c - turns) / back)); b <= Math.min(25, Math.floor(c / back)); b++) {
			const t = c - b * back;
			const at = (stood[b] ??= stand(x - Math.cos(face) * b * 0.02, z + Math.sin(face) * b * 0.02, face, FX.radius));
			for (const [s, h] of t ? ([[0, face + t * 0.05], [1, face - t * 0.05]] as const) : ([[0, face]] as const)) {
				if (b && !nose) {
					const at0 = stood[0];
					const k = 2 * t + s;
					level0[k] ||= pawsSpread(at0.x, at0.z, h, 0, PAWS_LEVEL) <= PAWS_LEVEL ? 1 : 2;
					if (level0[k] === 1) continue;
				}
				if (pawsSpread(at.x, at.z, h, 0, PAWS_LEVEL) <= PAWS_LEVEL && headRoom(at.x, at.z, h, high) >= 0.01 && ways.some((w) => lieRoom(at.x, at.z, h, w, dist, rm, RB.shoulder[2] + RB.upper) >= 0.03)) return { ...at, face: h };
			}
		}
	throw new Error(`foxSpot: no way to face at (${x.toFixed(2)}, ${z.toFixed(2)}) gives the fox room`);
}
/** The fox's place at find `n`: `dx`, `dz` off it, facing the point `tx`, `tz` off it. */
function atFind(n: FindName, dx: number, dz: number, tx = 0, tz = 0): Spot {
	const f = FINDS[n];
	return foxSpot(f.x + dx, f.z + dz, headingOf(tx - dx, tz - dz), true);
}
/** The water that never dries (world.ts `POOLS` with a `base`), as it lies in fair weather: the lamp's pool and the small one by the post. */
const POND = POOLS.filter((h) => h.base > 0).map((h) => ({ x: h.x, z: h.z, rx: h.rx * Math.sqrt(h.base), rz: h.rz * Math.sqrt(h.base) }));
const DESK_HX = 0.575;
const DESK_HZ = 0.4;
/** The terminal's front, where the fox's tail lands: the red button beside the screen. */
export const TERMINAL_FRONT: V3 = onDesk(0.3, FLOOR + 0.62, 0.11);
/** Where the tail's tip comes to rest on it: the tip's own thickness off the face, so it touches and does not go in. */
const TAIL_TOUCH: V3 = [TERMINAL_FRONT[0] + 0.022 * Math.sin(DESK_YAW), TERMINAL_FRONT[1], TERMINAL_FRONT[2] + 0.022 * Math.cos(DESK_YAW)];
// (At the desk's end by the button, the robot being before the screen: turned away from the button it is seen part
// from the front, head and all.)
// (Far enough off the desk's end that its rump is clear of the crate while its tail reaches the terminal.)
const MARK: P2 = [onDesk(DESK_HX + FX.radius + 0.24, 0, 0.2)[0], onDesk(DESK_HX + FX.radius + 0.24, 0, 0.2)[2]];
/**
 * The named places. The robot's: at the terminal (the keyboard lies squarely before the screen, so it stands before
 * both with its back part turned to the eye: its face shows when it looks round, which it does often), under the gauges,
 * by the kettle, a step into the small puddle by the post, out at the clearing's near edge, in the firebox's glow,
 * and a step back from the terminal, where it watches the fire catch. (Where each waits out a shower is not a named
 * place: `Sim.dryPlace` finds it from the world's own shelter, water.ts `shelterAt`.) (All on the desk's side of the clearing: the desk and the broken slabs
 * before it wall the far side off, and the way round is too long for a robot with a fire to light at dusk.) The fox's: beside the robot at the desk, its story mark before the desk (tail to the terminal), the
 * warm slab, where the butterfly plays, its place before the fire at night, its nest by the stove, and the edge of the pool.
 */
/** One part of a rehearsal: an act and how long it runs; where to stand for it and which way to face (as it stands, when left out); the second to begin it at (as soon as it is there, when left out). */
export type Rehearsed = { act: string; dur: number; spot?: Spot; face?: number; at?: number };
/**
 * A rehearsal written as text: parts divided by `;`, each `[second=]act:seconds[@spot[:facing]]`, the spot one of
 * `SPOTS`' names or `x,z`. `6=stretch:2.2@gauge;wave:2@edge:1.2` is a stretch under the gauges from second 6, then
 * a wave at the clearing's edge, facing 1.2.
 */
export function rehearsal(text: string): Rehearsed[] {
	return text.split(';').filter((t) => t.trim()).map((t) => {
		const [, at, act, dur, spot, face] = /^\s*(?:([0-9.]+)=)?([A-Za-z]+):([0-9.]+)(?:@([A-Za-z]+|-?[0-9.]+,-?[0-9.]+)(?::(-?[0-9.]+))?)?\s*$/.exec(t) ?? [];
		if (!act) throw new Error(`rehearsal: "${t}" is not [second=]act:seconds[@spot[:facing]]`);
		let where: Spot | undefined;
		if (spot?.includes(',')) {
			const [x, z] = spot.split(',').map(Number);
			where = stand(x, z, Number(face ?? 0), RB.radius);
		} else if (spot) {
			where = (SPOTS as Record<string, Spot>)[spot];
			if (!where) throw new Error(`rehearsal: no spot is named ${spot}: ${Object.keys(SPOTS).join(', ')}`);
		}
		return { act, dur: Number(dur), spot: where, face: face === undefined ? undefined : Number(face), at: at === undefined ? undefined : Number(at) };
	});
}
const SCENE_NAMES: readonly SceneName[] = ['pet', 'comfort', 'greet', 'sleep', 'tailFire', 'visitor', 'thorn'];
/**
 * Where the night visitor's eyes may first glint (`Sim.visitor`): in the long grass under the wood just past the
 * meadow's far edge (world.ts `WALK`), between the trunks, up the picture's left where the night is darkest.
 */
const VISITOR_SPOTS: readonly P2[] = [[-10.6, -4.9], [-9.7, -6.1], [-10.9, -3.6]];
/**
 * A coyote's eyes: their height over the ground with its head up, about level with its back (shoulder height 0.58 to
 * 0.66 m); how far the head comes down for a sniff; how far apart they are, middle to middle (a coyote's are about
 * 6 cm: a little more, so that at the page's art pixel they are two points, not one).
 */
const VISITOR_EYE_Y = 0.52;
const VISITOR_DIP = 0.2;
const VISITOR_EYES = 0.085;
/** How near the fox must be (metres, centre to centre) for the robot's pat after the visitor: its hand's reach. */
const VISITOR_REACH = 1.15;
/**
 * The pet's hand: `waits` seconds into the act it is up over the fox's head, `up` over the crown and `out` to the side
 * of it toward the robot (its forearm off the ears), and waits there until the fox has been `ducked` seconds into its lean (or `most` seconds).
 */
const PET_HAND = { waits: 0.8, ducked: 0.15, up: 0.12, out: 0.04, most: 1.2 } as const;
/**
 * Scenes asked for at seconds, written as text (`Sim.asked`): `name@second`, `,` between. `pet@130,tailFire@300`
 * starts the pet scene at the first moment from second 130 that one may start (nothing else acted, no story, no
 * storm), and the tail fire from 300. `bird@second` sends the fox after a perched bird then (`Fox.birdPart`, not a
 * scene of the two: the robot goes on as it was), and `roof@second` up the machine (`Fox.roofOuting`) at the first
 * moment from then that it may go (`Fox.climbMay`: by day, in the dry, with time before the gathering).
 * (scripts/hero-timeline.ts and hero-shot.ts `--scene`.)
 */
/** What `--scene` may ask for: a scene, the fox after a bird or up the machine, or one of the robot's quiet spells. */
export type AskedName = SceneName | 'bird' | 'roof' | 'still' | 'palm' | 'stalk' | 'forage';
export function askedScenes(text: string): { name: AskedName | SqAsk | WorksAsk; at: number }[] {
	return text.split(',').filter((t) => t.trim()).map((t) => {
		const [, name, at] = /^\s*([A-Za-z]+)@([0-9.]+)\s*$/.exec(t) ?? [];
		if (!name) throw new Error(`--scene: "${t}" is not name@second`);
		// (The squirrel's: squirrel.ts `SQ_ASKS`.)
		if (isSqAsk(name)) return { name, at: Number(at) };
		// (The robot's works: projects.ts `WORKS_ASK`.)
		if (name === WORKS_ASK) return { name, at: Number(at) };
		const others = ['bird', 'roof', 'still', 'palm', 'stalk', 'forage'];
		if (!others.includes(name) && !SCENE_NAMES.includes(name as SceneName)) throw new Error(`--scene: no scene is named ${name}: ${[...SCENE_NAMES, ...others].join(', ')}`);
		return { name: name as AskedName, at: Number(at) };
	});
}
export const SPOTS = {
	terminal: stand(ROBOT[0], ROBOT[2], Math.PI / 2 + DESK_YAW, RB.radius),
	gauge: stand(PLACES.needles[1][0] - 0.3, M.z1 + 0.15 + RB.radius + 0.22, Math.PI / 2, RB.radius),
	// (Turned part way to the eye, its right shoulder to the stove: from there, leant in, its hand reaches the
	// kettle's lid and its grip. A hand's breadth back from the ring the walkers keep off the stove: an arm hanging at
	// its side, as it comes, goes and turns on the spot there, swings clear of the stove and the kettle on it.)
	kettle: stand(STOVE[0], STOVE[2] - 0.25 - RB.radius - 0.12, -Math.PI / 2 + 0.5, RB.radius),
	puddle: stand(POND[1].x + POND[1].rx - 0.1, POND[1].z + 0.05, Math.PI - 0.25, RB.radius),
	edge: stand(-3.0, 4.2, -Math.PI / 4, RB.radius),
	// (Left of the door, on the dry stone before the gauges: from there the fire is to its right on the picture, so
	// it is seen from the side with the light on its face, and the stone below the door is left to the fire's image.)
	firebox: stand(PLACES.door[0] - 0.8, M.z1 + 0.15 + RB.radius + 0.36, headingOf(0.8, -1.07) - 0.45, RB.radius),
	// (Straight back from the keys: far enough toward the eye that it no longer covers the fire's image in the pool.)
	back: stand(onDesk(0.25, 0, 1.52)[0], onDesk(0.25, 0, 1.52)[2], 0, RB.radius),
	// (At the robot's right hand, toward the eye: when the robot looks round at it, its face shows.)
	beside: foxSpot(FOX[0], FOX[2], -0.4, false, [0]),
	mark: stand(MARK[0], MARK[1], headingOf(MARK[0] - TERMINAL_FRONT[0], MARK[1] - TERMINAL_FRONT[2]), FX.radius),
	// (Where it steps out to from its mark to turn to the fire: straight on the way it stood, in the open.)
	markOut: foxSpot(MARK[0] + 0.55 * (MARK[0] - TERMINAL_FRONT[0]) / Math.hypot(MARK[0] - TERMINAL_FRONT[0], MARK[1] - TERMINAL_FRONT[2]), MARK[1] + 0.55 * (MARK[1] - TERMINAL_FRONT[2]) / Math.hypot(MARK[0] - TERMINAL_FRONT[0], MARK[1] - TERMINAL_FRONT[2]), 0),
	warm: foxSpot(-0.5, 3.25, -0.75),
	// (Before the door's near side: clear of where the robot stands, and of where it reads the gauges in the morning.
	// The robot is by it first, as a rule; if not, the fox makes way and comes back.)
	// In a storm, a step nearer the robot and the door: on stone that stays dry when the door's pool is brim-full.
	// (Its back to the fire, its head out toward the eye: lying, its head reaches further than its circle, and turned in it would be in the grate.)
	hearthDry: foxSpot(PLACES.door[0] + 0.2, M.z1 + 0.15 + FX.radius + 0.1, -0.5),
	// Turned along the machine's foot: its tail lies toward the robot, not into the crates.
	hearth: foxSpot(PLACES.door[0] + 0.6, M.z1 + 0.15 + RB.radius + 0.4, -0.3),
	watch: foxSpot(-0.3, 3.8, -0.25),
	// (By the stove, in the pocket between it and the broken slab: warm, lit, and off every way the robot walks.)
	// Side on to the eye, so that its stretch on waking is seen from the side.
	nest: foxSpot(STOVE[0] + 0.73, STOVE[2] - 0.03, 0.35),
	pool: foxSpot(POND[0].x - 0.35, POND[0].z - POND[0].rz - 0.16, -Math.PI / 2 + 0.2),
	// Up the meadow, the places worth finding (world.ts `FINDS`, `Fox.explore`): where it stands at each, nose to it.
	// (The burrow from before its mouth; the log from the eye's side, at its mushroom end; the clover from a pounce
	// off; the spanner from behind it, so the fox does not hide it.)
	burrow: atFind('burrow', 0.21, 0.69, 0.09, 0.29),
	log: atFind('log', 0.457, 0.402, 0.206, -0.141),
	clover: atFind('clover', 0.75, 0.15),
	spanner: atFind('spanner', -0.1, -0.42),
} as const;

// ---------------------------------------------------------------- the simulation

/** What a body meets on one level (`Sim.deck`). */
type Deck = { solids: readonly Solid[]; tall: (s: Solid) => boolean; walls: Field; lows: Field };
/** Where the robot is to a fox up on another level: nowhere near. */
const AWAY = { x: 1e4, z: 1e4 } as const;
/** Where the robot and the fox are at a `Sim`'s first step, and how the fox is (`Fox`'s constructor). */
export type Starts = { robot: Spot; fox: Spot; foxPosture: Posture };
/** The opening: the robot at its keys, the fox sat beside it. */
export const OPENING: Starts = { robot: SPOTS.terminal, fox: SPOTS.beside, foxPosture: 'sit' };
export class Sim {
	tick = 0;
	time = 0;
	/** The second of the day, and how dark it is (0 day to 1 night). */
	d = 0;
	night = 0;
	/**
	 * What the walkers have asked of the birds, oldest first (birds.ts `BirdMove`: a flush away from the fox, a hop or
	 * a flutter off a perch): birds.ts plays each from its second. Push one with `moveBird`; keep the last `MOVES_S`'s.
	 */
	birdMoves: BirdMove[] = [];
	/** The red squirrel (squirrel.ts): its visits, what it does on them, the nuts it has buried. */
	squirrel: Squirrel;
	robot: Robot;
	fox: Fox;
	story = { phase: 'none' as 'none' | 'gather' | 'run', s: -1, dusk: false, waited: 0, robotDone: true, foxDone: true, ended: -1e9 };
	private duskDay = -1;
	/** When the firebox last caught (this clock's second), or long ago: story.ts keeps it burning low from then. */
	caught = -1e9;
	/** The firebox's last lighting by the story: when its gas opened (this clock's second), its ticks and catch. */
	lighting: (Igniter & { at: number }) | null = null;
	/** The pointer on the ground, eased, and how much the two attend to it. */
	pointer: V3 = [0, 0, 0];
	attend = 0;
	/** The butterfly the fox watches. */
	fly = { x: 0.5, y: 0.6, z: 4.0, vx: 0, vy: 0, vz: 0, flee: 0, heading: 0 };
	/** The moth over the clover up the meadow (world.ts `FINDS.clover`), that the fox pounces at when it finds it. */
	moth = { x: FINDS.clover.x, y: 0.3, z: FINDS.clover.z, vx: 0, vy: 0, vz: 0, flee: 0, heading: 0 };
	/** The kettle's lid (0 shut to 1 jumping) and a knock on the gauge's glass. */
	lid = 0;
	kick = 0;
	/** The terminal's screen: lines entered so far. */
	screen = { lines: 0, at: -1e9, typed: 1 };
	/** The weather now; whether it rains (it must fairly start and fairly stop); 0..1 eased; the wind this moment. */
	wx: Weather = CLEAR;
	/**
	 * Faults put in on purpose, for the nav check to find: the tail ignores solids; routes and facings are a circle's;
	 * the robot's arms are not kept out of its own body (and its stretch is the old one, hands straight up); the
	 * bodies as drawn (`hull`) put out (scripts/hero-collide-check.ts); its right hand asked for `PLANT_REACH` in
	 * toward its barrel's middle, a target put in the wrong place (`reach`: scripts/hero-reach-check.ts); the fox's
	 * tail's solver blind to the outer part of its brush, its balls at 0.6 of the drawn tail's, and its head's to the
	 * outer part of its head, the places on its meshes drawn in to 0.6 (`blind`).
	 */
	plant = { tail: false, narrow: false, self: false, hull: false, reach: false, blind: false };
	/**
	 * Both bodies as drawn (hull.ts), with the world's solids: where a part of either is, what it touches, where a
	 * crumb may perch on it. Each is posed in it as soon as it has moved in a step (the robot first, then the fox).
	 * `fault('hull')` leaves it unposed.
	 */
	get hull(): Hull {
		this.hull3 ??= new Hull().setWorld(this.bodySolids);
		return this.hull3;
	}
	private hull3: Hull | null = null;
	private hullBones: M4[] = [];
	/** The solids as bodies meet them (body.ts). */
	get bodySolids(): Solid[] {
		this.body3 ??= bodySolids(this.solids);
		return this.body3;
	}
	private body3: Solid[] | null = null;
	/** How far anywhere is from what stands as high as a fox's body, and from what lies lower (nav.ts `Field`): for the fox's searches. */
	get wallField(): Field {
		this.walls3 ??= new Field(this.bodySolids.filter((s) => s.h > 0.2));
		return this.walls3;
	}
	get lowField(): Field {
		this.lows3 ??= new Field(this.bodySolids.filter((s) => s.h <= 0.2));
		return this.lows3;
	}
	/**
	 * What a body meets on each level (world.ts `SURFACES`): its solids as bodies meet them, which of them stand as
	 * high as a fox's body above that level's top (`tall`: walls to it), and how far anywhere is from those and from the
	 * rest (nav.ts `Field`). Level 0 is the ground's: `bodySolids`, `wallField`, `lowField`.
	 */
	deck(level: Level): Deck {
		let d = this.decks[level];
		if (!d) {
			if (level === 0) d = { solids: this.bodySolids, tall: (s) => s.h > 0.2, walls: this.wallField, lows: this.lowField };
			else {
				const { solids, at } = SURFACES[level];
				const tall = (s: Solid) => s.h > topAt(level, s.x, s.z) + 0.2;
				d = { solids, tall, walls: new Field(solids.filter(tall), at), lows: new Field(solids.filter((s) => !tall(s)), at) };
			}
			this.decks[level] = d;
		}
		return d;
	}
	private decks: Deck[] = [];
	private walls3: Field | null = null;
	private lows3: Field | null = null;
	storm = false;
	private stormAsked = false;
	private gathering = false;
	/** The fire burns over standing water: its image lies in the pool before the door, and nobody stands in it (`hidesFire`). */
	get mirror(): boolean {
		return this.fireLit && this.wx.pool > 0.25;
	}
	/** Whether the firebox burns now: for `BURNS` seconds and a little after it has caught, and every night (story.ts `kept`). */
	get fireLit(): boolean {
		return this.time - this.caught < BURNS + 6 || (this.d > STORY_AT + S.catch + 1.5 && this.d < 58);
	}
	private dim = false;
	/** How far the lamps are on for the cloud alone, 0..1 (story.ts adds the hour). */
	gloom = 0;
	raining = false;
	rainy = 0;
	gust = 0;
	/**
	 * The wind at ground point (x, z) now (wind.ts `windHere`, the grass's own gusts): `dir`, `push` (about 0.2 in a
	 * calm lull, 1.2 in a fair gust, 2 in a storm's) and `gust`, how much it moves an ear or an aerial (0 to about 0.7).
	 */
	windOn(x: number, z: number): { dir: readonly [number, number]; push: number; gust: number } {
		const w = windHere(x, z, this.time, this.wx.wind, this.wx.windDir);
		const push = roofStands(this) && underNestRoof(x, FLOOR + 0.4, z) ? w.push * 0.35 : w.push;
		return { dir: w.dir, push, gust: clamp((push - 0.25) * 0.35) };
	}
	flashAt = -1e9;
	private flashed = false;
	/** When the splice last fizzed where it shows (sky.ts `Weather.fizz`): the fox near it flinches. */
	fizzAt = -1e9;
	private fizzSeen = -1e9;
	/** What happened lately (the last couple of dozen). */
	events: SimEvent[] = [];
	/** The line on the screen is entered: the text moves up one. */
	newLine() {
		this.screen.lines++;
		this.screen.at = this.time;
		this.screen.typed = 0;
	}
	emit(e: SimEvent) {
		this.events.push(e);
		if (this.events.length > 24) this.events.shift();
	}
	/**
	 * The footprints on the ground, each x, z, when (seconds) and its code (`print`): two rings of `PRINTS` / 2, the
	 * robot's then the fox's, so the fox's quick paws never push the robot's trail out.
	 */
	private prints = new Float32Array(PRINTS * 4).fill(-1e9);
	private printNext = [0, 0];
	/**
	 * A foot or paw set down at (x, z) facing `yaw` leaves a print, where the ground takes one (world.ts `printTake`):
	 * `kind` 0 the robot's shoe, 1 the fox's paw. The code packs the kind (bit 0), how well the ground took it (bits
	 * 1..3, eighths), the heading (bits 4..11, of a turn) and the foot (bit 12: the right one, its print mirrored). The
	 * shader draws them (`printsAt`).
	 */
	print(kind: 0 | 1, x: number, z: number, yaw: number, right: boolean) {
		const take = printTake(x, z);
		if (take <= 0) return;
		// (The fox's quick paws: only one print for each `FOX_PRINT.gap` of its line.)
		const last = (PRINTS / 2 + ((this.printNext[1] - 1 + PRINTS / 2) % (PRINTS / 2))) * 4;
		if (kind === 1 && Math.hypot(x - this.prints[last], z - this.prints[last + 1]) < FOX_PRINT.gap) return;
		const turn = Math.round((((yaw / (2 * Math.PI)) % 1) + 1) % 1 * 256) % 256;
		const half = PRINTS / 2;
		this.prints.set([x, z, this.time, kind + 2 * Math.max(1, Math.round(take * 7)) + 16 * turn + (right ? 4096 : 0)], (kind * half + this.printNext[kind]) * 4);
		this.printNext[kind] = (this.printNext[kind] + 1) % half;
	}
	private printsOut = new Float32Array(PRINTS * 4);
	/**
	 * The prints (`Frame.prints`): the robot's newest first, then the fox's newest first. One array, filled again
	 * each call (the engine copies it out). The tail fire's scorch takes the robot's oldest place while it lasts
	 * (shaders.wgsl.ts `printsAt`, code bit 8192): darkening under the flames as they grow, then a black mark that
	 * fades over a minute after it is put out.
	 */
	printsNow(): Float32Array {
		const out = this.printsOut;
		const half = PRINTS / 2;
		for (const kind of [0, 1])
			for (let k = 0; k < half; k++) {
				const i = kind * half + ((this.printNext[kind] - 1 - k + half) % half);
				out.set(this.prints.subarray(i * 4, i * 4 + 4), (kind * half + k) * 4);
			}
		const b = this.blaze;
		const burning = this.time >= b.lit && b.out < b.lit;
		if (burning || (b.out >= b.lit && this.time - b.out < 60)) {
			// (How dark, in sevenths, as a print's take is: grown with the flames; whole once out. When: now while it burns, so it does not fade yet.)
			const take = burning ? Math.max(1, Math.round(7 * clamp((this.time - b.lit) / 4.5))) : 7;
			out.set([b.x, b.z, burning ? this.time : b.out, 8192 + 2 * take], (half - 1) * 4);
		}
		return out;
	}
	private seen = { pressed: -1e9, poked: [-1e9, -1e9] as [number, number], sent: -1e9, copied: -1e9 };
	/** When the fire was last stirred by a Copy it could not answer with a story: it flickers up (story.ts). */
	stoked = -1e9;
	/**
	 * The scene being acted (`SceneName`, `direct`), or none: where it has got to (`phase`, each part's own words:
	 * the fox's 'beg' to 'nudged' to the robot's 'pet' and so on), when it began, when the last ended and which it was,
	 * when each was last played, and when the fox (0) and the robot (1) were last pressed during it (answered in the
	 * pose, a look out at the one pressing: a scene is not broken off for a press).
	 */
	scene = {
		name: null as SceneName | null,
		phase: '',
		began: -1e9,
		ended: -1e9,
		last: null as SceneName | null,
		played: {} as Partial<Record<SceneName, number>>,
		poked: [-1e9, -1e9] as [number, number],
	};
	/** The tail fire: where it caught, when, and when it was put out (the scorch fades a minute after; story.ts draws it). */
	blaze = { x: 0, z: 0, lit: -1e9, out: -1e9 };
	/**
	 * The night visitor (scene `visitor`): a coyote at the meadow's edge, of which only its eyes are ever seen, by the
	 * light they throw back (`visitorEyes`, story.ts). Where it first stood (`from`) and where it comes to (`to`, `near`
	 * of the way there, 0..1), its head's height (`y`, less `dip` with the head lowered), which way it looks (`face`), when
	 * its eyes first glinted (`on`) and when it turned away (`off`); `lamp`, how far the robot's lamps are on it (`lampOn`, the
	 * robot's part has turned them on it), and
	 * `shine`, how much light its eyes throw back now (both eased: they come up gradually, never in a step); its next
	 * blink, and how far its lids are shut. `on` -1e9: none.
	 */
	visitor = { on: -1e9, off: -1e9, from: [0, 0] as P2, to: [0, 0] as P2, near: 0, y: 0, dip: 0, face: 0, lamp: 0, lampOn: false, shine: 0, blinkAt: 0, shut: 0, sway: 0 };
	/** The visitor's own stream: whether it comes, where from, its blinks (the scenes' dice stay as they were without it). */
	private visitR: Rng;
	/** The thorn's own dice, whether it comes this morning (the other scenes' dice stay as they were without it). */
	private thornR: Rng;
	/** The draws for the robot's quiet spells (`Robot.spellWanted`) and the fox's stalks (`Fox.stalkWanted`): theirs alone, so asking for them leaves every other chance in the Sim as it was. */
	readonly spellR: Rng;
	readonly stalkR: Rng;
	/** The fox's chases of the squirrel (`Fox.chaseWanted`): theirs alone, likewise. */
	readonly chaseR: Rng;
	/**
	 * The thorn (scene `thorn`), for story.ts to draw: which fore paw has it (0 left, 1 right); in its pad (`in`), or
	 * held in the tips of the robot's other hand (`held`, since its tug at `tugAt`), flicked at `flick` from `from` to
	 * land at `to` (`landed` once the tink is told); the fox limping since `came`, to sit asking at `ask`, sat since `asked`. The bandage: wound on that paw (`wrap`, 0..1 as it
	 * goes on), `worn` until `offAt`; pulled off (`off`, 0..1: slid down the leg, then in its teeth while `mouth`)
	 * and left lying at `left` (where, its turn and when) till the next dawn.
	 */
	thorn = {
		due: 1e9,
		paw: 0 as 0 | 1,
		in: false,
		held: false,
		flick: -1e9,
		from: [0, 0, 0] as V3,
		to: [0, 0, 0] as V3,
		landed: true,
		asked: -1e9,
		ask: null as Spot | null,
		came: -1e9,
		tugAt: -1e9,
		wrap: 0,
		worn: false,
		offAt: 1e9,
		off: 0,
		mouth: false,
		left: null as { x: number; z: number; yaw: number; at: number } | null,
	};
	/** The bandage the fox pulled off, where it lies, until the next dawn (`thorn.left`); none after. */
	get bandageLying(): { x: number; z: number; yaw: number; at: number } | null {
		const l = this.thorn.left;
		return l && Math.floor((this.time - DAWN) / DAY) === Math.floor((l.at - DAWN) / DAY) ? l : null;
	}
	/** A hand of the robot's on the fox (0 left, 1 right), and the fox's parts it rests on: kept out of each other's way-giving. */
	touch: { hand: 0 | 1; on: readonly string[] } | null = null;
	/** Scenes asked for at a second (scripts' `--scene name@second`): started then, whatever the dice say. */
	asked: { name: AskedName | SqAsk | WorksAsk; at: number }[] = [];
	/** The day (counted from the first dawn) of the last day scene and which it was, of the last night scene, and of the morning after a night asleep together. */
	sceneDay = { day: -1, last: null as SceneName | null, night: -1, slept: -1 };
	private r: Rng;
	/** The igniter's own stream: its ticks are drawn from nothing else's. */
	private lightR: Rng;

	/**
	 * `solids`: the footprints the two know of (all of them; the nav check leaves one out to see itself fail). `at`:
	 * where each stands at the first step (`OPENING`, the robot at its keys and the fox beside it; a check's part puts
	 * them where its act is, so that it does not hang on how a walk from the opening went).
	 */
	constructor(
		seed = 1,
		readonly solids: readonly Solid[] = SOLIDS,
		at: Starts = OPENING,
	) {
		this.r = rng(seed * 7919 + 13);
		this.lightR = rng(seed * 15485863 + 31);
		this.visitR = rng(seed * 32452843 + 47);
		this.thornR = rng(seed * 67867967 + 61);
		this.thorn.due = THORN_FIRST[0] + this.thornR() * (THORN_FIRST[1] - THORN_FIRST[0]);
		this.spellR = rng(seed * 49979687 + 53);
		this.stalkR = rng(seed * 67867967 + 59);
		this.chaseR = rng(seed * 86028157 + 67);
		this.robot = new Robot(this, at.robot);
		this.fox = new Fox(this, at.fox, at.foxPosture);
		this.robot.r = rng(seed * 104729 + 11);
		this.fox.r = rng(seed * 1299709 + 23);
		this.squirrel = new Squirrel(seed);
	}

	/** After the fire story's work is done and before dawn: the hours they sleep. */
	get isNight() {
		return this.d >= NIGHT_FROM && this.d < DAWN;
	}
	/** Seconds until the two set out for their marks. */
	get untilGather() {
		// (None while the gathering is due and not yet begun, as while a thorn holds it back: they set out the moment it is
		// seen to.)
		if (this.d >= GATHER_AT && this.d < STORY_AT + 1 && this.duskDay !== Math.floor(this.time / DAY)) return 0;
		return (((GATHER_AT - this.d) % DAY) + DAY) % DAY;
	}
	/** Whether a press now would start the story. */
	get canStart() {
		return this.story.phase === 'none' && this.time - this.story.ended > 1.5;
	}
	/** A rehearsal is on: no fire story starts meanwhile. */
	rehearsing = false;
	/** What the robot builds, and how far it has got (projects.ts). */
	works: Works = newWorks();
	/**
	 * Puts the robot through acts of its own, for a still of one (scripts/hero-shot.ts `--rehearse`) and for the
	 * check's sweep of every act after every other (scripts/hero-nav-check.ts): it walks to each part's place, turns
	 * as it says, waits for its second if it names one, and plays the act. The fox lives on as it likes.
	 */
	rehearse(parts: readonly Rehearsed[]) {
		this.rehearsing = true;
		this.robot.interrupt(this.robot.rehearsal(parts));
	}
	/**
	 * For the nav check: puts a fault in (the tail ignores solids; routes and facings are a circle's, shortest way; or
	 * the robot's arms are not kept out of its own body, and its stretch goes up over its head).
	 */
	fault(which: 'tail' | 'narrow' | 'self' | 'hull' | 'reach' | 'blind') {
		this.plant[which] = true;
		if (which === 'narrow') {
			this.robot.grid.comfort = 0;
			this.fox.grid.comfort = 0;
		}
	}
	private startStory(dusk: boolean) {
		if (this.rehearsing) return;
		this.story.phase = 'gather';
		this.story.s = -1;
		this.story.dusk = dusk;
		this.story.waited = 0;
		this.story.robotDone = false;
		this.story.foxDone = false;
		this.robot.interrupt();
		this.fox.interrupt();
		if (this.scene.name) this.endScene();
	}

	/** Tells a scene's moment (`Beat`) from where `w` is. */
	beat(w: Walker, b: Beat, dur = 0, strength = 1) {
		const name = this.scene.name ?? w.inScene;
		if (!name) return;
		this.emit({ kind: 'scene', beat: b, scene: name, who: w === this.fox ? 'fox' : 'robot', x: w.mover.x, z: w.mover.z, time: this.time, dur, strength });
	}
	/**
	 * How long each scene may run at most before it is called off (sleep: through the night and the lie-in after; the
	 * thorn: a trot of up to 4.5 m out to the long grass, `Sim.thornGrass`, before its 50 s: the limp out onto bare ground and over to the robot).
	 */
	private static readonly SCENE_MAX: Record<SceneName, number> = { pet: 34, comfort: 40, greet: 20, sleep: 40, tailFire: 44, visitor: 28, thorn: 64 };
	/** How long before the two set out for the fire story each must be begun (about how long each takes; for pet, up to its look back, which their setting out may cut short; the thorn, its 48 s from setting out to the hand licked, at most (the trot out to the long grass, the limp out of it and over, the paw seen to, the thanks), less the `THORN_HOLD` the gathering waits for it). */
	private static readonly SCENE_ROOM: Record<SceneName, number> = { pet: 17, comfort: 31, greet: 11, sleep: 0, tailFire: 46, visitor: 0, thorn: 30 };
	/**
	 * Picks the scenes (twice a second). Each night, once their parts in the fire story are done: in the rain the fox
	 * lies low and the robot comes to shelter it; once in a long visit, on a dry night by the fire, the tail fire; else
	 * the two fall asleep together. (A night scene may run on past dawn: there are some fifty seconds before they set
	 * out for the next story.) By day (a day is `DAY` seconds: the morning has room for one short scene), most days: a
	 * greeting, after a night apart; comfort for a fox left low by the dead fire, after a night apart; a fond moment at
	 * the keys. Never the same day scene twice running, never into the fire story or a storm. A scene ends when both
	 * have left it, or when it has run too long.
	 */
	private direct() {
		const sc = this.scene;
		const r = this.robot;
		const f = this.fox;
		if (sc.name) {
			if (sc.name === 'thorn') this.thornCall();
			const over = this.time - sc.began > 1 && !r.inScene && !f.inScene;
			if (over || this.time - sc.began > Sim.SCENE_MAX[sc.name]) this.endScene();
			// (The fox lying in after a night's sleep, the robot up: it may step away from it to hold a crumb out for the
			// tit, `Robot.palmAt`, the mornings being short and the lie-in most of one.)
			else if (sc.name === 'sleep' && !r.inScene && !this.isNight && this.tick % 30 === 0 && !this.robotSpell && !r.spellComing && r.palmNo() === null) {
				const spell = r.spellWanted();
				if (spell) r.interrupt(r.spellPart(spell));
			}
			return;
		}
		if (this.tick % 30 !== 0) return;
		const st = this.story;
		// (At night the story's fire burns on after its two parts are done: they may settle down then.)
		const free = st.phase === 'none' || (this.isNight && st.phase === 'run' && st.robotDone && st.foxDone);
		if (this.rehearsing || !free || this.storm || this.birdHold > this.time) return;
		// (A thorn asked for waits for the room it takes before the fire story's gathering, as one of its own choosing does.)
		const asked = this.asked.find((a) => this.time >= a.at && (a.name !== 'visitor' || this.visitorMay) && (a.name !== 'roof' || f.climbMay(true)) && (a.name !== 'thorn' || this.untilGather > Sim.SCENE_ROOM.thorn));
		if (asked) {
			this.asked = this.asked.filter((a) => a !== asked);
			if (asked.name === 'bird') this.birdAsked = this.time;
			else if (asked.name === 'roof') f.interrupt(f.roofOuting());
			else if (asked.name === 'still' || asked.name === 'palm') this.spellAsked = { kind: asked.name, at: this.time };
			else if (asked.name === 'stalk') this.stalkAsked = this.time;
			else if (asked.name === 'forage') this.moveBird(0, 'forage');
			else if (asked.name === WORKS_ASK) this.works.asked = this.time;
			else if (isSqAsk(asked.name)) throw new Error(`${asked.name}@${asked.at} reached direct(): stepSquirrel takes the squirrel's`);
			else this.startScene(asked.name);
			return;
		}
		// (The robot in a quiet spell, or on its way to one: nothing starts till it is over.)
		if (this.robotSpell || this.robot.spellComing) return;
		// The fox and the squirrel down on the ground (`Fox.chaseWanted`): after it, whatever the robot is building; and
		// nothing starts while it is at it.
		if (f.chasing) return;
		if (!this.isNight && f.chaseWanted()) {
			f.interrupt(f.chasePart());
			return;
		}
		// (Nor while it is at a beat of what it builds, or one is due and the morning has room for it, projects.ts; but
		// a crumb the tit could come to now is held out first, those moments being few: the works wait for it.)
		if (this.works.busy) return;
		if (worksDue(this)) {
			const palm = !this.isNight && !f.stalkOn ? r.spellWanted(true) : null;
			if (palm) r.interrupt(r.spellPart(palm));
			return;
		}
		// (Nor while the fox stalks a bird on the ground.)
		if (f.stalkOn) return;
		// The fox and a bird out of reach (`Fox.birdWanted`): whatever it was at, it leaves for this.
		if (!this.isNight) {
			const bird = f.birdWanted();
			if (bird) {
				f.interrupt(f.birdPart(bird));
				return;
			}
			// The fox and a bird on the ground (`Fox.stalkWanted`): stalked.
			const stalk = f.stalkWanted();
			if (stalk) {
				f.interrupt(f.stalkPart(stalk));
				return;
			}
			// The robot's quiet spells (`Robot.spellWanted`): held still, or a crumb held out for a bird.
			const spell = r.spellWanted();
			if (spell) {
				r.interrupt(r.spellPart(spell));
				return;
			}
			// (One asked for and not yet begun: no scene takes the time it waits for.)
			if (this.spellAsked) return;
		}
		const day = Math.floor((this.time - DAWN) / DAY);
		const dry = !this.raining && this.wx.rain < 0.05;
		if (this.isNight) {
			// (One night scene a night, decided as soon as both are free of the story.)
			if (r.down || f.asleep || this.d >= 54 || this.sceneDay.night === day) return;
			this.sceneDay.night = day;
			if (this.raining && this.wx.rain < 0.8) this.startScene('comfort');
			else if (dry && this.wx.pool < 0.15 && this.time > 150 && sc.played.tailFire === undefined && this.r() < 0.3) this.startScene('tailFire');
			// (Now and then, on a dry night, a visitor at the meadow's edge: never two nights running.)
			else if (dry && this.time > 150 && this.time - (sc.played.visitor ?? -1e9) > 2 * DAY && this.visitR() < 0.25) this.startScene('visitor');
			// (Most dry nights; on the others each sleeps where it likes, and the morning may bring a greeting.)
			// (Not while something it builds is under way: it sleeps at its own place, to be up for it, projects.ts.)
			else if (dry && this.r() < 0.7 && !worksUnderWay(this)) this.startScene('sleep');
			return;
		}
		const awake = r.awake && !r.down && f.awake && !f.asleep && !f.roaming;
		// (Straight on from a night's sleep together: they have only now got up.)
		const rested = sc.last === 'sleep' ? 1 : 4;
		if (!awake || this.sceneDay.day === day || this.time - sc.ended < rested || this.time - st.ended < 6) return;
		const since = (((this.d - DAWN) % DAY) + DAY) % DAY;
		// (Did they spend the night apart? Then a greeting, or a fox left low by the dead fire.)
		const apart = this.sceneDay.slept !== day;
		// (The thorn, once due (`thorn.due`): it takes the first dry morning with room for it and the long grass near enough the robot.)
		if (dry && this.time >= this.thorn.due && this.untilGather > Sim.SCENE_ROOM.thorn && this.thornGrass() !== null) {
			this.sceneDay.day = day;
			this.startScene('thorn');
			return;
		}
		const can: [SceneName, number][] = [];
		if (dry && apart && since > 1.5 && since < 10) can.push(['greet', 1]);
		if (apart && since > 2 && since < 9) can.push(['comfort', this.raining ? 1 : 0.5]);
		// (It is at its keys, or on its way to them of a morning from where it spent the night: from further they are a long walk.)
		// (Its walk there, at its waddle, and the fox's, at its trot, have to fit before they set out too.)
		const t = SPOTS.terminal;
		// (Round the other where it stands; where it stands in the only way, through it and a little more: it moves over.)
		const walk = (w: Walker) => {
			const length = (p: P2[] | null) => (p ? p.reduce((n, q, i) => (i ? n + Math.hypot(q[0] - p[i - 1][0], q[1] - p[i - 1][1]) : 0), 0) : Infinity);
			const round = length(w.grid.path([w.mover.x, w.mover.z], [t.x, t.z], w.planDiscs()));
			return round < Infinity ? round : length(w.grid.path([w.mover.x, w.mover.z], [t.x, t.z], [])) + 1.5;
		};
		const rw = walk(r);
		// (From early on, so that of a morning apart it may come over to ask instead of to greet: after a night asleep
		// together the morning is mostly gone by the time they are up.)
		if (dry && since > 1 && rw < 7.5 && this.untilGather > Sim.SCENE_ROOM.pet + Math.max(rw / 0.45, walk(f) / 0.8)) can.push(['pet', 1]);
		// (And after a greeting or a comfort, still the walk to their places for the fire story: its gathering does not
		// wait for one coming from the far end of the clearing with the fox underfoot. A pet ends at the keys.)
		for (const [name, rate] of can) {
			if (name === this.sceneDay.last || this.untilGather < Sim.SCENE_ROOM[name] + (name === 'pet' ? 0 : rw / 0.45)) continue;
			if (this.r() < 0.12 * rate) {
				this.sceneDay.day = day;
				this.startScene(name);
				return;
			}
		}
	}
	private startScene(name: SceneName) {
		const sc = this.scene;
		sc.name = name;
		sc.phase = 'start';
		sc.began = this.time;
		sc.played[name] = this.time;
		// (The last one played, night ones too: the same is never played twice running, and a night between is a scene.)
		this.sceneDay.last = name;
		sc.poked = [-1e9, -1e9];
		// (The thorn's next, by its own dice: an hour or more on.)
		if (name === 'thorn') this.thorn.due = this.time + THORN_AGAIN[0] + this.thornR() * (THORN_AGAIN[1] - THORN_AGAIN[0]);
		if (name === 'visitor') this.visitorCome();
		// (The thorn is the fox's to begin with: the robot is called into it once the fox comes to it, `thornCall`.)
		if (name !== 'thorn') this.robot.interrupt(this.robot.scenePart(name));
		this.fox.interrupt(this.fox.scenePart(name));
		if (name !== 'thorn') this.robot.inScene = name;
		this.fox.inScene = name;
	}
	private endScene() {
		const sc = this.scene;
		// Called off with one still in it: it goes back to its own life (a fox asleep for the night stays asleep).
		if (this.robot.inScene) this.robot.interrupt();
		if (this.fox.inScene && !this.fox.asleep) this.fox.interrupt();
		this.fox.inScene = null;
		// A fire nobody put out goes out by itself (it never spreads past its spot).
		if (this.blaze.lit > this.blaze.out) this.blaze.out = this.time;
		// Nor does a visitor stay on once its scene is over: it turns away.
		if (this.visitor.on > this.visitor.off) this.visitorGo();
		// A thorn called off before it was pulled: the fox has worked it out of the pad itself. A strip half wound on is worn.
		const th = this.thorn;
		if (sc.name === 'thorn') {
			th.in = false;
			th.held = false;
			this.fox.sore = null;
			if (th.wrap > 0 && !th.worn) {
				th.wrap = 1;
				th.worn = true;
				th.offAt = this.time + THORN.wear;
			}
		}
		sc.last = sc.name;
		sc.name = null;
		sc.phase = '';
		sc.ended = this.time;
		this.touch = null;
	}
	/** A visitor may come now: the night, before the small hours, both of them up. */
	get visitorMay(): boolean {
		return this.isNight && this.d < 54 && !this.robot.down && !this.fox.asleep;
	}
	/**
	 * Its eyes glint at one of `VISITOR_SPOTS` (just outside the meadow the two walk, in the long grass under the wood),
	 * looking at the fox; it will come `VISITOR.closer` metres toward it.
	 */
	private visitorCome() {
		const v = this.visitor;
		const [x, z] = VISITOR_SPOTS[Math.floor(this.visitR() * VISITOR_SPOTS.length)];
		const f = this.fox.mover;
		const d = Math.hypot(f.x - x, f.z - z) || 1;
		v.from = [x, z];
		v.to = [x + ((f.x - x) / d) * VISITOR.closer, z + ((f.z - z) / d) * VISITOR.closer];
		v.near = 0;
		v.dip = 0;
		v.y = heightAt(x, z) + VISITOR_EYE_Y;
		v.face = headingOf(f.x - x, f.z - z);
		v.on = this.time;
		v.off = -1e9;
		v.lamp = 0;
		v.lampOn = false;
		v.shine = 0;
		v.shut = 0;
		v.blinkAt = this.time + VISITOR.rise + this.visitR() * VISITOR.blinkMore;
		this.emit({ kind: 'visitor', what: 'on', x, z, y: v.y, time: this.time, strength: 1 });
	}
	/** It turns away into the dark: its eyes go as its head comes round. */
	private visitorGo() {
		const v = this.visitor;
		v.off = this.time;
		const [x, z] = this.visitorAt();
		this.emit({ kind: 'visitor', what: 'off', x, z, y: v.y, time: this.time, strength: 1 });
	}
	/** Whether the visitor is there still (its eyes may be shut a moment). */
	get visitorHere(): boolean {
		return this.visitor.on > this.visitor.off;
	}
	/** The middle of its eyes, where a look at it goes. */
	visitorLook(): V3 {
		const [x, z] = this.visitorAt();
		return [x, this.visitor.y - VISITOR_DIP * this.visitor.dip, z];
	}
	/** Where it stands now (its head, over the ground). */
	visitorAt(): P2 {
		const v = this.visitor;
		return [lerp(v.from[0], v.to[0], v.near), lerp(v.from[1], v.to[1], v.near)];
	}
	/**
	 * The visitor, a step: it comes nearer at its time, its head dipped once on the way (a sniff of the ground); it
	 * keeps its eyes on the fox, swaying a little as it stands; it blinks now and then. Its eyes throw back the fire's
	 * light, dim, and the robot's lamps once they are on it (`lamp`, up over `VISITOR.lampUp` once `lampOn`);
	 * `VISITOR.stare` seconds in the full of them and it turns away (and after `VISITOR.most` whatever happens). `shine`
	 * follows at a bounded rate, so the eyes come up and go gradually: no flash.
	 */
	private stepVisitor() {
		const v = this.visitor;
		if (v.on < 0) return;
		const t = this.time;
		const since = t - v.on;
		const gone = v.off >= v.on;
		if (gone && t - v.off > VISITOR.turnAway + 1) {
			v.on = -1e9;
			v.shine = 0;
			return;
		}
		const u = clamp((since - VISITOR.approach) / VISITOR.approachDur);
		v.near = u * u * (3 - 2 * u);
		v.dip = Math.sin(Math.PI * clamp((u - 0.25) / 0.5)) ** 2;
		v.sway = 0.04 * Math.sin(t * 0.7) + 0.02 * Math.sin(t * 1.9 + 1);
		const [x, z] = this.visitorAt();
		const f = this.fox.mover;
		// Its look: on the fox, turned slowly; going, round away from the light.
		const want = gone ? headingOf(x - f.x, z - f.z) + 0.6 : headingOf(f.x - x, f.z - z) + 0.12 * Math.sin(t * 0.45);
		v.face = easeAngle(v.face, want, DT, gone ? VISITOR.turnAway / 3 : 0.8);
		v.lamp = clamp(v.lamp + (v.lampOn && !gone ? DT : -DT) / VISITOR.lampUp);
		if (v.lamp < 1) this.visitorLit = t;
		if (!gone && (t - this.visitorLit > VISITOR.stare || since > VISITOR.most)) this.visitorGo();
		// Blinks: a quick shut and open (a little slower than a fox's), now and then twice; one as it turns to go.
		if (t > v.blinkAt + 0.24) v.blinkAt = t + (this.visitR() < 0.2 ? 0.1 : VISITOR.blinkEvery + this.visitR() * VISITOR.blinkMore);
		v.shut = t >= v.blinkAt ? Math.sin((Math.PI * (t - v.blinkAt)) / 0.24) : 0;
		// How much light comes back: the fire's (low), the lamps' (all of it), never more than a step's worth at once.
		const want2 = gone ? 0 : (this.fireLit ? 0.45 : 0.3) * smooth(0, VISITOR.rise, since) + 0.55 * v.lamp;
		v.shine += clamp(want2 - v.shine, -DT / 0.6, DT / 0.5);
	}
	/** When the lamps last came up full on the visitor (`stepVisitor`). */
	private visitorLit = 0;
	/**
	 * The visitor's eyes as they are seen: each eye's place and how much light it throws back (0..1: `shine`, less as
	 * its lids shut, as the head turns that eye from the light, and with the head down), and how much of the light is
	 * the lamps' (the rest the fire's: what colour comes back, story.ts). Null with no visitor, or once it is gone.
	 */
	visitorEyes(): { eyes: [V3, V3]; glow: [number, number]; lamp: number } | null {
		const v = this.visitor;
		if (v.on < 0) return null;
		const [x0, z0] = this.visitorAt();
		const fwd: V3 = [Math.cos(v.face), 0, -Math.sin(v.face)];
		const right: V3 = [Math.sin(v.face), 0, Math.cos(v.face)];
		const x = x0 + right[0] * v.sway;
		const z = z0 + right[2] * v.sway;
		const y = v.y - VISITOR_DIP * v.dip + 0.012 * Math.sin(this.time * 1.3);
		// (The light comes from the clearing: the robot, the fire and the eye all lie that way.)
		const rm = this.robot.mover;
		const lx = rm.x - x;
		const lz = rm.z - z;
		const ll = Math.hypot(lx, lz) || 1;
		const eyes: [V3, V3] = [-1, 1].map((sd) => [x + (right[0] * sd * VISITOR_EYES) / 2 + fwd[0] * 0.01, y, z + (right[2] * sd * VISITOR_EYES) / 2 + fwd[2] * 0.01] as V3) as [V3, V3];
		const glow = [-1, 1].map((sd) => {
			// Each eye looks a little out to its own side; it throws the light back while it faces it.
			const a = v.face - sd * 0.3;
			const c = (Math.cos(a) * lx - Math.sin(a) * lz) / ll;
			return v.shine * (1 - v.shut) * smooth(0.15, 0.75, c) * (1 - 0.45 * v.dip);
		}) as [number, number];
		return { eyes, glow, lamp: v.lamp };
	}
	/**
	 * The thorn: once the fox is limping (`phase` 'limp' on), the robot comes, when what it is doing is done: an act
	 * played to its end, its typing to the end of a word or two, a walk anywhere at once.
	 */
	private thornCall() {
		const r = this.robot;
		const p = this.scene.phase;
		if (r.inScene || (p !== 'limp' && p !== 'come' && p !== 'ask') || r.down) return;
		const waited = this.time - this.thorn.came;
		if (r.act && (r.actDur > 1e8 ? waited < 1.2 : waited < 9)) return;
		r.interrupt(r.scenePart('thorn'));
		r.inScene = 'thorn';
	}
	/**
	 * Where the long grass is, near the robot, for the thorn: a place the fox can trot into (open to it, clear of
	 * things, dry, a way there), 1.4 to 2.4 m off the robot and toward the camera, where the grass grows thickest and
	 * tallest (plants.ts: tufts where it `grows`, off the worn path, tallest and thickest where `lush` is high); if
	 * none is that near (the robot by the stove or the desk, bare ground all round), out to 4.5 m; and near enough bare
	 * ground for it to limp out onto (`thornLick`), and from there somewhere to sit and ask the robot (`thornAsk`): stung
	 * where it could not, it would only limp off. The best, with that, or none.
	 */
	thornGrass(): { x: number; z: number; lick: { x: number; z: number } } | null {
		const r = this.robot.mover;
		const f = this.fox;
		const fm = f.mover;
		let best: { x: number; z: number; lick: { x: number; z: number } } | null = null;
		let bs = -Infinity;
		for (const ring of THORN_RINGS) {
			if (best) break;
			for (let k = 0; k < 32; k++) {
				const a = (k / 32) * Math.PI * 2;
				for (const d of ring) {
					const x = r.x + Math.cos(a) * d;
					const z = r.z - Math.sin(a) * d;
					if (!grows(x, z) || pathAt(x, z) > 0.1) continue;
					const lush = fbm2(x * 0.7 + 5, z * 0.7 + 40);
					const score = lush + 0.35 * (Math.cos(a) * Math.SQRT1_2 - Math.sin(a) * Math.SQRT1_2) - 0.15 * Math.abs(d - 1.7) - 0.1 * Math.hypot(x - fm.x, z - fm.z);
					if (lush < THORN_LUSH || score <= bs) continue;
					if (!f.grid.open(x, z) || !clear(x, z, f.cfg.r + 0.12, this.solids) || inWater(x, z, this.wx.pool) || hidesFire(x, z, f.cfg.r, f.tall)) continue;
					if (!f.grid.path([fm.x, fm.z], [x, z], f.planDiscs())) continue;
					const lick = this.thornLick(x, z);
					if (!lick) continue;
					if (!this.thornAsk(lick)) continue;
					bs = score;
					best = { x, z, lick };
				}
			}
		}
		return best;
	}
	/**
	 * Where the fox, stung at (x, z) in the long grass, limps out to and sits to lick the pad: bare ground seen from the eye (`seenAt`)
	 * `THORN_OUT` on from it toward the robot, or turned up to 2 rad either side of that, clear of things and off the
	 * robot, with a way there (`thornLimpSeen`) out of the grass at once and seen at its end, so that the three-legged
	 * limp is on open ground. The nearest turn first, then the shortest; none if nowhere is.
	 */
	thornLick(x: number, z: number): { x: number; z: number } | null {
		const f = this.fox;
		const r = this.robot.mover;
		const toR = headingOf(r.x - x, r.z - z);
		for (const turn of [0, 0.4, -0.4, 0.8, -0.8, 1.2, -1.2, 1.6, -1.6, 2.0, -2.0])
			for (const d of THORN_OUT.slice(1)) {
				const c = Math.cos(toR + turn);
				const n = -Math.sin(toR + turn);
				const lx = x + c * d;
				const lz = z + n * d;
				if (!seenAt(lx, lz, this.solids) || Math.hypot(lx - r.x, lz - r.z) < 0.9) continue;
				if (!f.grid.open(lx, lz) || !clear(lx, lz, f.cfg.r + 0.06, this.solids) || inWater(lx, lz, this.wx.pool) || hidesFire(lx, lz, f.cfg.r, f.tall)) continue;
				const way = f.grid.path([x, z], [lx, lz], f.planDiscs());
				if (way && this.thornLimpSeen(way, d)) return { x: lx, z: lz };
			}
		return null;
	}
	/**
	 * Whether the fox's limp along `way` (corner points, `d` straight) is seen: no more than `THORN_ROUND` longer than
	 * straight, past its first `THORN_OUT[0]` (still in the grass) on bare ground (`bareAt`), and its last
	 * `THORN_LIMP_SEEN` with nothing between it and the eye (`seenAt`), every fifth of a metre.
	 */
	thornLimpSeen(way: readonly (readonly [number, number])[], d: number): boolean {
		let all = 0;
		for (let i = 1; i < way.length; i++) all += Math.hypot(way[i][0] - way[i - 1][0], way[i][1] - way[i - 1][1]);
		if (all > d + THORN_ROUND) return false;
		let run = 0;
		for (let i = 1; i < way.length; i++) {
			const [ax, az] = way[i - 1];
			const [bx, bz] = way[i];
			const len = Math.hypot(bx - ax, bz - az);
			for (let o = 0; o < len; o += 0.2) {
				const px = ax + ((bx - ax) * o) / len;
				const pz = az + ((bz - az) * o) / len;
				if (run + o > THORN_OUT[0] && !(run + o > all - THORN_LIMP_SEEN ? seenAt(px, pz, this.solids, 0.1) : bareAt(px, pz, 0.1))) return false;
			}
			run += len;
		}
		return true;
	}
	/**
	 * Where the robot stands to take the sat fox's paw: `THORN_REACH` on from the paw the way the fox faces (a little
	 * round to either side if that is shut), facing the paw across the gap, the two side on to the eye (`sideOn`), on
	 * clear ground off the fox's body; while the fox is still on its way, from where it will sit (`thorn.ask`). Read from
	 * the eye (`thornSeen`) as the fox was asked to sit, which it sits within a few centimetres of. None if nowhere is.
	 */
	thornStand(): Spot | null {
		const r = this.robot;
		const a = this.thorn.ask;
		const coming = (this.scene.phase === 'limp' || this.scene.phase === 'come') && a;
		const h = coming ? a.face : this.fox.mover.h;
		const pad: V3 = coming ? [a.x + Math.cos(h) * THORN_PAW[0], THORN_PAW[1], a.z - Math.sin(h) * THORN_PAW[0]] : this.thornPad();
		const fx = coming ? a.x : this.fox.mover.x;
		const fz = coming ? a.z : this.fox.mover.z;
		for (const d of [THORN_REACH, THORN_REACH + 0.04, THORN_REACH - 0.03])
			for (const turn of [0, 0.12, -0.12, 0.24, -0.24]) {
				const x = pad[0] + Math.cos(h + turn) * d;
				const z = pad[2] - Math.sin(h + turn) * d;
				const far = Math.hypot(x - fx, z - fz);
				if (!sideOn({ x: fx, z: fz, r: this.fox.cfg.r, h: this.fox.tall }, { x, z, r: RB.radius, h: r.tall }, THORN_PAW[0], far - RB.radius - 0.05, THORN_PAW[1], this.solids)) continue;
				const face = headingOf(pad[0] - x, pad[2] - z);
				if (r.grid.open(x, z) && clear(x, z, RB.radius + 0.03, this.solids) && !inWater(x, z, this.wx.pool) && r.foxGap(x, z) >= 0.04 && this.thornRoom(x, z, face) && (!a || this.thornSeen(a.x, a.z, a.face, x, z)) && r.grid.path([r.mover.x, r.mover.z], [x, z], r.planDiscs()))
					return { x, z, face };
			}
		return null;
	}
	/**
	 * Whether a robot at (x, z) facing `face` has room to bow to the paw there: its barrel, which goes out over its feet
	 * as it bows, off the walls; and nothing as tall as its hands are low under where its arms go, on their way in and at
	 * the paw (`THORN_ARMS_OUT` to either side, `THORN_ARMS_AHEAD` on). A working hand that came in by the desk's
	 * crate went down its side and was held there under the paw, 0.2 m off it (hero-reach-check).
	 */
	thornRoom(x: number, z: number, face: number): boolean {
		const tall = this.bodySolids.filter((s) => s.h > 0.3);
		if (tall.some((s) => solidDist(s, x, z) < RB.radius + 0.25)) return false;
		const c = Math.cos(face);
		const n = -Math.sin(face);
		for (let f = 0; f <= THORN_ARMS_AHEAD + 1e-6; f += 0.1)
			for (let o = -THORN_ARMS_OUT; o <= THORN_ARMS_OUT + 1e-6; o += 0.1) {
				const px = x + c * f - n * o;
				const pz = z + n * f + c * o;
				if (tall.some((s) => solidDist(s, px, pz) < ARM_RS[2] + 0.02)) return false;
			}
		return true;
	}
	/**
	 * Whether the thorn reads from the home eye with the fox sat at (fx, fz) facing `face` and the robot at (rx, rz)
	 * bowed to its paw: the fox side on to the eye (`THORN_TURNED`); its face not covered by the robot's bowed head
	 * (`THORN_HEADS`, `THORN_HEADS_APART`); its face and the held paw seen past the robot's barrel and the world's solids;
	 * and the two well inside both the wide frame and the phone's, clear of the page's words (`THORN_FRAMED`). (Come round
	 * toward the eye past the fox's side, the robot's head covered the fox's face at the bow.)
	 */
	thornSeen(fx: number, fz: number, face: number, rx: number, rz: number): boolean {
		for (const name of ['wide', 'phone'] as const) if (inFrame(name, [fx, 0.4, fz]) < THORN_FRAMED || inFrame(name, [rx, 0.65, rz]) < THORN_FRAMED) return false;
		// (The way to the eye: up at `PITCH`, along +x+z.)
		const e: V3 = [Math.cos(PITCH) * Math.SQRT1_2, Math.sin(PITCH), Math.cos(PITCH) * Math.SQRT1_2];
		const c = Math.cos(face);
		const n = -Math.sin(face);
		const turned = (c + n) * Math.SQRT1_2;
		if (turned > THORN_TURNED.to || turned < -THORN_TURNED.away) return false;
		const tl = Math.hypot(fx - rx, fz - rz) || 1;
		const [tx, tz] = [(fx - rx) / tl, (fz - rz) / tl];
		// (How far apart a ball at a and one at b are as the eye sees them, and how much nearer the eye b is.)
		const apart = (a: V3, b: V3): [number, number] => {
			const d: V3 = [b[0] - a[0], b[1] - a[1], b[2] - a[2]];
			const along = d[0] * e[0] + d[1] * e[1] + d[2] * e[2];
			return [Math.hypot(d[0] - along * e[0], d[1] - along * e[1], d[2] - along * e[2]), along];
		};
		// (`aside` to its right, (-n, c). Its head is off its line to one side or the other as it turns it: both.)
		const at = (on: number, y: number, aside = 0): V3 => [fx + c * on - n * aside, y, fz + n * on + c * aside];
		const fh = THORN_HEADS.fox;
		const head: V3 = [rx + tx * THORN_HEADS.robot.on, THORN_HEADS.robot.up, rz + tz * THORN_HEADS.robot.on];
		for (const side of [-1, 1]) {
			const [off, along] = apart(at(fh.on, fh.up, side * fh.aside), head);
			if (along > 0 && off < fh.r + BARREL_R + THORN_HEADS_APART) return false;
		}
		const seen = (p: V3): boolean => {
			for (const y of THORN_HEADS.barrel) {
				const [o, a] = apart(p, [rx, y, rz]);
				if (a > 0 && o < RB.radius + 0.03) return false;
			}
			for (let t = 0.1; p[1] + t * e[1] < 1.6; t += 0.1) {
				const q: V3 = [p[0] + t * e[0], p[1] + t * e[1], p[2] + t * e[2]];
				if (this.solids.some((k) => k.h > q[1] && solidDist(k, q[0], q[2]) < 0.03)) return false;
			}
			return true;
		};
		return seen(at(fh.on + fh.r, fh.up, -fh.aside)) && seen(at(fh.on + fh.r, fh.up, fh.aside)) && seen(at(THORN_PAW[0], THORN_PAW[1]));
	}
	/**
	 * How much of the ground behind a fox sat at (fx, fz) is open as the home eye sees it, 0 to 1: the share of the
	 * places within `THORN_OPEN_BEHIND` beyond it, `THORN_OPEN_SIDE` to either side, with nothing over 0.3 m on them, so
	 * it is drawn against the ground and not against a tank or a crate. (Asked before the thorn's stand at the green tank,
	 * the fox sat squeezed between it and the robot.) Where it sits only (`thornAsk`): the robot comes to it there.
	 */
	thornOpen(fx: number, fz: number): number {
		const tall = [...this.solids, ...this.bodySolids].filter((k) => k.h > 0.3);
		let open = 0;
		let all = 0;
		for (let d = 0.2; d <= THORN_OPEN_BEHIND + 1e-6; d += 0.1)
			for (let o = -THORN_OPEN_SIDE; o <= THORN_OPEN_SIDE + 1e-6; o += 0.1) {
				const px = fx - (d - o) * Math.SQRT1_2;
				const pz = fz - (d + o) * Math.SQRT1_2;
				all++;
				if (!tall.some((k) => solidDist(k, px, pz) < 0.05)) open++;
			}
		return open / all;
	}
	/**
	 * Where the fox sits to ask: most of a metre on from where it is, toward the robot (which comes the rest of the way
	 * to it), side on to the eye and turned as near to the robot as that lets it, out of the long grass (which would
	 * hide the paw), with room for the robot to stand facing it across the gap its paw is held out into (`THORN_REACH` on
	 * from the paw, off the walls; the two side on to the eye, `sideOn`), nearest where the robot is, and a way there for
	 * each; from `fm`, where
	 * it licks the pad (`thornLick`), and it and the way there seen from the eye (`seenAt`), its legs and the paw too.
	 */
	thornAsk(fm: { x: number; z: number }): Spot | null {
		const rb = this.robot;
		const r = rb.mover;
		const f = this.fox;
		const toR = headingOf(r.x - fm.x, r.z - fm.z);
		let best: Spot | null = null;
		let bs = -Infinity;
		for (let k = 0; k < 48; k++) {
			const a = (k / 48) * Math.PI * 2;
			for (const d of [0.7, 0.95, 1.2, 1.5, 1.8, 2.2, 2.6, 3.0]) {
				const x = fm.x + Math.cos(a) * d;
				const z = fm.z - Math.sin(a) * d;
				if (!seenAt(x, z, this.solids) || !seenAt((x + fm.x) / 2, (z + fm.z) / 2, this.solids)) continue;
				let open = -1;
				const there = headingOf(r.x - x, r.z - z);
				for (const base of [Math.PI / 4, (-3 * Math.PI) / 4])
					for (const tw of [0, 0.2, -0.2, 0.4, -0.4]) {
						const face = base + tw;
						// (The robot across the gap from it, on the way it faces: `thornStand`.)
						const rx = x + Math.cos(face) * (THORN_PAW[0] + THORN_REACH);
						const rz = z - Math.sin(face) * (THORN_PAW[0] + THORN_REACH);
						const near = Math.cos(a - toR) + 0.6 * Math.cos(face - there) - 1.5 * Math.abs(tw) - 0.3 * Math.abs(d - 0.95) - 0.3 * Math.hypot(rx - r.x, rz - r.z);
						if (near + THORN_OPEN_WEIGHT <= bs) continue;
						if (open < 0) open = this.thornOpen(x, z);
						const score = near + THORN_OPEN_WEIGHT * open;
						if (score <= bs) continue;
						if (!f.grid.open(x, z) || !clear(x, z, f.cfg.r + 0.04, this.solids) || inWater(x, z, this.wx.pool) || hidesFire(x, z, f.cfg.r, f.tall)) continue;
						if (foxRoom(x, z, face, this.solids, [], []) < 0.12) continue;
						if (!sideOn({ x, z, r: f.cfg.r, h: f.tall }, { x: rx, z: rz, r: RB.radius, h: rb.tall }, THORN_PAW[0], THORN_PAW[0] + THORN_REACH - RB.radius - 0.05, THORN_PAW[1], this.solids)) continue;
						// (Dry a little round, too: the fox sits a hand's width off where it is asked, and `thornStand` moves with it.)
						if (!rb.grid.open(rx, rz) || !clear(rx, rz, RB.radius + 0.06, this.solids) || [0, 1, 2, 3, 4].some((j) => inWater(rx + (j ? 0.12 * Math.cos(j * 1.571) : 0), rz + (j ? 0.12 * Math.sin(j * 1.571) : 0), this.wx.pool))) continue;
						if (!this.thornRoom(rx, rz, face + Math.PI)) continue;
						if (!this.thornSeen(x, z, face, rx, rz)) continue;
						if (!f.grid.path([fm.x, fm.z], [x, z], f.planDiscs()) || !rb.grid.path([r.x, r.z], [rx, rz], [])) continue;
						bs = score;
						best = { x, z, face };
					}
			}
		}
		return best;
	}
	/**
	 * The fox has come to the robot with its thorn: the gathering for the fire story waits for them, up to
	 * `THORN_HOLD` (there is time in it before the story: their walks to their marks, and the wait there).
	 */
	get thornHolds(): boolean {
		const p = this.scene.phase;
		return this.scene.name === 'thorn' && p !== 'start' && p !== 'going' && this.d < GATHER_AT + THORN_HOLD;
	}
	/** The sore paw's pad, where the fox has it now (`THORN_PAD` in its leg's lower bone; or `at` in that bone). */
	thornPad(at: V3 = THORN_PAD): V3 {
		foxBones(this.fox.pose, this.thornBuf);
		return xform(this.thornBuf[this.thorn.paw ? ABONE.foxRFl : ABONE.foxLFl], at);
	}
	private readonly thornBuf: M4[] = [];
	/**
	 * The thorn's moments, as the acts that make them get there: out of the pad at the robot's tug (held in its
	 * other hand's tips), flicked away and landing (the tink, where it lands); the strip wound on; and, worn its
	 * while, pulled off with the fox's teeth (at a quiet moment of its own) and dropped where it sits.
	 */
	private thornTick() {
		const th = this.thorn;
		const r = this.robot;
		const f = this.fox;
		const P = THORN.pull;
		if (r.act === 'thornPull') {
			if (th.in && r.actT >= P.tug) {
				th.in = false;
				th.held = true;
				th.tugAt = this.time;
			}
			if (th.held && r.actT >= P.flick) {
				th.held = false;
				th.flick = this.time;
				th.landed = false;
				th.from = this.thornTip();
				// (Out to the side of its free hand, away from the fox, onto the ground: a flick, not a throw.)
				const m = r.mover;
				const side = r.leadR ? -1 : 1;
				const x = th.from[0] + Math.sin(m.h) * side * 0.55 - Math.cos(m.h) * 0.15;
				const z = th.from[2] + Math.cos(m.h) * side * 0.55 + Math.sin(m.h) * 0.15;
				th.to = [x, groundAt(x, z), z];
			}
		}
		if (!th.landed && this.time >= th.flick + P.fly) {
			th.landed = true;
			this.emit({ kind: 'scene', beat: 'thorn_tink', scene: 'thorn', who: 'robot', x: th.to[0], z: th.to[2], time: this.time, dur: 0, strength: 1 });
		}
		if (r.act === 'bandageWrap') th.wrap = Math.max(th.wrap, clamp((r.actT - THORN.wrap.at) / THORN.wrap.long));
		const O = THORN.off;
		if (f.act === 'bandagePull') {
			th.off = th.worn ? clamp((f.actT - O.bite) / (O.pull - O.bite)) : 0;
			if (th.worn && !th.mouth && f.actT >= O.pull) {
				th.mouth = true;
				const m = f.mover;
				this.emit({ kind: 'scene', beat: 'bandage_pull', scene: 'thorn', who: 'fox', x: m.x, z: m.z, time: this.time, dur: 0.5, strength: 1 });
			}
			if (th.mouth && f.actT >= O.drop) {
				th.mouth = false;
				th.worn = false;
				th.off = 0;
				const fb = foxBones(f.pose, this.thornBuf);
				const x = fb.nose[0];
				const z = fb.nose[2];
				th.left = { x, z, yaw: f.mover.h + 0.8, at: this.time };
			}
		} else if (th.mouth) {
			// (Called away with it in its teeth: it falls where it is.)
			th.mouth = false;
			th.worn = false;
			th.off = 0;
			th.left = { x: f.mover.x + Math.cos(f.mover.h) * 0.3, z: f.mover.z - Math.sin(f.mover.h) * 0.3, yaw: f.mover.h, at: this.time };
		}
	}
	/** Where the thorn is held up in the robot's free hand once it is out: on its top, where it is seen over the fingers. */
	thornTip(): V3 {
		const r = this.robot;
		const rb = robotBones(r.pose, this.thornBuf);
		const hand = r.leadR ? rb.handL : rb.handR;
		return [hand[0], hand[1] + 0.8 * ARM_RS[2], hand[2]];
	}
	/** The tail fire's flames now, 0 to 1: caught, growing over a few seconds; smothered quickly once put out. */
	get blazeSize(): number {
		const b = this.blaze;
		if (this.time < b.lit) return 0;
		const grown = 0.35 + 0.65 * smooth(b.lit, b.lit + 4.5, this.time);
		return b.out >= b.lit ? grown * (1 - smooth(b.out, b.out + 0.7, this.time)) : grown;
	}
	/**
	 * A place for a part of a scene (null where there is none): beside the robot, a fox's length off and turned to it
	 * (`near`: for asking, greeting, sleeping at its feet); beside the fox, for the robot to settle by (`comfort`); a
	 * step from the fire (`douse`); or, for the fox, a dry open place a way off from the robot and from everything
	 * that could catch, for the tail fire (`fire`); or, for the fox, by the robot's side or behind it from a visitor's
	 * eyes and facing them, nearest where it is (`shelter`). Seen from the camera where there is a choice.
	 */
	/**
	 * Where the robot settles for the night: near where it stands (the night is short, and a long walk would spend
	 * it), toward the fox, a little toward the fire's warmth, facing the fire, and only where a fox would have room
	 * to curl up along its feet (by the desk or against the firebox there is none).
	 */
	bedSpot(): Spot | null {
		const rb = this.robot;
		const m = rb.mover;
		const fm = this.fox.mover;
		const door = PLACES.door;
		let best: Spot | null = null;
		let bs = -Infinity;
		for (let i = -12; i <= 12; i++) {
			for (let j = -12; j <= 12; j++) {
				const x = m.x + i * 0.25;
				const z = m.z + j * 0.25;
				const far = Math.hypot(x - m.x, z - m.z);
				if (far > 3) continue;
				const score = -far - 0.6 * Math.hypot(x - fm.x, z - fm.z) - 0.15 * Math.hypot(x - door[0], z - door[2]);
				if (score <= bs || !rb.grid.open(x, z) || !clear(x, z, rb.cfg.r + 0.04, this.solids) || inWater(x, z, this.wx.pool)) continue;
				// (Nor where the fox stands now, waiting for it: its steps are held off the fox's body, `Robot.foxGap`. Nor in
				// the fire's mirror image, should the pool fill in the night: it would get up and move out of it, `clearMirror`.)
				if (rb.foxGap(x, z) < 0.12 || hidesFire(x, z, rb.cfg.r, rb.tall)) continue;
				const face = headingOf(door[0] - x, door[2] - z);
				// (A fox's place along its feet, with a hand's breadth to spare, the robot counted where it would stand.)
				const posts = [{ x, z, r: BARREL_R, top: 1.4 }];
				let curl = false;
				for (let k = 0; k < 16 && !curl; k++) {
					const a = face + (k / 16) * Math.PI * 2;
					const fx = x + Math.cos(a) * 0.64;
					const fz = z - Math.sin(a) * 0.64;
					if (!this.fox.grid.open(fx, fz)) continue;
					curl = foxRoom(fx, fz, a + Math.PI / 2, this.solids, posts, []) > 0.16 || foxRoom(fx, fz, a - Math.PI / 2, this.solids, posts, []) > 0.16;
				}
				if (!curl || !rb.grid.path([m.x, m.z], [x, z], rb.planDiscs())) continue;
				bs = score;
				best = { x, z, face };
			}
		}
		return best;
	}
	sceneSpot(kind: 'near' | 'curl' | 'low' | 'comfort' | 'douse' | 'fire' | 'shelter', w: Walker): Spot | null {
		const r = this.robot.mover;
		const fm = this.fox.mover;
		const me = w.mover;
		let best: Spot | null = null;
		let bs = -Infinity;
		const tryAt = (x: number, z: number, face: number, score: number) => {
			if (score <= bs || !w.grid.open(x, z) || !clear(x, z, w.cfg.r + 0.04, this.solids) || inWater(x, z, this.wx.pool)) return;
			// (Never in the fire's mirror image, which a fire or the water coming up would make it leave: `clearMirror`.)
			if (hidesFire(x, z, w.cfg.r, w.tall)) return;
			const o = w.other().mover;
			if (Math.hypot(x - o.x, z - o.z) < w.cfg.r + o.cfg.r + 0.06) return;
			// (The fox's whole length must fit there among the walls as it will stand, a hand's breadth to spare: by a desk leg it
			// would only edge about. The robot is not counted: the fox comes to touch it, and is held off it by the gap above.)
			if (w === this.fox && foxRoom(x, z, face, this.solids, [], []) < 0.12) return;
			// (Nor with a paw down off a slab's edge, in any posture it takes there: `pawsSpread`.)
			if (w === this.fox && pawsSpread(x, z, face, 0, PAWS_LEVEL) > PAWS_LEVEL) return;
			// (And the robot's place where its own steps may go: `free` keeps it off the fox's body, not its circle.)
			if (w === this.robot && this.robot.foxGap(x, z) < 0.06) return;
			if (!w.grid.path([me.x, me.z], [x, z], w.planDiscs())) return;
			bs = score;
			best = { x, z, face };
		};
		if (kind === 'near') {
			// Round its sides and front (the desk may be before it), nearest the camera and the fox.
			for (let k = -10; k <= 10; k++) {
				const a = r.h + (k / 10) * 2.1;
				for (const d of [0.76, 0.84, 0.94]) {
					const x = r.x + Math.cos(a) * d;
					const z = r.z - Math.sin(a) * d;
					const face = headingOf(r.x - x, r.z - z);
					tryAt(x, z, face, 0.35 * (Math.cos(a) * Math.SQRT1_2 - Math.sin(a) * Math.SQRT1_2) - 0.2 * Math.hypot(x - me.x, z - me.z) - 2 * (d - 0.76) - 0.3 * Math.abs(k / 10));
				}
			}
		} else if (kind === 'shelter') {
			// Round the robot about a fox's length off (in reach of its hand after), not out before it toward the eyes; turned to them.
			const e = this.visitorLook();
			const el = Math.hypot(e[0] - r.x, e[2] - r.z) || 1;
			for (let k = 0; k < 24; k++) {
				const a = (k / 24) * Math.PI * 2;
				for (const d of [0.85, 0.95, 1.05]) {
					const x = r.x + Math.cos(a) * d;
					const z = r.z - Math.sin(a) * d;
					const ahead = ((x - r.x) * (e[0] - r.x) + (z - r.z) * (e[2] - r.z)) / (el * d);
					tryAt(x, z, headingOf(e[0] - x, e[2] - z), -0.8 * Math.max(0, ahead) - 0.45 * Math.hypot(x - me.x, z - me.z) - 0.5 * (d - 0.85));
				}
			}
		} else if (kind === 'low') {
			// A little way off the robot (it has to see it, and come over), near where it is, side on to the camera.
			for (let k = 0; k < 24; k++) {
				const a = (k / 24) * Math.PI * 2;
				for (const d of [1.4, 1.8, 2.2]) {
					const x = r.x + Math.cos(a) * d;
					const z = r.z - Math.sin(a) * d;
					const face = headingOf(r.x - x, r.z - z) + Math.PI / 2;
					// (Room for the robot beside it, on the side it comes from at least.)
					let beside = 0;
					for (let j = 0; j < 12; j++) {
						const bx = x + Math.cos((j / 12) * Math.PI * 2) * 0.86;
						const bz = z + Math.sin((j / 12) * Math.PI * 2) * 0.86;
						if (this.robot.grid.open(bx, bz) && clear(bx, bz, this.robot.cfg.r + 0.04, this.solids) && !inWater(bx, bz, this.wx.pool)) beside++;
					}
					if (beside < 4) continue;
					tryAt(x, z, face, -Math.hypot(x - me.x, z - me.z) - 0.3 * Math.abs(d - 1.8));
				}
			}
		} else if (kind === 'curl') {
			// Lying along its feet, side on to it (nose on, by a wall or the firebox, there would be no room), before it
			// rather than behind, and nearest the camera.
			for (let k = 0; k < 24; k++) {
				const a = r.h + (k / 24) * Math.PI * 2;
				for (const d of [0.6, 0.66, 0.74]) {
					const x = r.x + Math.cos(a) * d;
					const z = r.z - Math.sin(a) * d;
					// (Room round it for the robot's hand, which comes down onto it from either side: by a crate's corner it would go in.)
					if (!clear(x, z, w.cfg.r + 0.18, this.solids)) continue;
					const score = 0.3 * Math.cos(a - r.h) + 0.2 * (Math.cos(a) * Math.SQRT1_2 - Math.sin(a) * Math.SQRT1_2) - 3 * (d - 0.6);
					tryAt(x, z, a + Math.PI / 2, score);
					tryAt(x, z, a - Math.PI / 2, score - 0.01);
				}
			}
		} else if (kind === 'comfort') {
			// Beside it, side on to the camera so that both are seen and its hand on the fox is not hidden. (Round the
			// middle of its body as it lies, which a curled fox has well off its feet's place.)
			const bs0 = this.fox.balls;
			const cx = bs0.length ? bs0.reduce((n, b) => n + b.p[0], 0) / bs0.length : fm.x;
			const cz = bs0.length ? bs0.reduce((n, b) => n + b.p[2], 0) / bs0.length : fm.z;
			for (let k = 0; k < 24; k++) {
				const a = (k / 24) * Math.PI * 2;
				for (const d of [0.7, 0.78, 0.86, 0.94, 1.02]) {
					const ux = Math.cos(a);
					const uz = Math.sin(a);
					const x = cx + ux * d;
					const z = cz + uz * d;
					// (Not where neither hand on it would show from the eye, `turned`.)
					const to = headingOf(-ux, -uz);
					if (handSide('comfort', to, 1.0) === null) continue;
					tryAt(x, z, to, -Math.abs((ux + uz) * Math.SQRT1_2 + 0.35) - 0.08 * Math.hypot(x - me.x, z - me.z) - 2 * (d - 0.7));
				}
			}
		} else if (kind === 'douse') {
			const b = this.blaze;
			for (let k = 0; k < 24; k++) {
				const a = (k / 24) * Math.PI * 2;
				for (const d of [0.6, 0.68, 0.78]) {
					const x = b.x + Math.cos(a) * d;
					const z = b.z + Math.sin(a) * d;
					// (Where the kettle's hand, its right, shows from the eye as it pours, `turned`.)
					if (!seenTurned('douse', headingOf(b.x - x, b.z - z))) continue;
					tryAt(x, z, headingOf(b.x - x, b.z - z) + 0.42, -Math.hypot(x - me.x, z - me.z) - 2 * (d - 0.6));
				}
			}
		} else {
			// Open ground well clear of anything that would catch (props, trees, the desk) and of standing water, a few
			// steps from the robot (it has to hurry), and the place behind it, where the tail lies, as clear.
			for (let k = 0; k < 16; k++) {
				const a = (k / 16) * Math.PI * 2;
				for (const d of [0.8, 1.3, 1.8]) {
					const x = me.x + Math.cos(a) * d;
					const z = me.z + Math.sin(a) * d;
					const face = headingOf(r.x - x, r.z - z) + 1.2;
					const bx = x - Math.cos(face) * 0.42;
					const bz = z + Math.sin(face) * 0.42;
					if (this.wallField.at(x, z) < 0.75 || this.wallField.at(bx, bz) < 0.7 || this.lowField.at(bx, bz) < 0.3 || inWater(bx, bz, 1)) continue;
					const far = Math.hypot(x - r.x, z - r.z);
					if (far < 1.7 || far > 3.6) continue;
					tryAt(x, z, face, 0.4 * (Math.cos(a) + Math.sin(a)) - 0.3 * d - 0.3 * Math.abs(far - 2.4));
				}
			}
		}
		return best;
	}

	/**
	 * How far the fox keeps from the robot while it walks to hold a crumb out or holds it (`Robot.palmAt`): out past
	 * the grey tit's flight distance at ease by `CRUMB.fox`, so the bird comes (it sits back and watches, `Fox.sitBy`,
	 * `besideRobot`); 0 at other times.
	 */
	palmKeep(): number {
		const s = this.robotSpell;
		return (s?.kind === 'palm' && this.time < s.end) || this.robot.spellComing === 'palm' ? birdFid(1, 0) + CRUMB.fox : 0;
	}
	/**
	 * A place beside the robot (or where it is going) for the fox to sit: on the camera's side when there is room; out
	 * at `palmKeep` while it feeds the tit.
	 */
	besideRobot(fox: Fox): Spot | null {
		const rm = this.robot.mover;
		const g = rm.path ? rm.path[rm.path.length - 1] : ([rm.x, rm.z] as P2);
		const keep = this.palmKeep();
		if (!keep && Math.hypot(g[0] - SPOTS.terminal.x, g[1] - SPOTS.terminal.z) < 0.2 && fox.open(SPOTS.beside)) return SPOTS.beside;
		let best: Spot | null = null;
		let bs = -Infinity;
		for (let k = 0; k < 12; k++) {
			const a = (k / 12) * Math.PI * 2;
			for (const d of keep ? [keep + 0.15, keep + 0.45] : [0.95, 1.2]) {
				const x = g[0] + Math.cos(a) * d;
				const z = g[1] + Math.sin(a) * d;
				if (!fox.grid.open(x, z) || !clear(x, z, FX.radius + 0.05, this.solids)) continue;
				// Toward the camera (+x, +z) is best: the fox is seen; near where the fox is now is next best.
				const score = 0.5 * (Math.cos(a) + Math.sin(a)) - 0.25 * Math.hypot(x - fox.mover.x, z - fox.mover.z) - (d - (keep ? keep + 0.15 : 0.95));
				if (score > bs) {
					bs = score;
					best = { x, z, face: headingOf(g[0] - x, g[1] - z) };
				}
			}
		}
		return best;
	}
	/**
	 * Where each waits out a shower: the best-sheltered stone it can walk to (water.ts `shelterAt`: under the
	 * machine, the catwalk, the trees' crowns), not in a hollow that fills, not where it would hide the fire's mirror
	 * image, the fox's a little apart from the robot's. Null where nothing gives shelter worth the walk. Found once,
	 * when first asked (the crowns are laid with the world).
	 */
	dryPlace(who: 'robot' | 'fox'): Spot | null {
		const roof = roofStands(this);
		if (!this.dry || this.dryRoof !== roof) {
			this.dryRoof = roof;
			const find = (w: Walker, r: number, h: number, face: number, by: Spot | null): Spot | null => {
				let best: Spot | null = null;
				let bs = 0.4;
				const from: P2 = [SPOTS.terminal.x, SPOTS.terminal.z];
				for (let z = -1; z <= 4.6; z += 0.1)
					for (let x = -6; x <= 3.4; x += 0.1) {
						// (A little for being near the middle of the pad: of two places as dry, the one that is seen.)
						// (And on the stone: past the pad's near edge the grass would hide them.)
						// The second of them keeps by the first.
						const score = shelterAt(x, h, z, roof) - 0.04 * Math.hypot(x + 0.6, z - 2.4) - 0.6 * Math.max(0, z - 3.45) - (by ? 0.2 * Math.hypot(x - by.x, z - by.z) : 0);
						if (score <= bs || !w.grid.open(x, z) || !clear(x, z, r + 0.06, this.solids)) continue;
						if (inWater(x, z, 1) || inWater(x + r, z, 1) || inWater(x - r, z, 1) || inWater(x, z + r, 1) || inWater(x, z - r, 1) || hidesFire(x, z, r, h)) continue;
						if (by && Math.hypot(x - by.x, z - by.z) < 0.85) continue;
						if (!w.grid.reachable(from, x, z, [], 0.08)) continue;
						bs = score;
						best = { x, z, face };
					}
				return best;
			};
			const robot = find(this.robot, RB.radius, 1.05, -Math.PI / 4 - 0.35, null);
			this.dry = { robot, fox: find(this.fox, FX.radius, 0.6, -Math.PI / 4 + 0.5, robot) };
		}
		return this.dry[who];
	}
	private dry: { robot: Spot | null; fox: Spot | null } | null = null;
	private dryRoof = false;
	/** A free place to nose about: anywhere open that is not too near the robot. */
	somewhere(w: Walker): P2 | null {
		for (let i = 0; i < 24; i++) {
			const x = -5.2 + this.r() * 7.6;
			const z = -0.4 + this.r() * 4.6;
			if (!w.grid.open(x, z)) continue;
			if (Math.hypot(x - this.robot.mover.x, z - this.robot.mover.z) < 1.1) continue;
			const d = Math.hypot(x - w.mover.x, z - w.mover.z);
			if (d < 1 || d > 5) continue;
			// (Open is not reachable: there are pockets among the crates, and the robot may stand in the one way through.)
			const p = w.plan(x, z, true);
			if (!p || pathLength(p) > 7) continue;
			return [x, z];
		}
		return null;
	}
	/**
	 * Where the fox can go to be out of the robot's way: the nearest place it can walk to (not through the robot)
	 * that is clear of the robot and of all that is left of the robot's way.
	 */
	aside(fox: Fox, rm: Mover): P2 | null {
		// (Far enough that, side on to the robot's way with its head turned to watch, its nose is clear of the barrel.)
		const need = FX.radius + RB.radius + 0.34;
		const way: P2[] = [[rm.x, rm.z]];
		for (let q = 0; q <= Math.min(rm.left, 6); q += 0.15) way.push(rm.pointAhead(q));
		way.push(rm.pointAhead(rm.left));
		const ok = (x: number, z: number) => {
			if (!clear(x, z, FX.radius + 0.03, this.solids)) return false;
			for (const w of way) if (Math.hypot(w[0] - x, w[1] - z) < need) return false;
			return true;
		};
		return fox.grid.refuge([fox.mover.x, fox.mover.z], fox.planDiscs(), ok, 7);
	}
	/**
	 * A bird that has just left its perch (birds.ts flies each off twice a day), and where it is: something to look up
	 * at. Null when both sit or are away.
	 */
	birdSight(): V3 | null {
		return birdLeaving(this.time, this.wx.wetAt);
	}
	/**
	 * The squirrel's step (squirrel.ts `Squirrel.step`): a visit asked for (`--scene squirrel@second`) is taken the
	 * step it is due, whatever the scenes are at (it is no scene: it comes and goes on its own).
	 */
	private stepSquirrel() {
		const due = this.asked.filter((a) => isSqAsk(a.name) && this.time >= a.at);
		if (due.length) this.asked = this.asked.filter((a) => !due.includes(a));
		for (const a of due) if (isSqAsk(a.name)) this.squirrel.ask(this.time, SQ_ASKS[a.name] ?? undefined);
		if (due.some((a) => a.name === 'chase')) this.chaseAsked = this.time;
		this.squirrel.step(this);
	}
	/**
	 * The birds on the ground this step (birds.ts `groundBirds`): what they do that is heard (`birdEvents`: a peck, a
	 * tug, a gulp, a hop, a scold, as `SimEvent`s of kind `bird`), and a flush when something comes too near: the fox
	 * within the bird's flight distance (`birdFid`, longer the more its head is up; shorter for a fox low and stalking,
	 * `Fox.seen`), or the robot walking within 0.9 m.
	 * The flushed bird flies to the safe perch farthest from it and scolds there (birds.ts). The fox's stalk (freezing
	 * while a head is up) is the fox's own; this only puts the bird up.
	 */
	private stepBirds() {
		const t = this.time;
		const wet = this.wx.wetAt;
		for (const e of birdEvents(t - DT, t, wet, this.birdMoves)) this.emit({ kind: 'bird', bird: e.bird, what: e.what, dur: e.dur, x: e.x, z: e.z, time: e.at, strength: 1 });
		const fox = this.fox.mover;
		const rob = this.robot.mover;
		for (const g of groundBirds(t, wet, this.birdMoves)) {
			if (Math.hypot(fox.x - g.x, fox.z - g.z) < birdFid(g.i, g.headUp) * this.fox.seen) this.moveBird(g.i, 'flush', { from: [fox.x, 0, fox.z] });
			else if (Math.hypot(rob.x - g.x, rob.z - g.z) < 0.9 && Math.abs(rob.v) > 0.05) this.moveBird(g.i, 'flush', { from: [rob.x, 0, rob.z] });
		}
	}
	/**
	 * The birds trust the robot (birds.ts `TRUST`): in a quiet spell (`robotStill`), held still a while, the fox asleep
	 * or beyond its stalk, now and then the robin comes to sit on its aerial's tip, or, its palm
	 * out (`palmOut`), the grey tit to the crumb, takes it and goes. Its feet are on the robot as drawn (hull.ts
	 * `Hull.perch`), and kept there each step as it sways: the move's `to` rides the bone it stands on. Put up
	 * (`flush`) if the robot moves or the fox comes near.
	 */
	private stepTrust() {
		const t = this.time;
		const rob = this.robot.mover;
		const fox = this.fox;
		const foxD = Math.hypot(fox.mover.x - rob.x, fox.mover.z - rob.z);
		if (this.spellAsked) this.trustAsked = true;
		const still = this.robotStill(t);
		const r = this.trust;
		if (r) {
			if (t >= r.until) this.trust = null;
			else if (!still || fox.stalking || (fox.awake && foxD < birdFid(r.i, 0) - TRUST.nearer)) {
				this.trust = null;
				this.trustNo = 'flushed';
				this.moveBird(r.i, 'flush', { from: still ? [fox.mover.x, 0, fox.mover.z] : [rob.x, 0, rob.z] });
			} else {
				r.move.to = xform(this.hullBones[r.bone], r.local);
				if (t >= r.taken) this.crumbTaken = this.robotSpell;
			}
			return;
		}
		const s = this.robotSpell;
		if (!s || !still || t < still.from + TRUST.settle) return;
		// (Its own draws, from the spell: the Sim's other chances stay as they were.)
		const u = (k: number) => {
			const x = Math.sin(s.from * 12.9898 + k * 78.233) * 43758.5453;
			return x - Math.floor(x);
		};
		// Whether a bird comes is settled once a spell; then it comes when it may (sat, the way clear), twice a second.
		if (s !== this.trustSpell) {
			this.trustSpell = s;
			this.trustNo = null;
			// (To the crumb whenever it may: it is held out only when the tit could come, `Robot.palmAt`.)
			this.trustGo = this.trustAsked || s.kind === 'palm' || u(0) <= TRUST.odds;
			this.trustAsked = false;
		}
		// (Nor while the robot's head turns to look at something: the aerial's tip, where it would stand, swings.)
		if (!this.trustGo || t < this.trustNext || (s.kind === 'still' && this.robot.gaze)) return;
		this.trustNext = t + TRUST_ASK;
		const no = (why: TrustNo) => void (this.trustNo = why);
		// Where it would stand, and facing which way: on the palm, a little out past the crumb and facing in to it; else
		// on the aerial's tip.
		const palm = s.kind === 'palm' ? this.palmOut(t) : null;
		const i: 0 | 1 = palm ? 1 : 0;
		if (fox.stalking || (fox.awake && foxD < birdFid(i, 0))) return no('fox');
		let bone: number;
		let at: V3 | null = null;
		let yaw: number;
		if (palm) {
			const v = this.palmVisit();
			if (!v) return no('perch');
			({ bone, at, yaw } = v);
		} else {
			// The aerial's tip, facing out from the robot's middle. Not the crown of its head: every place a robin could
			// stand there is within its wingspan of the aerial, and its wings, as drawn, sweep through it as it goes
			// (`robotVisitClear` refused nearly all). Not its wind-up key: that turns all the while it stands
			// (`Robot.key`) and would roll a bird off.
			bone = ABONE.robotAerial;
			at = this.hull.perch(bone)?.at ?? null;
			yaw = at ? Math.atan2(-(at[2] - rob.z), at[0] - rob.x) : 0;
		}
		if (!at) return no('perch');
		// (Its way keeps off the robot too, as it stands now: it is still.)
		const dur = robotVisitFlight(i, t, this.wx.wetAt, this.birdMoves, at, yaw, (p, room) => this.visitRoom(p, room, true));
		if (dur === null) return no('way');
		const left = still.to - t - dur - TRUST.margin;
		const stay = palm ? TRUST.pecks : Math.min(left, TRUST.sit[0] + (TRUST.sit[1] - TRUST.sit[0]) * u(2));
		if (palm ? left + TRUST.margin < PALM_AFTER : left < TRUST.sit[0]) return no('late');
		// (And as drawn, its wings too, near the robot: in, sat, and off again.)
		const move: BirdMove = { bird: i, at: t, kind: palm ? 'visit' : 'perch', to: at, yaw, stay, on: 'robot' };
		// (Put up from there, too: by the robot moving, from its middle, or by the fox, from any side.)
		const threats: V3[] = [[rob.x, 0, rob.z], ...[0, 1, 2, 3].map((k): V3 => [at[0] + 3 * Math.cos((k * Math.PI) / 2), 0, at[2] + 3 * Math.sin((k * Math.PI) / 2)])];
		if (!robotVisitClear(i, this.wx.wetAt, this.birdMoves, move, threats, (p, r) => this.hull.room(WHO_HULL.robot, p[0], p[1], p[2], r))) return no('wings');
		this.trustNo = null;
		this.moveBird(i, palm ? 'visit' : 'perch', { to: at, yaw, stay, on: 'robot' });
		this.trustGo = false;
		// (The bone's frame, rigid: `at` in it, to carry it as the bone moves.)
		const m = this.hullBones[bone];
		const dx = sub(at, [m[12], m[13], m[14]]);
		const local: V3 = [0, 4, 8].map((k) => m[k] * dx[0] + m[k + 1] * dx[1] + m[k + 2] * dx[2]) as V3;
		// (A visit's pecks start 0.25 s after it lands and it is off 0.3 s after the last; it has the crumb in the last.)
		const down = t + dur;
		this.trust = { i, move: this.birdMoves[this.birdMoves.length - 1], bone, local, until: palm ? down + 0.25 + stay : down + stay, taken: palm ? down + 0.25 + 0.8 * stay : Infinity };
	}
	/** Whether a bird is on its way to the robot's aerial, or on it (`stepTrust`): the robot keeps its head still. */
	birdOnHead(): boolean {
		return !!this.trust && this.trust.bone === ABONE.robotAerial;
	}
	/** Asks a bird to move now (birds.ts plays it; a bird in the air ignores it): `flush` from `from`, `hop` or `flutter` (to `to`). */
	moveBird(bird: number, kind: BirdMove['kind'], o: Pick<BirdMove, 'from' | 'to' | 'yaw' | 'stay' | 'on'> = {}) {
		this.birdMoves = this.birdMoves.filter((m) => m.at > this.time - MOVES_S);
		this.birdMoves.push({ bird, at: this.time, kind, ...o });
	}
	/** Where bird `i`'s head is now (birds.ts `birdEye`, with what the walkers asked of it): what the fox looks up at. */
	birdHead(i: 0 | 1): V3 {
		return birdEye(i, this.time, this.wx.wetAt, this.birdMoves);
	}
	/**
	 * How many seconds more bird `i` sits where it is (birds.ts: its daily trips, and the walkers' moves): 0 in the air,
	 * and 0 off its own perch (scared off to somewhere safe).
	 */
	birdSitsFor(i: 0 | 1): number {
		const t = this.time;
		if (Math.hypot(...sub(birdPose(i, t, this.wx.wetAt, this.birdMoves).at, PLACES.perches[i].at)) > 0.3) return 0;
		let next = Infinity;
		for (const l of birdLegs(i, t + 30, this.wx.wetAt, this.birdMoves)) {
			if (l.t0 <= t && t < l.t0 + l.dur) return 0;
			if (l.t0 > t) next = Math.min(next, l.t0);
		}
		return next - t;
	}
	/** A bird vignette asked for at a second (`askedScenes` `bird@second`): the fox goes after a bird at home at the first moment it may, whatever the dice say. */
	birdAsked = Infinity;
	/** A chase asked for (`chase@second`, squirrel.ts `SQ_ASKS`: the squirrel comes then): the fox goes after it at its first chance. */
	chaseAsked = Infinity;
	/** A stalk asked for (`askedScenes` `stalk@second`): the fox goes after the first bird on the ground from then on. */
	stalkAsked = Infinity;
	/** The robot's quiet spell under way (`Robot.spellPart`), or null. */
	robotSpell: RobotSpell | null = null;
	/** A quiet spell asked for (`askedScenes` `still@second`, `palm@second`): begun at the first moment it may. */
	spellAsked: { kind: 'still' | 'palm'; at: number } | null = null;
	/**
	 * A bird on the robot or on its way to it (`stepTrust`): which, its move (whose `to` is kept on the robot as it
	 * sways: `local` in the frame of `bone`), when it leaves of itself, and (the grey tit) when it has the crumb.
	 */
	private trust: { i: 0 | 1; move: BirdMove; bone: number; local: V3; until: number; taken: number } | null = null;
	/**
	 * The quiet spell a bird was last thought of for, whether the next one was asked for, whether one is to come in this
	 * one (once it has, not again), and when next to see if it may.
	 */
	private trustSpell: RobotSpell | null = null;
	private trustAsked = false;
	private trustGo = false;
	private trustNext = 0;
	/** Why the bird last asked (`stepTrust`, twice a second in a spell it may come to) did not come then, or was put up; null till then in a spell, and once it came. */
	trustNo: TrustNo | null = null;
	/**
	 * What stands, as drawn (flow.ts `airSolids`, and the machine's parts, world.ts `ivySolids`): a bird's flight to the
	 * robot keeps clear of it (`stepTrust`).
	 */
	private trustAir: { air: Solid[]; machine: Collider[] } | null = null;
	/**
	 * Whether a ball of radius `room` at `p` keeps off what stands (the air's solids, the machine) and, if `robot`,
	 * off the robot as it stands now: the test a bird's way to the robot keeps to (birds.ts `robotVisitFlight`).
	 */
	visitRoom(p: V3, room: number, robot: boolean): boolean {
		this.trustAir ??= { air: airSolids(), machine: ivySolids() };
		const { air, machine } = this.trustAir;
		return air.every((q) => solidDist3(q, p) > room) && machine.every((q) => colliderDist(q, p[0], p[1], p[2]) > room) && (!robot || this.hull.room(WHO_HULL.robot, p[0], p[1], p[2], room) > 0);
	}
	/** Where a bird's feet stand on bone `bone` of the robot at (x, z): the top of its mesh under its toes, as drawn. */
	private trustTop(bone: number, x: number, z: number): V3 | null {
		const p = this.hull.perch(bone, x, z, TRUST.toes);
		return p ? [x, p.at[1], z] : null;
	}
	/**
	 * Where the grey tit would stand on the palm held out now, and facing which way: a little out past the crumb, facing
	 * in to it (`Hull.perch`, the top of the hand as drawn); null till it is out. (`stepTrust`, `palmTitBy`.)
	 */
	palmVisit(): { bone: number; at: V3; yaw: number } | null {
		const c = this.robotSpell?.kind === 'palm' ? this.robotSpell.perch?.at : null;
		if (!c) return null;
		const rob = this.robot.mover;
		const d = Math.hypot(c[0] - rob.x, c[2] - rob.z) || 1;
		const out: V3 = [(c[0] - rob.x) / d, 0, (c[2] - rob.z) / d];
		const bone = this.robot.leadR ? ABONE.robotForeR : ABONE.robotForeL;
		const at = this.trustTop(bone, c[0] + TRUST.foot * out[0], c[2] + TRUST.foot * out[2]);
		return at ? { bone, at, yaw: Math.atan2(out[2], -out[0]) } : null;
	}
	/**
	 * Till when the palm out now must be held for the grey tit to come to it (`stepTrust`'s tests of its way and time,
	 * on the perch as it is: the robot holds still), from the first half second its way down is clear, ending by `last`
	 * at most; null if none is. (`Robot.spellPart`: the plan, `Robot.palmAt`, was made from where the palm would be.)
	 */
	palmTitBy(last: number): number | null {
		const v = this.palmVisit();
		if (!v) return null;
		for (let t = this.time; t + PALM_AFTER <= last; t += TRUST_ASK / 2) {
			const fl = robotVisitFlight(1, t, this.wx.wetAt, this.birdMoves, v.at, v.yaw, (p, room) => this.visitRoom(p, room, true));
			// (Asked for a half second later at worst, `TRUST_ASK`.)
			const by = t + TRUST_ASK + (fl ?? 0) + PALM_AFTER;
			if (fl !== null && by <= last) return by;
		}
		return null;
	}
	/** The spell whose crumb the grey tit has taken (`stepTrust`): the palm is empty after (`Robot.placeCrumb`). */
	crumbTaken: RobotSpell | null = null;
	/**
	 * Whether the robot holds still at second `t` (now, or later in the spell under way): from when it has settled to
	 * when it starts to move again, as planned when the spell began; cut short (`to` now) if it is called off. For the
	 * birds: one may come near it then.
	 */
	robotStill(t = this.time): { from: number; to: number } | null {
		const s = this.robotSpell;
		return s && t >= s.from && t < s.to ? { from: s.from, to: s.to } : null;
	}
	/**
	 * Whether its palm is out and still at second `t` with a crumb on it (`CRUMB`), as `robotStill`, and where a bird
	 * would stand on it: `perch`, the top of the hand as drawn (hull.ts `Hull.perch`) this step (null till it is out).
	 */
	palmOut(t = this.time): { from: number; to: number; perch: { at: V3; up: V3 } | null } | null {
		const s = this.robotSpell;
		return s && s.kind === 'palm' && t >= s.from && t < s.to ? { from: s.from, to: s.to, perch: s.perch } : null;
	}
	/** Until when the robot keeps still for the fox at a bird (`Fox.birdPart`, `Robot.watchBird`) and no scene starts. */
	birdHold = -1;
	/** When a bird was last stirred by the fox (`stirBird`): the robot's head comes round to it. */
	birdStirAt = -1;
	/**
	 * The fox up on its hind legs at bird `i` (from `fox`, where it stands): unbothered, the bird hops a little along
	 * its perch away from it, or (four times in ten) flutters up off it and settles there (birds.ts `BirdMove`), told
	 * (`SimEvent` kind `bird`); some seconds later, before its own next flight, it hops back home.
	 */
	stirBird(i: 0 | 1, fox: V3) {
		const kind: BirdStir = this.r() < 0.4 ? 'flutter' : 'hop';
		const home = PLACES.perches[i].at;
		// (A hand's breadth along: on the wire about 13 cm, its own sag's height; on the rail as far.)
		const along: V3[] = i === 0 ? [add(wireAt(6.5 / 16), [0, 0.012, 0]), add(wireAt(7.5 / 16), [0, 0.012, 0])] : [add(home, [-0.13, 0, 0]), add(home, [0.13, 0, 0])];
		const off = (p: V3) => Math.hypot(p[0] - fox[0], p[2] - fox[2]);
		const to = off(along[0]) > off(along[1]) ? along[0] : along[1];
		const sits = this.birdSitsFor(i);
		this.moveBird(i, kind, { to });
		this.birdStirAt = this.time;
		const back = Math.min(8 + 4 * this.r(), sits - 1.5);
		if (back > 2) this.birdMoves.push({ bird: i, at: this.time + back, kind: 'hop', to: home });
		// (`dur`: birds.ts's hop and flutter.)
		this.emit({ kind: 'bird', bird: i, what: kind, dur: kind === 'flutter' ? 1 : 0.28, x: home[0], z: home[2], time: this.time, strength: 1 });
	}
	/**
	 * Where the fox stands to rear up at bird `i`: on open ground out from under its perch, as near as its head can
	 * still tip back to see it (about a radian up: right under, it could not), its whole length and the room ahead of
	 * it clear, a way off the robot, toward the eye and near where it is. Null where there is none.
	 */
	birdSpot(i: 0 | 1, fox: Fox): Spot | null {
		const p = PLACES.perches[i].at;
		const fm = fox.mover;
		const rm = this.robot.mover;
		let best: Spot | null = null;
		let bs = -Infinity;
		const near = Math.max(0.9, (p[1] - 0.8) / 1.5);
		for (const d of [0.8, 1.1, 1.4, 1.7, 2, 2.3])
			for (let k = 0; k < 16; k++) {
				const a = (k / 16) * Math.PI * 2;
				const x = p[0] + Math.cos(a) * d;
				const z = p[2] - Math.sin(a) * d;
				const face = headingOf(p[0] - x, p[2] - z);
				const score = -Math.abs(d - near) + (0.25 * (x + z)) / Math.SQRT2 - 0.1 * Math.hypot(x - fm.x, z - fm.z);
				if (score <= bs || !fox.grid.open(x, z) || !clear(x, z, fox.cfg.r + 0.04, this.solids) || inWater(x, z, this.wx.pool)) continue;
				if (Math.hypot(x - rm.x, z - rm.z) < 0.7 || foxRoom(x, z, face, this.solids, [], []) < 0.12) continue;
				if (!fox.grid.path([fm.x, fm.z], [x, z], fox.planDiscs())) continue;
				bs = score;
				best = { x, z, face };
			}
		return best;
	}
	/** Something for an idle head to turn to. */
	randomSight(m: Mover): V3 {
		const a = this.r() * Math.PI * 2;
		return [m.x + Math.cos(a) * 3, 0.3 + this.r() * 1.2, m.z + Math.sin(a) * 3];
	}

	step(input: SimInput) {
		this.tick++;
		this.time = this.tick * DT;
		this.d = ((this.time % DAY) + DAY) % DAY;
		this.night = smooth(27, 36, this.d) * (1 - smooth(54, 63, this.d));
		const st = this.story;
		// ---- the weather ----
		const wx = input.weather ?? CLEAR;
		this.wx = wx;
		// Under heavy cloud the lamps come on as at dusk: on above one cover, off below a lower one, so they do not flicker.
		if (wx.cloud > 0.66) this.dim = true;
		else if (wx.cloud < 0.5) this.dim = false;
		this.gloom = ease(this.gloom, this.dim ? 1 : 0, DT, 0.5);
		this.rainy += (clamp(wx.rain * 2.5) - this.rainy) * (1 - Math.exp(-DT / 0.8));
		// How hard it blows on them just now: the usual breeze stirs an ear, a storm lays them flat.
		this.gust = clamp((wx.wind - 0.55) * 0.5) * (0.72 + 0.2 * Math.sin(this.time * 0.9) + 0.14 * Math.sin(this.time * 2.3 + 1));
		if (wx.flash > 0.5 && !this.flashed) this.flashAt = this.time;
		this.flashed = wx.flash > 0.5;
		// The splice fizzing: the robot, awake and free, looks over at it (it hears it under reduced motion too).
		if (wx.fizz && wx.fizz.at !== this.fizzSeen && wx.sinceFizz < 0.5) {
			this.fizzSeen = wx.fizz.at;
			if (wx.fizz.glow > 0) this.fizzAt = this.time - wx.sinceFizz;
			if (this.robot.awake && st.phase === 'none') this.robot.look([PLACES.splice[0], PLACES.splice[1] + 0.1, PLACES.splice[2]], 1.4);
		}
		if (!this.raining && wx.rain > 0.22) {
			this.raining = true;
			// The robot looks up at the first drops; the fox is off to the dry at once.
			if (st.phase === 'none') {
				if (this.robot.awake && !this.isNight) this.robot.interrupt(this.robot.rainStart());
				this.fox.interrupt();
			}
		} else if (this.raining && wx.rain < 0.06) this.raining = false;
		// A storm: hard rain and a gale (it goes dark but for the fire, the lamp, the terminal and the fox's tail).
		if (!this.storm && wx.rain > 0.85 && wx.wind > 1.4) this.storm = true;
		else if (this.storm && (wx.rain < 0.55 || wx.wind < 1.1)) {
			this.storm = false;
			this.stormAsked = false;
		}
		if (this.storm) {
			// A lit fire is kept in while it lasts. An unlit one is a reason to light it: the story starts, once.
			const burnt = this.time - this.caught;
			if (burnt > BURNS - 2 && burnt < BURNS + 14) this.caught = this.time - (BURNS - 2);
			if (!this.fireLit && !this.stormAsked && st.phase === 'none' && this.time - st.ended > 6) {
				this.stormAsked = true;
				this.startStory(false);
			}
		}
		// The fire is lit in a storm: both leave what they were at and go to it (the story's own parts are let finish).
		const gather = this.storm && this.fireLit;
		if (gather && !this.gathering && st.phase === 'none') {
			this.robot.interrupt();
			this.fox.interrupt();
		}
		this.gathering = gather;
		// ---- what was pressed ----
		// (A press is acted on once the clock has reached it: a simulation run again from the start meets it at its time.)
		if (input.pressed !== this.seen.pressed && this.time >= input.pressed) {
			this.seen.pressed = input.pressed;
			if (input.pressed > this.time - 4 && this.canStart) this.startStory(false);
		}
		if (input.copied !== undefined && input.copied !== this.seen.copied && this.time >= input.copied) {
			this.seen.copied = input.copied;
			if (input.copied > this.time - 4) {
				// The line was copied: the robot types it and the fire is lit, as by a press on the terminal. With a
				// story under way or the fire burning, the fire flickers up and the robot nods toward the reader.
				if (this.canStart && !this.fireLit) this.startStory(false);
				else {
					this.stoked = this.time;
					if (this.robot.awake && this.robot.calm && st.phase !== 'gather') this.robot.interrupt(this.robot.ack());
				}
			}
		}
		if (input.poked[0] !== this.seen.poked[0] && this.time >= input.poked[0]) {
			this.seen.poked[0] = input.poked[0];
			if (input.poked[0] > this.time - 4 && st.phase !== 'run') {
				if (this.scene.name && this.fox.inScene) this.scene.poked[0] = this.time;
				else this.fox.interrupt(this.fox.poked());
			}
		}
		if (input.poked[1] !== this.seen.poked[1] && this.time >= input.poked[1]) {
			this.seen.poked[1] = input.poked[1];
			if (input.poked[1] > this.time - 4 && st.phase !== 'run') {
				if (this.scene.name && this.robot.inScene) this.scene.poked[1] = this.time;
				else this.robot.interrupt(this.robot.poked());
			}
		}
		if (input.sent && input.sent[2] !== this.seen.sent && this.time >= input.sent[2]) {
			this.seen.sent = input.sent[2];
			if (input.sent[2] > this.time - 4 && st.phase === 'none' && this.fox.awake && !this.raining) this.fox.interrupt(this.fox.investigate(input.sent[0], input.sent[1]));
		}
		// ---- the fire story ----
		const day = Math.floor(this.time / DAY);
		if (st.phase === 'none' && this.d >= GATHER_AT && this.d < STORY_AT + 1 && this.duskDay !== day && !this.thornHolds) {
			this.duskDay = day;
			if (this.time - st.ended > 12) this.startStory(true);
		}
		if (st.phase === 'gather') {
			st.waited += DT;
			if (this.robot.ready && this.fox.ready && (!st.dusk || this.d >= STORY_AT)) {
				st.phase = 'run';
				st.s = 0;
			} else if (st.waited > 45) {
				// They could not both get there: let it go this time.
				st.phase = 'none';
				st.ended = this.time;
				st.robotDone = true;
				st.foxDone = true;
				this.robot.ready = false;
				this.fox.ready = false;
			}
		} else if (st.phase === 'run') {
			st.s += DT;
			// The tail touches the terminal: the gas opens and the igniter ticks until the spark reaches the firebox.
			if (st.s >= S.touch && st.s - DT < S.touch) {
				const l = igniter(this.lightR, S.catch - S.touch);
				this.lighting = { ...l, at: this.time };
				this.emit({ kind: 'igniter', ...l, x: PLACES.door[0], z: PLACES.door[2], time: this.time, strength: 1 });
			}
			if (st.s >= S.catch && st.s - DT < S.catch) this.caught = this.time;
			if (st.s >= S.end) {
				st.phase = 'none';
				st.s = -1;
				st.ended = this.time;
				st.robotDone = true;
				st.foxDone = true;
				this.robot.ready = false;
				this.fox.ready = false;
			}
		}
		// ---- the pointer: followed late, and only when it is near and there ----
		const k = 1 - Math.exp(-DT / 0.3);
		const on = input.push > 0.12 && input.pointer[1] > -10 ? 1 : 0;
		if (on) for (let i = 0; i < 3; i++) this.pointer[i] += (input.pointer[i] - this.pointer[i]) * k;
		this.attend += (on - this.attend) * (1 - Math.exp(-DT / (on ? 0.5 : 0.9)));
		// ---- the butterfly: loops about its patch; flies up and off when pounced at ----
		const f = this.fly;
		const t = this.time * 0.5;
		f.flee = Math.max(0, f.flee - DT);
		const up = f.flee > 0 ? 1 : 0;
		const tx = 0.75 + 0.95 * Math.sin(t * 1.3) + 0.3 * Math.sin(t * 3.1) + 0.8 * up;
		const ty = 0.42 + 0.2 * Math.sin(t * 2.3) + 0.08 * Math.sin(this.time * 5) + 0.95 * up;
		const tz = 3.95 + 0.55 * Math.cos(t * 0.9) + 0.2 * Math.cos(t * 2.7) + 0.5 * up;
		const pull = f.flee > 0 ? 9 : 4;
		f.vx += ((tx - f.x) * pull - f.vx * 3) * DT;
		f.vy += ((ty - f.y) * pull - f.vy * 3) * DT;
		f.vz += ((tz - f.z) * pull - f.vz * 3) * DT;
		f.x += f.vx * DT;
		f.y += f.vy * DT;
		f.z += f.vz * DT;
		// It turns to face the way it flies, quickly when it flies fast, and holds its heading when it hovers.
		const speed = Math.hypot(f.vx, f.vz);
		if (speed > 0.02) {
			const turn = Math.atan2(Math.sin(Math.atan2(f.vz, f.vx) - f.heading), Math.cos(Math.atan2(f.vz, f.vx) - f.heading));
			f.heading += turn * Math.min(1, DT * 12 * Math.min(1, speed / 0.3));
		}
		// ---- the moth: dithers low over its clover; up and away from a pounce, and back down to it after ----
		const o = this.moth;
		const c = FINDS.clover;
		const tm = this.time * 0.7;
		o.flee = Math.max(0, o.flee - DT);
		const away = o.flee > 0 ? 1 : 0;
		const mx = c.x + 0.28 * Math.sin(tm * 1.7) + 0.12 * Math.sin(tm * 4.3) - 0.9 * away;
		const my = 0.26 + 0.09 * Math.sin(tm * 2.9) + 0.05 * Math.sin(this.time * 7) + 1.2 * away;
		const mz = c.z + 0.22 * Math.cos(tm * 1.3) + 0.1 * Math.sin(tm * 3.7) - 0.7 * away;
		const mp = away ? 7 : 3;
		o.vx += ((mx - o.x) * mp - o.vx * 2.5) * DT;
		o.vy += ((my - o.y) * mp - o.vy * 2.5) * DT;
		o.vz += ((mz - o.z) * mp - o.vz * 2.5) * DT;
		o.x += o.vx * DT;
		o.y += o.vy * DT;
		o.z += o.vz * DT;
		const ms = Math.hypot(o.vx, o.vz);
		if (ms > 0.02) o.heading += Math.atan2(Math.sin(Math.atan2(o.vz, o.vx) - o.heading), Math.cos(Math.atan2(o.vz, o.vx) - o.heading)) * Math.min(1, DT * 12 * Math.min(1, ms / 0.3));
		this.lid = Math.max(0, this.lid - DT * 4);
		this.kick = Math.max(0, this.kick - DT * 6);
		this.stepVisitor();
		this.stepBirds();
		this.stepSquirrel();
		worksStep(this);
		// ---- the scenes ----
		this.direct();
		this.thornTick();
		// ---- the two of them: the robot first, the fox gives way ----
		this.robot.update(DT);
		if (!this.plant.hull) {
			robotBones(this.robot.pose, this.hullBones);
			this.hull.pose(this.hullBones, [WHO_HULL.robot]);
			// (Its shoes and legs as drawn, for the fox to keep its head and tail out of.)
			const sb: number[] = [];
			for (const b of [ABONE.robotFootL, ABONE.robotFootR, ABONE.robotArmL, ABONE.robotArmR]) boneBalls(b, this.hullBones[b], sb);
			this.robot.shoes = Array.from({ length: sb.length / 4 }, (_, k): Ball => ({ p: [sb[4 * k], sb[4 * k + 1], sb[4 * k + 2]], r: sb[4 * k + 3] }));
		}
		this.fox.update(DT);
		if (!this.plant.hull) {
			foxBones(this.fox.pose, this.hullBones);
			this.hull.pose(this.hullBones, [WHO_HULL.fox]);
			// (The birds on the robot, after it is posed: they stand on it as it is drawn this step.)
			this.stepTrust();
		}
	}
}

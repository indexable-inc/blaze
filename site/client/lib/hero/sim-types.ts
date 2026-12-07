/**
 * Shared simulation constants, types, named spots, opening state, and pure geometric helpers for "First fire".
 * Leaf module of the behaviour DAG: imports only world/rig/body/nav/place/math primitives, zero actor or Sim classes.
 */
import { Math } from './dmath';
import { placeOf } from './gait';
import { type M4, type Rng, type V3, chain, clamp, lerp3, rotY, smooth, translate, xform } from './math';
import { Field, type P2, clear, headingOf, solidDist, turnTo } from './nav';
import { FX, POLE, RB, type Reach, armPlaces, elbowAt } from './rig';
import type { Weather } from './sky';
import { THORN } from './foxacts';
import type { SqSound } from './squirrel';
import { WORKS_ACTS } from './projects';
import { PITCH, inFrame } from './frames';
import { ARM_BALLS, BARREL_R, barrelDist } from './body';
import { hidesFire } from './place';
import { DESK_YAW, FINDS, FLOOR, FOX, type FindName, M, PLACES, POOLS, ROBOT, SOLIDS, STOVE, type Level, type Solid, drawnGroundAt, groundAt, grows, heightAt, onDesk, pathAt, slabAt, topAt } from './world';

export const DT = 1 / 60;
/** The fire story's beats, in seconds of its own clock. */
/** How long the firebox burns low once it has caught, seconds, before it starts to die down (story.ts draws it). */
export const BURNS = 24;
export const S = { key: 1.5, stand: 1.7, touch: 2.75, catch: 4.4, run: 4.9, cheer: 5.7, work: 9.6, settle: 12.4, end: 16 } as const;
/** The second of the day the story starts by itself: dusk. And when the two set out for their marks. */
export const STORY_AT = 31;
export const GATHER_AT = 20.5;
export const DAWN = 58.5;
export const NIGHT_FROM = 40;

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
export const FOX_ACTS: ReadonlySet<string> = new Set<FoxAct>(['yawn', 'shake', 'shiver', 'sniff', 'alert', 'happy', 'sleepyLook', 'pawLift', 'dig', 'sneeze', 'excited', 'growl', 'bark', 'snap', 'huff']);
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

/** How far off the fox's parts a hand laid on it (`Sim.touch`) is solved: the fur's tips, where a lean of the fox's in the next step meets it and does not go in. */
export const HAND_ON = 0.012;
/** The robot's acts that put a hand on the fox, and the fox's parts (body.ts `foxParts` names) each rests on. */
export const ON_FOX: Record<string, readonly string[]> = { pet: ['head', 'muzzle', 'neck'], pat: ['head', 'muzzle', 'neck'], comfort: ['neck', 'chest', 'belly'], goodnight: ['neck', 'chest', 'belly', 'hips'] };
/** The robot's acts with the fox's paw in a hand (the thorn): the leading hand is the one that holds it, chosen with `Robot.leadFox`. */
export const THORN_HANDS: readonly string[] = ['pawTake', 'thornPull', 'bandageWrap', 'pawLet'];
/** Their indices in `Fox.balls` (head, muzzle, nose, neck, chest, belly, hips). */
export const FOX_BALL = ['head', 'muzzle', 'nose', 'neck', 'chest', 'belly', 'hips'];
/**
 * The thorn (scene `thorn`), by its own dice (`Sim.thornR`): first due somewhere in a visit's fifth to seventh minute
 * (`THORN_FIRST`, seconds), so most visitors may see it, coming the first dry morning from then that has room for it;
 * after it, not again for an hour or more (`THORN_AGAIN`). Only where the grass is long (plants.ts `lush`).
 */
export const THORN_FIRST: readonly [number, number] = [240, 420];
export const THORN_AGAIN: readonly [number, number] = [3600, 5400];
export const THORN_LUSH = 0.45;
/** How far off the robot the thorn's long grass is looked for (`Sim.thornGrass`): these first, then those. */
export const THORN_RINGS: readonly (readonly number[])[] = [[1.4, 1.7, 2.0, 2.4], [2.8, 3.2, 3.6, 4.0, 4.5]];
/**
 * Where the fox limps to out of the long grass to sit and lick the pad (`Sim.thornLick`): this far on from where it
 * stepped on the thorn, toward the robot or round to either side of that, on bare ground, with at most `THORN_OUT[0]`
 * of the way still in the grass, so that its three legs and the paw held up are seen.
 */
export const THORN_OUT: readonly number[] = [0.7, 0.9, 1.2, 1.5, 1.8, 2.1, 2.4];
/** How much longer than straight the fox's limp out of the grass may be (round a thing, `Sim.thornLick`). */
export const THORN_ROUND = 0.8;
/** How much of the fox's limp out of the grass, at its end, is seen from the eye (`Sim.thornLick`): with the limp over to the robot after (on the bare ground by it), what shows the three legs. */
export const THORN_LIMP_SEEN = 0.6;
/**
 * Bare ground at (x, z): nothing grows within `r` of it (the slabs, the mud, round the things nothing grows by) or it
 * is the worn middle of the path (world.ts `pathAt`, where the grass is mostly trodden out), so legs there are seen.
 */
export function bareAt(x: number, z: number, r = 0.25): boolean {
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
export const THORN_SEEN = 0.7;
export function seenAt(x: number, z: number, solids: readonly Solid[], r = 0.3): boolean {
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
export const THORN_PAW: readonly [number, number] = [0.45, 0.44];
/**
 * The two heads as the thorn's acts have them while the paw is held, as `Sim.thornSeen` takes them. The robot's bowed
 * head: how far on toward the fox from where it stands, and how high, a ball the size of its barrel (rig.ts `RB`).
 * The fox's: how far on toward the robot from where it sits, how far off its line, to the side away from the eye,
 * how high, and its size. The robot's barrel's balls' heights, which the held paw is seen past. (Measured from their
 * hull.ts balls through thornPull and bandageWrap, the two side on to the eye.)
 */
export const THORN_HEADS = { robot: { on: 0.41, up: 1.03 }, fox: { on: 0.23, aside: 0.13, up: 0.67, r: 0.12 }, barrel: [0.39, 0.53] } as const;
/**
 * How far apart the two heads are to be as the eye sees them, at least, where the robot's is the nearer the eye
 * (`Sim.thornSeen`): so its head does not cover the fox's face. (Bowed to the paw its head is a hand's width from the
 * fox's, so side on to the eye they are only 5 cm apart on the picture: the robot stands a little beyond the fox as the
 * eye sees it, the fox's face drawn over the edge of its head. Further beyond, the fox is turned from the eye and its
 * own head hides the paw.)
 */
export const THORN_HEADS_APART = 0.04;
/**
 * How far the sat fox may be turned toward the eye from side on, and away from it, at most, as the cosine of its
 * turn (`Sim.thornSeen`). Turned to the eye, the robot across from it stands between it and the eye; turned away, its
 * face is turned away.
 */
export const THORN_TURNED = { to: 0.15, away: 0.35 } as const;
/**
 * The ground behind the sat fox as the eye sees it, which the thorn's stand would have open (`Sim.thornOpen`): this far
 * beyond it, all its height over the slope of the eye's look (a solid nearer is drawn behind its head), and this far
 * to either side; and how much a spot's share of that open counts for in `Sim.thornAsk`'s choice, against its other
 * terms (0.3 a metre further to walk). A preference, not a test: the bare ground where a sat fox and its paw are seen is
 * before the works, and open that far behind almost nowhere in either frame.
 */
export const THORN_OPEN_BEHIND = 1.2;
export const THORN_OPEN_SIDE = 0.5;
export const THORN_OPEN_WEIGHT = 0.6;
/** How far in from the edges of both frames, and from where the page's words lie, the thorn's two are drawn at least (frames.ts `inFrame`, `Sim.thornSeen`). */
export const THORN_FRAMED = 0.6;
/** How far off the eye's view along the ground the line between the two bodies of a close scene is at least (`sideOn`). */
export const SIDE_ON = Math.PI / 3;
/** A body as `sideOn` takes it: a post `r` round and `h` tall at (x, z). */
export type Post = { x: number; z: number; r: number; h: number };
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
export function sideOn(a: Post, b: Post, from: number, to: number, y: number, solids: readonly Solid[]): boolean {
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
export const THORN_WORK: readonly [number, number] = [0.31, 0.61];
export const THORN_SIDE = 0.14;
export const THORN_REACH = 0.6;
/** A hand's way in to the paw, in the frame of a right hand (mirrored for the left): first out at its side and up, then in front at the paw's height. */
export const THORN_WAY: readonly [V3, V3] = [[0.12, 0.66, 0.58], [0.3, 0.64, 0.34]];
/** How deep it bows at most, and how far it sinks on its feet to the paw (less where the bow then wants more: `THORN_RIM`). */
export const THORN_BOW = 0.74;
export const THORN_SQUAT = 1;
/**
 * How far it may bow on its seat: its barrel's bottom rim comes down `THORN_RIM` times the bow's sine, and stays
 * `THORN_CLEAR` over the ground. (Fitted to the barrel's mesh, hull.ts `meshGround`, with 2 cm to spare at every
 * crouch.) Crouched right down it may bow only a little; so where the paw needs a deep bow it crouches less.
 */
export const THORN_RIM = 0.2535;
export const THORN_CLEAR = 0.005;
/** The holding hand's middle from the paw's line: the forearm's half thickness and the leg's (hull.ts), and a finger's breadth of fur. */
export const THORN_GRIP = 0.112;
/** How far round under the leg the holding hand is, off square to its side (radians): it cradles it from below, so the paw is seen over it. */
export const THORN_UNDER = 0.3;
/**
 * Where on the sore lower foreleg the holding hand may take it: down its bone (actors.ts: the sock, over the paw at
 * the leg's foot), nearest the paw first (`Robot.thornHold`). Nearer the paw than these, the hand would be on the pad
 * the other works at; and the paw is held out over its barrel's shoulder (`THORN_WORK`), so a hand there is in it.
 */
export const THORN_LEG: readonly number[] = [-0.12, -0.11, -0.1, -0.09, -0.08, -0.07, -0.06];
/** How far it steps in toward the paw at most, its arm short of the leg from where it stands (`Robot.thornHold`); and how short its arm must be for that (its sway and roll as it works move the leg about this much in its frame). */
export const THORN_IN = 0.15;
/** How far in toward its barrel's middle `Sim.fault('reach')` asks for its right hand (metres). */
export const PLANT_REACH = 0.1;
export const THORN_SHORT = 0.02;
/**
 * How far out to its own side the holding hand may be set off the leg, nearest first, where its arm has no room at
 * the leg itself (`Robot.thornHold`): a near-straight arm to the leg grazes its barrel's shoulder, and an arm solved
 * into that is swung round out of it or left hanging. Out to its side swings the arm's line off the barrel.
 */
export const THORN_OFF: readonly number[] = [0, 0.01, 0.02, 0.03];
/** How far round the fox turns its head from the paw while it is seen to (radians, its head's yaw, to its side away from the eye). */
export const THORN_AWAY = 1.75;
/** The pad's middle in the sore leg's lower bone (hull.ts: the paw's capsule); the thorn stands out of it along the bone. */
export const THORN_PAD: V3 = [0.015, -0.149, 0];
/** How long past its time the fire story's gathering waits for a thorn being seen to (`Sim.thornHolds`): the whole of a morning and this long into the dusk, for the fox to limp out of the grass, be seen to and thank the robot. (Under `STORY_AT + 1 - GATHER_AT`, past which the gathering is not begun that day.) */
export const THORN_HOLD = 11;
/** How far an arm's solver takes its elbow and hand toward the pose's in a step (`armToward`): this share of the way, and at most this far (metres). */
export const ARM_EASE = 0.3;
export const ARM_EASE_MOST = 0.06;
/** The furthest an arm found in itself is swung out of itself in one step, at the hand or the elbow (metres): under what hero-nav-check takes for a snap. */
export const ARM_BACK_STEP = 0.05;
/** How far off the pose's hand an arm may hang, clear of everything, before it is brought back to it by its places (`Robot.giveWay`, metres). */
export const ARM_LIFT_OFF = 0.03;
/** For how long it hangs so first (seconds): the solver brings a free arm to its pose in less. */
export const ARM_LIFT_AFTER = 0.2;
/** How far ahead along its way back the solver is led, each step (metres, at the hand). */
export const ARM_LIFT_AHEAD = 0.04;
/**
 * The acts in which a hand hanging off its pose is led back to it (`ARM_LIFT_OFF`): the hands at the thorn's paw,
 * both meant to be there, before the fox's chest, once it is taken (in `pawTake`, the bow coming, it led them to
 * where the pose had been: hero-reach-check). Everywhere, it moved arms the solver had held back for a reason (a
 * forearm into the feeder at the works, a hand shaking against the fox in pet: hero-collide-check).
 */
export const LEADS = { thornPull: 1, bandageWrap: 1 } as const;
/** How far from the robot's middle the fox stands to lick its hand, after. */
export const THORN_THANK = 1.3;
/**
 * How far out to either side of its middle a robot bowed at the paw has its arms, on their way in (`THORN_WAY`) and
 * there, at the elbows; and how far on before it, its step in (`THORN_IN`) with them (metres: hero-reach-check).
 */
export const THORN_ARMS_OUT = 0.6;
export const THORN_ARMS_AHEAD = 0.9;
/**
 * The way the working arm's elbow is out, in its body's frame (its own side's, `elbowAt`): out and down. Out to the
 * side at the shoulder's height, its upper arm lay out straight to the side, where its pitch and twist turn about
 * one line: a little way in of its hand there was half a turn of them, which `Give` eases by, and the hand swung
 * 0.3 m off the paw for a third of a second as it came in (hero-reach-check).
 */
export const THORN_WORK_POLE: V3 = [0, -0.7, 1];
/** Whether (x, z) is in a puddle, grown by `by` metres. */
/** (place.ts `hidesFire`, re-exported for the walkers' importers.) */
export { hidesFire };

/** The ground's height under a foot: the slabs' top, or the earth. */
/** (world.ts `groundAt`, for the walkers' importers.) */
export { groundAt };

export type Run<T = void> = Generator<void, T, void>;
export type Spot = { x: number; z: number; face: number };


/** 1 inside a..b, easing over `e` at each end. */
export const span = (x: number, a: number, b: number, e = 0.2) => smooth(a, a + e, x) * (1 - smooth(b - e, b, x));
export const bump = (x: number, at: number, w: number) => Math.exp(-((x - at) ** 2) / (w * w));
export const SCRATCH: M4[] = [];
/**
 * The robot's arm poses are places (rig.ts `Reach`: the hand's and the elbow's, in the body's frame, written for the
 * right arm). `arm` gives the places a set of joint angles puts them at, for a pose first written so; `reach` is a
 * hand place with the elbow out, a little back and down (or to the side of the arm `pole` points); `mixArm` goes from
 * one to another in a straight line, which the two-bone solve then makes an arm of.
 */
export const arm = (pitch: number, spread: number, bend: number, twist = 0): Reach => armPlaces({ pitch, spread, bend, twist });
export const reach = (x: number, y: number, z: number, pole: V3 = POLE): Reach => elbowAt(1, [x, y, z], pole);
/**
 * Its hands on its knees as it leans in to peer at the kettle (`kettlePeer`; the left, as `kettleLid` begins). At the
 * kettle's spot the stove is ahead and to its right (`SPOTS.kettle` turns it to show its face), and the arm does not
 * give way to the stove (`armGivesTo`): 0.36 ahead the right hand went 8 cm into it; 0.2 ahead, at full lean, each
 * part of the arm is 6.9 cm clear of it and 6.8 cm clear of its own barrel and head.
 */
export const PEER_HANDS = reach(0.2, 0.3, 0.45);
export const mixArm = (a: Reach, b: Reach, k: number): Reach => ({ hand: lerp3(a.hand, b.hand, k), elbow: lerp3(a.elbow, b.elbow, k) });
/** The least room a forearm keeps from its own barrel (`clearOfBarrel`). */
export const BARREL_ROOM = 0.008;
/**
 * An arm (the right's frame) with its hand carried straight out from the barrel's axis, a centimetre at a time, till
 * its forearm keeps `BARREL_ROOM` from the barrel; its elbow solved again, bent the way it was. (A blend of places
 * between a hand at its side and one at its chest cuts through the barrel's bulge.)
 */
export function clearOfBarrel(r: Reach): Reach {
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
export const IDENT = translate(0, 0, 0);
/**
 * How far a hand laid on the fox goes into its body as drawn (hull.ts `Hull.room`, whose pieces hold the mesh with a
 * little to spare): the coat's tips, on it and not through it.
 */
export const TOUCH_PRESS = 0.004;
/** How far a hand laid on the fox's head may come down from where the act puts it, to lie on the coat (`onFur`). */
export const TOUCH_DROP = 0.08;
/** How far back along its way in a hand laid on the fox is looked for, at most, and in what steps (metres). */
export const TOUCH_BACK = 0.25;
export const TOUCH_STEP = 0.01;
/** Where the hand as drawn begins down its forearm, from the elbow (metres): its balls from here on are what touch. */
export const HAND_FROM = 0.17;
/** The way out a hand's deepest ball has from the fox (`Hull.room`'s `out`), written by `onFur`. */
export const TOUCH_WAY = new Float64Array(4);
/** How high over the straight way greet's pat brings its hand in and takes it away, at the middle of the blend (metres). */
export const PAT_ARC = 0.12;
/** How far a laying arm's pieces short of its hand (`armKept`) keep off the fox as drawn (metres). */
export const ARM_KEEP = 0.004;

/** The kettle's knob (the lid's top), and how far a hand's middle rides over what it holds. */
export const KNOB: V3 = [STOVE[0], STOVE[1] + 0.63, STOVE[2]];
export const GRIP = 0.06;
/** The middle of the kettle's wooden grip as it stands on the stove (world.ts: the bail, turned 0.21 about the stove's up axis). */
export const KETTLE_GRIP: V3 = xform(chain(translate(STOVE[0], STOVE[1], STOVE[2]), rotY(0.21)), [0, 0.692, 0.046]);
/** The kettle's spout as it stands (world.ts `KETTLE_SPOUT`'s mouth). */
export const KETTLE_MOUTH: V3 = [STOVE[0] + 0.229, STOVE[1] + 0.603, STOVE[2] - 0.035];
/**
 * Where a hand at the kettle's grip or knob is sent as it comes and goes (by how little of the way it is), from there
 * in the robot's own frame: up, and out to its side past the kettle's rim (the kettle stands at its barrel, so not back).
 */
export const OFF_KETTLE = { up: 0.15, out: 0.3 } as const;
/** Carrying the kettle: the right hand out before it and to its side, the kettle hanging clear of the barrel. */
export const ARM_KETTLE = reach(0.36, 0.46, 0.46);


/** An arm carried: the hand up before the chest, clear of a desk's top (its pitch, spread and bend). */
export const CARRY = arm(0.85, 0.4, 1.25);

/** The room a fox's spine keeps from things as it goes (its body sways a hand's breadth as it walks), and as it turns on the spot or steps with care. */
export const BODY_GAP = 0.07;
export const TURN_GAP = 0.03;
/** The room a search for its steps keeps: the turning gap and what its quick measure of room may be out by. */
export const SEARCH_GAP = TURN_GAP + 0.03;
/** How far from its middle the robot's hanging hands reach as it walks. */
export const ARMS_OUT = 0.47;
/**
 * The robot's wind-up key as a ball round it, in its body's frame from the key's place (rig.ts `RB.key`, drawn in
 * actors.ts): `along` its shaft, out from the barrel; `r`, its wings' reach as they turn about it.
 */
export const KEY_BALL = { along: -0.17, r: 0.14 } as const;
/** The room what the robot's turn onto a walk sweeps keeps (`Robot.turnClear`). */
export const SWEEP_ROOM = 0.03;
/** The longest a step back with its turn in it (`Robot.turnClear`) may take before the rest of the turn is made where it stands. */
export const STEP_TURN_MOST = 3;
/** Where a pet's stance search starts: the fox's head this far from the robot's middle (`Robot.petStance`). */
export const PET_REACH = 0.5;
/** The places on the fox's head a pet's hand goes (`Robot.petStance`): [along toward its nose, aside toward the robot], as the act's strokes and scratch. */
export const PET_MARKS = [[0.05, 0], [-0.035, 0], [-0.12, 0], [-0.05, 0.06]] as const;
/** How much further than its balls the fox is drawn (hull.ts's head and ear capsules), for the arm's room from it. */
export const PET_HULL = 0.018;
/** The room a pet's stance keeps its hanging arms and key from the fox and the world (`Robot.petStance`). */
export const PET_ROOM = 0.01;
/** A fox this near (`foxGap`) is what a turn on the spot sweeps its arms through (`Robot.turnClear`). */
export const FOX_BY = 0.3;
/** The thick of a tail held straight out behind: how far behind its middle, and its radius there. */
export const TAIL_SWEEP: [number, number][] = [
	[0.47, 0.1],
	[0.64, 0.09],
];
/** A tail held up, a brush over its back: its swing at the root and the two joints, and their lifts. */
export const TAIL_UP = [0, 0, 0, 1.35, 0.2, 0.2];
/** Breaths a second asleep: slow and deep (awake it breathes quicker, quicker still after a run). */
export const SLEEP_BREATH = 0.28;
/**
 * The fox's outing up the machine (`Fox.roofOuting`): no sooner than `every` seconds after the last set out (days
 * apart: it is rare), at a free moment within `near` metres of its first jump with `need` seconds left before the
 * fire story's gathering, `odds` of the time then. The gathering calls it down from wherever it is up there (the story
 * starts once both are at their marks, `STORY_AT` at the soonest). On a morning with less than `cloud` over the sun
 * (cloud, or fog lying), it suns itself at the roof's edge, up to `sun` seconds.
 */
export const ROOF = { every: 300, near: 3, need: 26, odds: 0.35, cloud: 0.3, sun: 9 } as const;
/** The ways a tail may lie out from its root: straight behind, or swung round to a side so far. */

export const TAIL_WAYS = [0, 1.25, -1.25, 1.8, -1.8];
/** A lying tail, as places down it from its root and the room each needs. */
export const TAIL_LIE: [number, number][] = [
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
export function lieRoom(x: number, z: number, h: number, swing: number, dist: (x: number, z: number) => number, rm: { x: number; z: number }, reach: number, lie: readonly (readonly [number, number])[] = TAIL_LIE): number {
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
export const HEAD_LIE: [number, number][] = [
	[0.32, 0.12],
	[0.47, 0.13],
	[0.57, 0.05],
];
export const HEAD_LOW = 0.25;
/** The room the neck and head of a fox at (x, z) facing `h` have before it (`HEAD_LIE`), from the nearest solid (`dist`): below 0, they would be in something. */
export function headRoom(x: number, z: number, h: number, dist: (x: number, z: number) => number): number {
	let room = Infinity;
	for (const [d, r] of HEAD_LIE) room = Math.min(room, dist(x + Math.cos(h) * d, z - Math.sin(h) * d) - r);
	return room;
}
export type Posture = 'stand' | 'sit' | 'lie' | 'curl';
export const ORDER: Posture[] = ['stand', 'sit', 'lie', 'curl'];
/** Where the paws rest in each posture: [forward, right] of the middle; left fore, right fore, left hind, right hind. */
export const HOMES: Record<Posture, P2[]> = {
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
export const PAWS_LEVEL = 0.04;
/** How far a planted paw's sole may be lifted off where it was put down, its leg at full stretch, before it is put down again (metres). */
export const PAW_SHORT = 0.002;
/**
 * How uneven the ground under its paws is at a pose: the most, in any posture (`HOMES`), between its highest paw and its
 * lowest; or, past `stop`, the first spread found over it (the place searches ask only whether it is over `PAWS_LEVEL`).
 */
export function pawsSpread(x: number, z: number, h: number, level: Level = 0, stop = Infinity): number {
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



/** A spot as near (x, z) as a body of radius `r` can stand. */
export function stand(x: number, z: number, face: number, r: number): Spot {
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
export function foxSpot(x: number, z: number, face: number, nose = false, ways: readonly number[] = TAIL_WAYS): Spot {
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
export function atFind(n: FindName, dx: number, dz: number, tx = 0, tz = 0): Spot {
	const f = FINDS[n];
	return foxSpot(f.x + dx, f.z + dz, headingOf(tx - dx, tz - dz), true);
}
/** The water that never dries (world.ts `POOLS` with a `base`), as it lies in fair weather: the lamp's pool and the small one by the post. */
export const POND = POOLS.filter((h) => h.base > 0).map((h) => ({ x: h.x, z: h.z, rx: h.rx * Math.sqrt(h.base), rz: h.rz * Math.sqrt(h.base) }));
export const DESK_HX = 0.575;
export const DESK_HZ = 0.4;
/** The terminal's front, where the fox's tail lands: the red button beside the screen. */
export const TERMINAL_FRONT: V3 = onDesk(0.3, FLOOR + 0.62, 0.11);
/** Where the tail's tip comes to rest on it: the tip's own thickness off the face, so it touches and does not go in. */
export const TAIL_TOUCH: V3 = [TERMINAL_FRONT[0] + 0.022 * Math.sin(DESK_YAW), TERMINAL_FRONT[1], TERMINAL_FRONT[2] + 0.022 * Math.cos(DESK_YAW)];
// (At the desk's end by the button, the robot being before the screen: turned away from the button it is seen part
// from the front, head and all.)
// (Far enough off the desk's end that its rump is clear of the crate while its tail reaches the terminal.)
export const MARK: P2 = [onDesk(DESK_HX + FX.radius + 0.24, 0, 0.2)[0], onDesk(DESK_HX + FX.radius + 0.24, 0, 0.2)[2]];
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

export const SCENE_NAMES: readonly SceneName[] = ['pet', 'comfort', 'greet', 'sleep', 'tailFire', 'visitor', 'thorn'];
/**
 * Where the night visitor's eyes may first glint (`Sim.visitor`): in the long grass under the wood just past the
 * meadow's far edge (world.ts `WALK`), between the trunks, up the picture's left where the night is darkest.
 */
export const VISITOR_SPOTS: readonly P2[] = [[-10.6, -4.9], [-9.7, -6.1], [-10.9, -3.6]];
/**
 * A coyote's eyes: their height over the ground with its head up, about level with its back (shoulder height 0.58 to
 * 0.66 m); how far the head comes down for a sniff; how far apart they are, middle to middle (a coyote's are about
 * 6 cm: a little more, so that at the page's art pixel they are two points, not one).
 */
export const VISITOR_EYE_Y = 0.52;
export const VISITOR_DIP = 0.2;
export const VISITOR_EYES = 0.085;
/** How near the fox must be (metres, centre to centre) for the robot's pat after the visitor: its hand's reach. */
export const VISITOR_REACH = 1.15;
/**
 * The pet's hand: `waits` seconds into the act it is up over the fox's head, `up` over the crown and `out` to the side
 * of it toward the robot (its forearm off the ears), and waits there until the fox has been `ducked` seconds into its lean (or `most` seconds).
 */
export const PET_HAND = { waits: 0.8, ducked: 0.15, up: 0.12, out: 0.04, most: 1.2 } as const;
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
export type Deck = { solids: readonly Solid[]; tall: (s: Solid) => boolean; walls: Field; lows: Field };
/** Where the robot is to a fox up on another level: nowhere near. */
export const AWAY = { x: 1e4, z: 1e4 } as const;
/** Where the robot and the fox are at a `Sim`'s first step, and how the fox is (`Fox`'s constructor). */
export type Starts = { robot: Spot; fox: Spot; foxPosture: Posture };
/** The opening: the robot at its keys, the fox sat beside it. */
export const OPENING: Starts = { robot: SPOTS.terminal, fox: SPOTS.beside, foxPosture: 'sit' };

/**
 * The robot's acts: each has a duration, which hands act (for `seenTurned`, `showTwist`, `hero-nav-check.ts`), an
 * optional named spot (`SPOTS`), and an optional `turned` window in degrees from facing the eye.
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
	still: { dur: 2.5, hands: 'none' },
	crumb: { dur: 4.5, hands: 'lead' },
	notice: { dur: 1.3, hands: 'none' },
	pet: { dur: 5.6, hands: 'lead' },
	pat: { dur: 2.6, hands: 'lead', turned: [-135, 90] },
	comfort: { dur: 7, hands: 'lead', turned: [-135, 135] },
	goodnight: { dur: 3.4, hands: 'lead', turned: [-135, 135] },
	alarm: { dur: 0.9, hands: 'lead' },
	kettleGrab: { dur: 1.2, hands: 'right', spot: 'kettle' },
	douse: { dur: 2.6, hands: 'right', turned: [-45, 135] },
	kettlePut: { dur: 1.2, hands: 'right', spot: 'kettle' },
	lamp: { dur: 4, hands: 'none' },
	pawTake: { dur: THORN.take.dur, hands: 'lead', turned: [-135, 135] },
	thornPull: { dur: THORN.pull.dur, hands: 'lead', turned: [-135, 135] },
	bandageWrap: { dur: THORN.wrap.dur, hands: 'lead', turned: [-135, 135] },
	pawLet: { dur: 0.9, hands: 'lead', turned: [-135, 135] },
	handLow: { dur: 3, hands: 'lead', turned: [-135, 135] },
	...WORKS_ACTS,
};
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
export function handSide(act: string, to: number, off: number): boolean | null {
	if (seenTurned(act, to + off) && eyeSideRight(to + off)) return true;
	if (seenTurned(act, to - off) && !eyeSideRight(to - off)) return false;
	return null;
}

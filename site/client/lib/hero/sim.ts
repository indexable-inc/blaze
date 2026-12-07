/**
 * The clearing's simulation (`Sim`), rehearsal parser (`rehearsal`), and `--scene` parser (`askedScenes`).
 */
import { Math } from './dmath';
import { ease, easeAngle } from './gait';
import { type M4, type Rng, type V3, add, clamp, fbm2, lerp, lerp3, rng, smooth, sub, xform } from './math';
import { Field, type P2, clear, headingOf, inset, pathLength, solidDist, turnTo } from './nav';
import { ABONE, FX, RB, foxBones, robotBones } from './rig';
import { CLEAR, DAY, type Weather } from './sky';
import { windHere } from './wind';
import { THORN, VISITOR } from './foxacts';
import { type BirdMove, MOVES_S, TRUST, birdEvents, birdEye, birdFid, birdLeaving, birdLegs, birdPose, groundBirds, robotVisitClear, robotVisitFlight } from './birds';
import { Hull, WHO_HULL, boneBalls } from './hull';
import { SQ_ASKS, type SqAsk, Squirrel, isSqAsk } from './squirrel';
import { WORKS_ASK, type Works, type WorksAsk, newWorks, roofStands, worksDue, worksStep, worksUnderWay } from './projects';
import { airSolids } from './flow';
import { PITCH, inFrame } from './frames';
import { type Collider, colliderDist } from './ivy';
import { fillOf, inWater, shelterAt } from './water';
import { ARM_RS, BARREL_R, type Ball, bodySolids, foxRoom, solidDist3 } from './body';
import { hidesFire } from './place';
import { FINDS, FLOOR, FOX_PRINT, M, PLACES, POOLS, PRINTS, SOLIDS, SURFACES, type Level, type Solid, groundAt, grows, heightAt, ivySolids, pathAt, printTake, slabAt, topAt, underNestRoof, wireAt } from './world';
import {
	type AskedName,
	BURNS,
	type Beat,
	type BirdStir,
	DAWN,
	DT,
	type Deck,
	type FoxAct,
	GATHER_AT,
	HAND_ON,
	type Igniter,
	NIGHT_FROM,
	OPENING,
	PAWS_LEVEL,
	type Rehearsed,
	S,
	SCENE_NAMES,
	SPOTS,
	STORY_AT,
	type SceneName,
	type SimEvent,
	type SimInput,
	type Spot,
	type Starts,
	THORN_AGAIN,
	THORN_ARMS_AHEAD,
	THORN_ARMS_OUT,
	THORN_FIRST,
	THORN_FRAMED,
	THORN_HEADS,
	THORN_HEADS_APART,
	THORN_HOLD,
	THORN_LIMP_SEEN,
	THORN_LUSH,
	THORN_OPEN_BEHIND,
	THORN_OPEN_SIDE,
	THORN_OPEN_WEIGHT,
	THORN_OUT,
	THORN_PAD,
	THORN_PAW,
	THORN_REACH,
	THORN_RINGS,
	THORN_ROUND,
	THORN_SEEN,
	THORN_TURNED,
	VISITOR_DIP,
	VISITOR_EYES,
	VISITOR_EYE_Y,
	VISITOR_SPOTS,
	bareAt,
	handSide,
	igniter,
	pawsSpread,
	seenAt,
	seenTurned,
	sideOn,
	stand,
} from './sim-types';
import { Mover, type Walker } from './locomotion';
import { CRUMB, PALM_AFTER, type PalmNo, Robot, type RobotSpell, TRUST_ASK, type TrustNo } from './robot';
import { Fox } from './fox';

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
			// (Its shoes, arms, and wind-up key as drawn, for the fox to keep its head and tail out of.)
			const sb: number[] = [];
			for (const b of [ABONE.robotFootL, ABONE.robotFootR, ABONE.robotArmL, ABONE.robotArmR, ABONE.robotKey]) boneBalls(b, this.hullBones[b], sb);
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


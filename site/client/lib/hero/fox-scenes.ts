/**
 * Standalone scene, foraging, bird/squirrel hunt, meadow exploration, roof outing, weather, night, and story routines
 * for the fox, taking `f: Fox`. Holds zero state of its own and adds zero fields to `Fox` so `state.ts`'s graph
 * layout stays byte-identical.
 */
import { Math } from './dmath';
import { type V3, clamp, lerp } from './math';
import { type P2, clear, dirOf, headingOf, pathLength, turnTo } from './nav';
import { FX, RB, foxBones } from './rig';
import { BARK, BEG, BIRD_CREEP, CHASE, DIG, EXCITED, GROWL, HACKLES, HAPPY, HOPEFUL, LEAN, NUDGE, PAWLIFT, POUNCE, PRESS, REAR, SAD, SHAKE, SHIVER, SIGH, SNEEZE, SNIFF, SNUGGLE, STALK, TAIL_FIRE, THORN, VISITOR, WIGGLE } from './foxacts';
import { birdEye, birdFid, birdLeaving, groundBirds } from './birds';
import { inWater } from './water';
import { hidesFire } from './place';
import { FINDS, type FindName, FLOOR, PLACES, SURFACES, type PerchSpot, groundAt, heightAt, levelOf } from './world';
import {
	BODY_GAP,
	DAWN,
	DT,
	MARK,
	PET_HAND,
	ROOF,
	type Run,
	S,
	SPOTS,
	STORY_AT,
	type SceneName,
	type Spot,
	TAIL_UP,
	TERMINAL_FRONT,
	THORN_HOLD,
	THORN_LIMP_SEEN,
	THORN_PAW,
	THORN_THANK,
	VISITOR_REACH,
} from './sim-types';
import { along } from './locomotion';
import type { Fox } from './fox';

export function* foxWatchFly(fox: Fox): Run {
	const sim = fox.sim;
	const s = SPOTS.watch;
	if (!fox.open(s) || !(yield* fox.goTo(s.x, s.z, s.face, 0.62))) {
		yield* fox.idleSit(2);
		return;
	}
	fox.count('watchFly');
	yield* fox.settle('sit');
	const until = sim.time + 5 + 4 * fox.r();
	let pounced = false;
	while (sim.time < until && fox.calm) {
		const f = sim.fly;
		fox.look([f.x, f.y, f.z], 0.4);
		const dx = f.x - fox.mover.x;
		const dz = f.z - fox.mover.z;
		const d = Math.hypot(dx, dz);
		if (!pounced && sim.time > until - 6 && d > 0.75 && d < 1.3 && f.y < 0.55 && fox.r() < 0.05) {
			// Is there room to land? Every step of the jump must be free.
			const h = headingOf(dx, dz);
			const dir = dirOf(h);
			const jump = Math.min(0.8, d - 0.3);
			if (roomToPounce(fox, dir, jump)) {
				pounced = true;
				if (!(yield* pounce(fox, h, jump, () => (sim.fly.flee = 2.5)))) return;
				// Missed. It looks up after it.
				fox.look([sim.fly.x, sim.fly.y, sim.fly.z], 1.6);
				yield* fox.wait(1.2);
				yield* fox.settle('sit');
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

export function* foxBirdPart(fox: Fox, { i, spot: s, seconds }: { i: 0 | 1; spot: Spot; seconds: number }): Run {
	const sim = fox.sim;
	const m = fox.mover;
	fox.birdLast = sim.time;
	fox.count('bird');
	fox.birdAt = i;
	// The robot keeps still meanwhile (and watches), and no scene starts: nothing walks through it.
	sim.birdHold = sim.time + seconds;
	sim.robot.interrupt(sim.robot.watchBird(i));
	// (From further off it goes about its business that way first, at its own pace: the creep is the last metre.)
	const far = Math.hypot(s.x - m.x, s.z - m.z);
	if (far > 1.4) {
		const ax = s.x + ((m.x - s.x) * 1) / far;
		const az = s.z + ((m.z - s.z) * 1) / far;
		if (fox.grid.open(ax, az) && !(yield* fox.goTo(ax, az, null, far > 2.5 ? 1.3 : 0.62))) return void (sim.birdHold = -1);
	}
	yield* fox.settle('stand');
	const p = sim.birdHead(i);
	yield* fox.turnTo(headingOf(p[0] - m.x, p[2] - m.z));
	yield* fox.play('excited', EXCITED.dur);
	// (An asked one is done once begun: one called away before fox, by the robot coming by, is tried again.)
	sim.birdAsked = Infinity;
	fox.hold('creep');
	if (!(yield* fox.goTo(s.x, s.z, s.face, BIRD_CREEP.speed))) return void (sim.birdHold = -1);
	const q = sim.birdHead(i);
	yield* fox.turnTo(headingOf(q[0] - m.x, q[2] - m.z));
	// Up at it, its moments told as they come: up, each hop; and the bird stirs.
	const marks = ([...REAR.springs.flatMap((h) => [[h, 'rear'], [h, 'hop']] as const), [REAR.stir, 'stir']] as const).slice().sort((a, b) => a[0] - b[0]);
	fox.hold('rearUp');
	const t0 = sim.time;
	let told = 0;
	while (sim.time - t0 < REAR.dur) {
		for (; told < marks.length && sim.time - t0 >= marks[told][0]; told++) {
			const what = marks[told][1];
			if (what === 'rear') fox.voice('rear', REAR.lunge + REAR.top + REAR.drop);
			else if (what === 'hop') fox.voice('hop', REAR.hopAir);
			else sim.stirBird(i, [m.x, 0, m.z]);
		}
		yield;
	}
	yield* fox.play('hopeful', HOPEFUL.dur);
	sim.birdHold = -1;
	if (fox.r() < 0.55 && sim.untilGather > 8) {
		yield* fox.settle('sit');
		fox.hold('gazeUp');
		yield* fox.wait(3 + 3 * fox.r());
	}
	fox.rest();
}
/**
 * The squirrel down on the ground and in sight, now and then (`Sim.direct` asks twice a second; foxacts.ts `CHASE`):
 * the fox out and about on the ground, not asleep or out exploring, not at a scene, with time before the story; the
 * squirrel there and not yet put up. One asked for (`chase@second`, squirrel.ts `SQ_ASKS`) at the first chance.
 */

export function* foxChasePart(fox: Fox): Run {
	const sim = fox.sim;
	const sq = sim.squirrel;
	const m = fox.mover;
	fox.chaseLast = sim.time;
	sim.chaseAsked = Infinity;
	fox.count('chase');
	fox.chasing = true;
	const p1 = sq.at(sim.time).p;
	yield* fox.settle('stand');
	yield* fox.turnTo(headingOf(p1[0] - m.x, p1[2] - m.z));
	yield* fox.play('spot', CHASE.spot);
	// (Then round the way it will go before it is off: a standing start into a turn at a run flings the tail.)
	const p2 = sq.at(sim.time).p;
	const lead = fox.chaseWay([p2[0], p2[2]])?.find((q) => Math.hypot(q[0] - m.x, q[1] - m.z) > 0.3);
	if (lead) yield* fox.turnTo(headingOf(lead[0] - m.x, lead[1] - m.z));
	// (Off after it now: the squirrel sees it go, squirrel.ts `SQ_CHASED`.)
	fox.chaseOn = true;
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
			const way = fox.chaseWay(aim);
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
	yield* fox.turnTo(headingOf(up.p[0] - m.x, up.p[2] - m.z));
	yield* fox.play('hopeful', HOPEFUL.dur);
	fox.chaseOn = false;
	fox.chasing = false;
	if (sq.at(sim.time).where !== 'gone' && fox.r() < CHASE.sit && sim.untilGather > 8) {
		yield* fox.settle('sit');
		fox.hold('gazeUp');
		yield* fox.wait(CHASE.watch[0] + (CHASE.watch[1] - CHASE.watch[0]) * fox.r());
	}
	fox.rest();
}
/**
 * Whether the fox may start after something now (a bird to stalk, `stalkWanted`; the squirrel to chase): `room`
 * seconds before the story at least, no scene, no storm; the fox calm, awake, not asleep, out exploring or in the air.
 * The one home for these: each hunt adds only its own.
 */

export function* foxStalkPart(fox: Fox, { i }: { i: 0 | 1 }): Run {
	const sim = fox.sim;
	const m = fox.mover;
	fox.stalkLast = sim.time;
	sim.stalkAsked = Infinity;
	fox.count('stalk');
	fox.stalkOn = true;
	fox.low = true;
	fox.birdAt = i;
	const bird = () => groundBirds(sim.time, sim.wx.wetAt, sim.birdMoves).find((g) => g.i === i) ?? null;
	const flushed = () => sim.birdMoves.some((mv) => mv.bird === i && mv.kind === 'flush' && mv.at > sim.time - 0.6);
	yield* fox.rise();
	let b = bird();
	if (!b) return void (fox.stalkOn = false);
	yield* fox.turnTo(headingOf(b.x - m.x, b.z - m.z));
	fox.voice('stalk', 1);
	fox.lowFrom = sim.time;
	fox.hold('stalk');
	let frozen = false;
	let how: 'gone' | 'early' | 'dash' = 'gone';
	// (How near it means to get before the dash, as a share of where the bird would go at a fox stood up: right in,
	// low as it is, or only part of the way.)
	// Right in, it waits just outside where the bird would go with its head up, and goes the moment it is down.
	const close = fox.r() < STALK.inOdds;
	const near = close ? STALK.low : STALK.low + (1 - STALK.low) * (0.4 + 0.6 * fox.r());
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
				const ft = fox.stepper.feet;
				fox.freezePaw = ft[0].swing >= ft[1].swing ? 0 : 1;
				fox.voice('freeze', 0.5);
				fox.hold('freeze');
			}
		} else {
			if (frozen) {
				frozen = false;
				fox.hold('stalk');
			}
			// (Half a metre at a time along its way to it (round what is between), to where it would stop.)
			if (!m.path || sim.tick % 15 === 0) {
				const way = fox.plan(b.x, b.z, true) ?? fox.plan(b.x, b.z, false);
				if (!way) break;
				const part = along(way, Math.min(0.5, d - stop));
				if (part.length > 1) m.go(part, null, STALK.creep);
			}
		}
		yield;
	}
	m.halt();
	if (how === 'dash') {
		yield* fox.turnTo(legTo(fox, aim, STALK.bound));
		const [lo, hi] = close ? STALK.shimmyIn : STALK.shimmy;
		const wig = lo + (hi - lo) * fox.r();
		fox.voice('shimmy', wig);
		// (The bird going meanwhile sets it off at once: after it all the same, too late, not wiggling on at the
		// empty grass first.)
		fox.hold('shimmy', wig);
		yield* fox.until(() => !bird(), wig);
		const now = bird();
		if (now) aim = [now.x, now.z];
		// (Gone about its own business meanwhile, to the feeder or a perch: there is nothing to dash at, and it is
		// left stood looking after it.)
		if (!now && !flushed()) how = 'gone';
		else if (!(yield* dash(fox, aim, Infinity))) return;
	} else if (how === 'early' && fox.r() < 0.5 && !(yield* dash(fox, aim, 2 * STALK.bound))) return;
	if (how !== 'gone') {
		if (inReach(fox, i)) yield* fox.play('snap', STALK.snap);
		yield* fox.play('skid', STALK.skid);
	}
	// (Then a look up after it, and a huff or a sit and stare: as long as the story leaves it.)
	if (sim.untilGather > 3) yield* fox.play('hopeful', 1 + 0.6 * fox.r());
	if (sim.untilGather < 2) {
		// (Nothing more: the story's gathering comes for it.)
	} else if (fox.r() < 0.55) yield* fox.play('huff', STALK.huff);
	else if (sim.untilGather > 8) {
		yield* fox.settle('sit');
		fox.hold('gazeUp');
		yield* fox.wait(2.5 + 2 * fox.r());
	}
	fox.stalkOn = false;
	fox.rest();
}
/**
 * How far off a bird on the ground sees it, as a share of its flight distance (`Sim.stepBirds`): `STALK.low` while
 * it stalks low (creeping, frozen, the shimmy), else 1 (the dash is seen at once).
 */

function legTo(fox: Fox, to: P2, len: number): number {
	const m = fox.mover;
	const way = fox.plan(to[0], to[1], true) ?? fox.plan(to[0], to[1], false);
	const p = way ? along(way, len) : [];
	const q = p.length > 1 ? p[p.length - 1] : to;
	return headingOf(q[0] - m.x, q[1] - m.z);
}
/** Bird `i`'s head within `STALK.snapReach` of the fox's (low and a little ahead, as it dashes): one to snap at. */
function inReach(fox: Fox, i: 0 | 1): boolean {
	const m = fox.mover;
	const q = fox.sim.birdHead(i);
	return Math.hypot(q[0] - (m.x + Math.cos(m.h) * 0.4), q[1] - 0.35, q[2] - (m.z - Math.sin(m.h) * 0.4)) < STALK.snapReach;
}
/** The fore paw it froze with held up (`freeze`): 0 or 1, the one that was swinging. */

/**
 * The dash at a bird: bounds straight at `to` (`STALK.bound` each, told `dash` at each), at most `most` metres, a
 * quarter metre short of it, while there is room (`roomToPounce`). False if something called it away in the air: it
 * has gone to that instead, and the caller stops.
 */
function* dash(fox: Fox, to: P2, most: number): Run<boolean> {
	const m = fox.mover;
	yield* fox.turnTo(legTo(fox, to, STALK.bound));
	let left = Math.min(most, Math.hypot(to[0] - m.x, to[1] - m.z) - 0.25);
	fox.hold('dash');
	fox.airDur = STALK.boundAir;
	while (left > 0.1) {
		const jump = Math.min(STALK.bound, left);
		// (Each bound along its way to it, round what is between: a bend of a bound's turn at most.)
		const h = legTo(fox, to, jump);
		if (Math.abs(turnTo(m.h, h)) > STALK.bend) break;
		m.h = h;
		if (!roomToPounce(fox, dirOf(m.h), jump)) break;
		fox.low = false;
		fox.voice('dash', STALK.boundAir);
		fox.actT = 0;
		m.leap(jump, STALK.boundAir);
		fox.airborne = true;
		while (m.leaping) yield;
		fox.airborne = false;
		fox.stepper.feet.forEach((ft) => {
			ft.planted = true;
			ft.y = 0;
			ft.swing = 0;
		});
		left -= jump;
		// (Up and going within reach of it: it stops for the snap.)
		if (inReach(fox, fox.birdAt) && fox.sim.birdHead(fox.birdAt)[1] > 0.25) left = 0;
		if (fox.waiting) {
			const w = fox.waiting;
			fox.waiting = null;
			fox.stalkOn = false;
			fox.walkerInterrupt(w.first);
			return false;
		}
	}
	return true;
}
/** Noses about: a few places, a sniff at each. */
export function* foxSniffAbout(fox: Fox, n: number): Run {
	fox.count('sniff');
	for (let i = 0; i < n && fox.calm; i++) {
		const p = fox.sim.somewhere(fox);
		if (!p) break;
		if (!(yield* fox.goTo(p[0], p[1], null, 0.6))) continue;
		yield* fox.play('sniff', 1.6 + 1.4 * fox.r());
		if (fox.r() < 0.4) yield* fox.idleSit(1 + 1.5 * fox.r(), 'stand');
	}
}

export function* foxExplore(fox: Fox, to?: readonly FindName[]): Run {
	const sim = fox.sim;
	if (to || !fox.findsAhead) {
		fox.outAt = sim.time;
		const order = to ? [...to] : (Object.keys(FINDS) as FindName[]).filter((f) => f !== fox.found[fox.found.length - 1]);
		for (let i = order.length - 1; i > 0 && !to; i--) {
			const j = Math.floor(fox.r() * (i + 1));
			[order[i], order[j]] = [order[j], order[i]];
		}
		fox.going = order.slice(0, to ? to.length : sim.untilGather > fox.roamTime(2) && fox.r() < 0.55 ? 2 : 1);
		fox.count('explore');
	}
	while (fox.going.length) {
		const name = fox.going[0];
		if (!fox.calm || sim.raining || sim.night > 0.3 || sim.untilGather < fox.roamTime(0) + 6) break;
		if (!(yield* scentTo(fox, name))) break;
		fox.going.shift();
		fox.count(`find ${name}`);
		yield* foxAtFind(fox, name);
		fox.found.push(name);
		if (fox.found.length > 8) fox.found.shift();
		// Between two: a look back at the robot, far off at its keys.
		yield* lookBack(fox, 1.2);
	}
	fox.going = [];
	if (!fox.calm) return;
	fox.count('exploreHome');
	fox.backAt = sim.time;
	yield* fox.sitBy(2 + 3 * fox.r());
}
/** A look back at the robot over its shoulder (the ears go with it), for about `sec` seconds, standing. */
function* lookBack(fox: Fox, sec: number): Run {
	const rm = fox.sim.robot.mover;
	fox.look([rm.x, 0.9, rm.z], sec + 0.2);
	yield* fox.wait(sec);
}
/**
 * To find `name` by its scent: a trot to where it catches it (a metre or so short, on fox side), then along it nose
 * down, side to side, at a walk, with a pause or two (a paw lifted, ears forward; a look back), to its spot. False
 * if there was no way, or no time left.
 */
function* scentTo(fox: Fox, name: FindName): Run<boolean> {
	const sim = fox.sim;
	const m = fox.mover;
	const s = SPOTS[name];
	if (!fox.open(s)) return false;
	// Where the scent starts: as far short of it, along the way there, as is open (and the way it comes in by).
	const way = fox.grid.path([m.x, m.z], [s.x, s.z]);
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
		if (fox.grid.open(p[0], p[1])) {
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
		const legs = sim.untilGather - fox.roamTime(0) > 17 ? 3 : 2;
		const side = fox.r() < 0.5 ? 1 : -1;
		for (let k = 1; k < legs && fox.calm; k++) {
			const bx = lerp(a[0], s.x, (k - 1) / (legs - 1));
			const bz = lerp(a[1], s.z, (k - 1) / (legs - 1));
			const off = (k % 2 ? 1 : -1) * side * (0.25 + 0.3 * fox.r());
			let to: P2 = [bx, bz];
			for (const f of [1, 0.5])
				if (fox.grid.open(bx - uz * off * f, bz + ux * off * f)) {
					to = [bx - uz * off * f, bz + ux * off * f];
					break;
				}
			if (k > 1) fox.hold('trail');
			const went = yield* fox.goTo(to[0], to[1], null, k > 1 ? 0.55 : 1.8);
			fox.rest();
			if (!went) return false;
			if (sim.untilGather < 3) return false;
			// A pause: most often a sniff; now and then a paw lifted, still, ears forward; a look back at the robot.
			const k2 = fox.r();
			if (k === 1 || k2 < 0.45) yield* fox.play('sniff', 0.8 + 0.6 * fox.r());
			else if (k2 < 0.75) {
				fox.look([s.x, 0.15, s.z], 1.4);
				yield* fox.play('pawLift', 0.9 + 0.5 * fox.r());
			} else if (k2 < 0.85) yield* lookBack(fox, 0.8);
		}
	}
	fox.hold('trail');
	const there = yield* fox.goTo(s.x, s.z, s.face, a ? 0.45 : 1.2);
	fox.rest();
	return there;
}
/** What it does at find `name`, standing at its spot: sniffs, and the rest by what it is and a little chance. */
function* foxAtFind(fox: Fox, name: FindName): Run {
	const sim = fox.sim;
	const f = FINDS[name];
	switch (name) {
		case 'burrow': {
			// A long sniff at the mouth; ears forward, a paw lifted; a dig; earth up its nose.
			yield* fox.play('sniff', 1.6 + fox.r());
			if (fox.r() < 0.6) yield* fox.play('pawLift', 0.9);
			yield* fox.play('dig', 1.6 + 0.9 * fox.r());
			if (fox.r() < 0.75) yield* fox.play('sneeze', 0.75);
			yield* fox.play('sniff', 0.8 + 0.6 * fox.r());
			break;
		}
		case 'log': {
			// Along the log to the mushrooms: a sniff, a paw lifted at them, a sneeze (spores), maybe a second sniff.
			yield* fox.play('sniff', 1.4 + 0.8 * fox.r());
			const end: V3 = [f.x + Math.cos(f.face) * f.len * 0.4, 0.3, f.z - Math.sin(f.face) * f.len * 0.4];
			fox.look(end, 1.6);
			yield* fox.play('pawLift', 1.2 + 0.4 * fox.r());
			if (fox.r() < 0.5) yield* fox.play('sneeze', 0.75);
			else yield* fox.play('sniff', 1 + 0.6 * fox.r());
			break;
		}
		case 'clover': {
			// The moth over the clover: watched, stalked, pounced at. It gets away; the fox looks up after it.
			const mo = sim.moth;
			fox.look([mo.x, mo.y, mo.z], 1.2);
			yield* fox.play('pawLift', 0.8 + 0.5 * fox.r());
			const m = fox.mover;
			const h = headingOf(f.x - m.x, f.z - m.z);
			const jump = clamp(Math.hypot(f.x - m.x, f.z - m.z) - 0.3, 0.3, 0.7);
			if (fox.calm && roomToPounce(fox, dirOf(h), jump)) {
				if (!(yield* pounce(fox, h, jump, () => (sim.moth.flee = 3)))) return;
				fox.look([sim.moth.x, sim.moth.y + 0.4, sim.moth.z], 1.8);
				yield* fox.wait(1.2);
				if (fox.r() < 0.5) yield* fox.play('sneeze', 0.75);
				else yield* fox.play('sniff', 1 + 0.6 * fox.r());
			} else yield* fox.play('sniff', 1.6 + fox.r());
			break;
		}
		case 'spanner': {
			// Something of the robot's, long lost: a sniff, a paw at it, and a look back at the robot.
			yield* fox.play('sniff', 1.4 + 0.8 * fox.r());
			yield* fox.play('dig', 0.8 + 0.4 * fox.r());
			yield* lookBack(fox, 1.4);
			if (fox.r() < 0.4) yield* fox.play('sneeze', 0.75);
			break;
		}
	}
}
/** Whether every step of a jump `jump` metres along `dir` from where it stands is free: of footprints and of the robot. */
function roomToPounce(fox: Fox, dir: P2, jump: number): boolean {
	const m = fox.mover;
	const sim = fox.sim;
	for (let q = 0.05; q <= jump + 0.12; q += 0.05) {
		const x = m.x + dir[0] * q;
		const z = m.z + dir[1] * q;
		if (!clear(x, z, fox.cfg.r + 0.02, sim.solids) || Math.hypot(x - sim.robot.mover.x, z - sim.robot.mover.z) < fox.cfg.r + RB.radius + 0.1) return false;
	}
	return true;
}
export function* foxRoofOuting(fox: Fox): Run {
	const sim = fox.sim;
	fox.upAt = sim.time;
	fox.count('climb');
	// (Time for `sec` more up here before the gathering: free, dry, by day.)
	const time = (sec: number) => fox.calm && !sim.raining && sim.night < 0.3 && sim.untilGather > sec;
	if (yield* fox.climb(levelOf('roof'))) {
		fox.count('roof');
		// (A morning's outing has time for the edge or a nose round, seldom both: the half turn between them is slow
		// on the cramped roof. The edge first on a clear morning, for the sun; else either, by chance.)
		const sunny = Math.max(sim.wx.cloud, sim.wx.fog) < ROOF.cloud;
		if (sunny || fox.r() < 0.5) {
			yield* atEdge(fox, time, sunny);
			yield* noseRound(fox, time);
		} else {
			yield* noseRound(fox, time);
			yield* atEdge(fox, time, sunny);
		}
	}
	yield* fox.climb(0);
	fox.downAt = sim.time;
}
/** To the place `name` on the level it is on (world.ts `Surface.spots`), facing as it says: whether it got there. */
function* toPerch(fox: Fox, name: PerchSpot['name']): Run<boolean> {
	const p = SURFACES[fox.mover.level].spots.find((s: PerchSpot) => s.name === name);
	if (!p) throw new Error(`Fox.toPerch: no place "${name}" on the ${SURFACES[fox.mover.level].name}`);
	if (!(yield* fox.goTo(p.x, p.z, p.face, 0.6))) return false;
	yield* fox.settle('stand');
	yield* fox.turnTo(p.face);
	return true;
}
/** What its nose is at in front of the place `name` it stands at: as far ahead as its nose reaches, its head's height up. */
function perchMark(fox: Fox, name: PerchSpot['name']): V3 {
	const m = fox.mover;
	const p = SURFACES[m.level].spots.find((s: PerchSpot) => s.name === name);
	if (!p) throw new Error(`Fox.perchMark: no place "${name}" on the ${SURFACES[m.level].name}`);
	const [c, s] = dirOf(p.face);
	return [p.x + 0.75 * c, groundAt(p.x, p.z, m.level) + 0.3, p.z + 0.75 * s];
}
/** Its nose up to `at` (the warm iron), sniffing; a paw lifted to it now and then. */
function* sniffAt(fox: Fox, at: V3): Run {
	const sec = 1.8 + fox.r();
	fox.look(at, sec);
	fox.voice('sniff', sec);
	yield* fox.wait(sec);
	if (fox.r() < 0.35) yield* fox.play('pawLift', 0.8);
}
/** The moss, the stack and the steam chest, all facing in from the landing, in no set order: each while there is time. */
function* noseRound(fox: Fox, time: (sec: number) => boolean): Run {
	const near = (['moss', 'chimney', 'vents'] as const).map((s) => ({ s, k: fox.r() })).sort((a, b) => a.k - b.k);
	for (const { s } of near) {
		if (!time(3) || !(yield* toPerch(fox, s))) continue;
		if (s !== 'moss') yield* sniffAt(fox, perchMark(fox, s));
		else {
			yield* fox.play('sniff', 1.4 + fox.r());
			if (fox.r() < 0.5) yield* fox.play('pawLift', 0.9);
		}
	}
}
/** The roof's front edge, facing out the way down: peering down at the robot, then (`sunny`) curled up in the sun. */
function* atEdge(fox: Fox, time: (sec: number) => boolean, sunny: boolean): Run {
	if (!time(4) || !(yield* toPerch(fox, 'edge'))) return;
	yield* peerDown(fox, sunny ? 1.5 + fox.r() : 3 + 2 * fox.r());
	if (sunny && time(3)) yield* sunOnRoof(fox, time);
}
/** At the roof's edge: down, chin out over it, watching the robot below `sec` seconds. (It stays down: up again as it goes on, `rise`, or into the sun, `sunOnRoof`.) */
function* peerDown(fox: Fox, sec: number): Run {
	const rm = fox.sim.robot.mover;
	fox.count('peer');
	yield* fox.settle('lie');
	const until = fox.sim.time + sec;
	while (fox.sim.time < until) {
		if (!fox.gaze) fox.look([rm.x, 0.85, rm.z], 1 + fox.r());
		yield;
	}
}
/** In the sun on the warm roof: round, down, curled, eyes shut, while `time` says there is time; then up and a stretch. */
function* sunOnRoof(fox: Fox, time: (sec: number) => boolean): Run {
	fox.count('sun');
	yield* fox.settle('lie');
	yield* fox.settle('curl');
	fox.asleep = true;
	const until = fox.sim.time + ROOF.sun * (0.6 + 0.4 * fox.r());
	while (fox.sim.time < until && time(2)) yield;
	yield* fox.wakeUp();
}
/** Down to the ground (`climb`), then `then`: what calls it away up on the machine (`interrupt`). */

function* pounce(fox: Fox, h: number, jump: number, scare: () => void): Run<boolean> {
	yield* fox.settle('stand');
	yield* fox.turnTo(h);
	yield* fox.play('crouch', 0.75);
	fox.voice('pounce', POUNCE.air);
	fox.hold('leap', POUNCE.air + 0.02);
	fox.airDur = POUNCE.air;
	fox.mover.leap(jump, POUNCE.air);
	scare();
	fox.airborne = true;
	while (fox.mover.leaping) yield;
	fox.airborne = false;
	fox.stepper.feet.forEach((ft) => {
		ft.planted = true;
		ft.y = 0;
		ft.swing = 0;
	});
	fox.count('pounce');
	yield* fox.play('land', 0.55);
	if (fox.waiting) {
		const w = fox.waiting;
		fox.waiting = null;
		fox.walkerInterrupt(w.first);
		return false;
	}
	return true;
}
/**
 * A storm, and the fire is lit: to the fire's light, down on the dry stone at the door's near side, pressed round
 * toward the warmth. A shiver now and then; a look up when the sky flashes (the flinch and the ears are the pose's).
 */
export function* foxStormPart(fox: Fox): Run {
	const sim = fox.sim;
	const s = SPOTS.hearthDry;
	const m = fox.mover;
	const rm = sim.robot.mover;
	const door = PLACES.door;
	// The robot's way to its place is past the fox's: it goes first, the fox watches it go.
	const since = sim.time;
	while (sim.storm && sim.fireLit && fox.calm && rm.x > s.x - 0.8 && sim.time - since < 25) {
		if (!fox.gaze) fox.look([rm.x, 0.8, rm.z], 1.2);
		yield* fox.idleSit(0.6);
	}
	if (!sim.storm || !sim.fireLit || !fox.calm) return;
	if (Math.hypot(m.x - s.x, m.z - s.z) > 0.1) {
		yield* fox.rise();
		if (!fox.open(s) || !(yield* fox.goTo(s.x, s.z, s.face, 1.5))) {
			yield* fox.idleSit(1.5);
			return;
		}
		yield* fox.play('shake', 1.0);
	}
	fox.count('stormFire');
	yield* fox.settle('lie');
	fox.snug = true;
	let seen = sim.flashAt;
	let shiver = sim.time + 2 + 4 * fox.r();
	while (sim.storm && sim.fireLit && fox.calm) {
		if (sim.flashAt !== seen) {
			seen = sim.flashAt;
			fox.look([m.x + 1.5, 4, m.z - 2.5], 1.5);
		} else if (sim.time > shiver) {
			yield* fox.play('shiver', 0.9);
			shiver = sim.time + 4 + 6 * fox.r();
		} else if (!fox.gaze && fox.r() < 0.01) fox.look(fox.r() < 0.6 ? [door[0], door[1] - 0.4, door[2] + 0.4] : [rm.x, 0.9, rm.z], 2 + 2 * fox.r());
		yield;
	}
	fox.snug = false;
}
/** Sent to look at a place on the ground. */
export function* foxInvestigate(fox: Fox, x: number, z: number): Run {
	// (The nearest place to it that it can get to: not a pocket among the crates, not where the robot stands.)
	const p = fox.grid.reachable([fox.mover.x, fox.mover.z], x, z, fox.planDiscs(), 2.5);
	fox.count('sent');
	yield* fox.rise();
	yield* fox.play('alert', 0.4);
	fox.look([x, 0.1, z], 2.5);
	if (!p || !fox.plan(p[0], p[1], true)) {
		// Nowhere to go for it: a long look from where it stands.
		yield* fox.turnTo(headingOf(x - fox.mover.x, z - fox.mover.z));
		yield* fox.idleSit(1.6, 'stand');
		return;
	}
	if (yield* fox.goTo(p[0], p[1], null, 1.5)) {
		yield* fox.play('sniff', 2.0);
		yield* fox.idleSit(1.8);
	}
}
/** Steps out of the robot's way. */
export function* foxMakeWay(fox: Fox, to: P2): Run {
	fox.count('madeWay');
	yield* fox.goTo(to[0], to[1], null, 0.9);
	const rm = fox.sim.robot.mover;
	// Side on to the robot (whichever way round is the less turning), its head turned to watch it by: nose on to
	// it, its head would be back in the robot's way.
	const toIt = headingOf(rm.x - fox.mover.x, rm.z - fox.mover.z);
	const side = Math.abs(turnTo(fox.mover.h, toIt + Math.PI / 2)) < Math.abs(turnTo(fox.mover.h, toIt - Math.PI / 2)) ? toIt + Math.PI / 2 : toIt - Math.PI / 2;
	if (Math.abs(turnTo(fox.mover.h, side)) > 0.5) yield* fox.turnTo(side);
	fox.look([rm.x, 0.9, rm.z], 2);
	yield* fox.idleSit(1.5 + fox.r());
}
/** Rain: to the dry place at a trot, a shake, and down, curled round, to watch it. Out again when it stops. */
export function* foxShelterPart(fox: Fox): Run {
	const sim = fox.sim;
	const s = sim.dryPlace('fox');
	if (!s) {
		// Nothing to get under: it sits it out, ears back.
		yield* fox.idleSit(2);
		return;
	}
	if (Math.hypot(fox.mover.x - s.x, fox.mover.z - s.z) > 0.1) {
		yield* fox.rise();
		if (!fox.open(s) || !(yield* fox.goTo(s.x, s.z, s.face, 1.5))) {
			yield* fox.idleSit(2);
			return;
		}
	}
	fox.count('shelter');
	yield* fox.rise();
	yield* fox.play('shake', 1.1);
	yield* fox.settle('lie');
	fox.snug = true;
	while (sim.raining && fox.calm && !sim.isNight) {
		// Watching it come down.
		if (!fox.gaze && fox.r() < 0.02) fox.look([fox.mover.x + 2.5 - 3 * fox.r(), 0.2 + 1.2 * fox.r(), fox.mover.z + 2.5], 1.5 + 2 * fox.r());
		if (fox.r() < 0.0012) yield* fox.play('yawn', 1.9);
		else if (fox.r() < 0.003) yield* fox.play('shiver', 0.9);
		yield;
	}
	if (sim.raining) return;
	yield* fox.wait(0.8 + 1.5 * fox.r());
	fox.snug = false;
	yield* fox.settle('stand');
	yield* fox.play('stretch', 2.3);
	yield* fox.play('shake', 1.0);
	yield* foxReflect(fox);
}
/** To the edge of a puddle, to look at the fox in it. */
export function* foxReflect(fox: Fox): Run {
	const s = SPOTS.pool;
	if (!fox.calm || !fox.open(s) || !(yield* fox.goTo(s.x, s.z, s.face, 0.6))) return;
	fox.count('reflect');
	yield* fox.play('reflect', 3.4);
	yield* fox.idleSit(1.2);
}
export function* foxNightPart(fox: Fox): Run {
	const sim = fox.sim;
	// By the fire, at the robot's feet; under the tree if it rains; its old nest by the stove if the hearth is taken.
	const h = SPOTS.hearth;
	const byFire = !inWater(h.x, h.z, sim.wx.pool) && fox.open(h) && fox.plan(h.x, h.z, true) !== null;
	const s = (sim.raining ? sim.dryPlace('fox') : null) ?? (byFire ? h : SPOTS.nest);
	const at = Math.hypot(fox.mover.x - s.x, fox.mover.z - s.z) < 0.1;
	if (!at) {
		const far = Math.hypot(s.x - fox.mover.x, s.z - fox.mover.z);
		if (!fox.open(s) || !(yield* fox.goTo(s.x, s.z, null, far > 1.2 ? 1.4 : 0.62))) {
			yield* fox.idleSit(2);
			return;
		}
		// Round once, the way they do, before lying down.
		yield* fox.turnTo(s.face + 2.4);
		yield* fox.turnTo(s.face);
	}
	if (!sim.isNight) return;
	yield* fox.settle('lie');
	// (No time for a yawn if the night is half gone.)
	if (sim.night > 0.9 && sim.d < 49 && fox.r() < 0.6) yield* fox.play('yawn', 1.9);
	yield* fox.settle('curl');
	fox.asleep = true;
	fox.count('nightSleep');
	while (sim.isNight) yield;
	yield* fox.wakeUp();
}
/** Its part in the fire story: to its mark before the desk; up, the tail flicked back onto the terminal; round to the fire; the tail fluffed. */
export function* foxStoryPart(fox: Fox): Run {
	const st = fox.sim.story;
	const t = SPOTS.mark;
	while (st.phase === 'gather') {
		const at = Math.hypot(fox.mover.x - t.x, fox.mover.z - t.z) < 0.06;
		if (!at) {
			fox.ready = false;
			const far = Math.hypot(fox.mover.x - t.x, fox.mover.z - t.z);
			if (!(yield* fox.goTo(t.x, t.z, t.face, far > 2 ? 1.5 : 0.62))) yield* fox.wait(0.6);
			continue;
		}
		if (fox.posture !== 'sit') {
			yield* fox.turnTo(t.face);
			yield* fox.settle('sit');
		}
		fox.ready = true;
		const rm = fox.sim.robot.mover;
		if (!fox.gaze) fox.look([rm.x + 0.4, 0.75, rm.z], 1.2);
		yield;
	}
	if (st.phase !== 'run') return;
	fox.count('story');
	const rm = fox.sim.robot.mover;
	const door = PLACES.door;
	fox.hold('watchKeys');
	while (st.s < S.stand) yield;
	fox.rest();
	fox.posture = 'stand';
	fox.hold('tailTouch', S.catch - S.stand);
	// Its tail goes up first, a brush over its back, and comes down onto the button from above: reached straight
	// back at its own height, it would have the desk's end to go through.
	fox.tail.take(TAIL_UP, Math.round((S.touch - 0.5 - st.s) / DT));
	while (st.s < S.touch + 0.6) yield;
	// Up off the terminal again, and kept up while it turns.
	fox.tail.take(TAIL_UP, Math.round((S.catch + 1.5 - st.s) / DT));
	yield* fox.wait(0.15);
	// Round to the firebox: a few steps out from the desk's end first, to where a fox has room to turn (between
	// the desk and the lying drum its tail would sweep through both), then round.
	// (Side on to the eye, the head turned the rest of the way: seen from behind, its own tail would hide it.)
	fox.hold('watchFire');
	const out = SPOTS.markOut;
	const toDoor = headingOf(door[0] - out.x, door[2] - out.z) - 0.8;
	fox.mover.follow(
		[
			[out.x, out.z, fox.mover.h],
			[out.x, out.z, fox.mover.h + turnTo(fox.mover.h, toDoor)],
		],
		0.9,
	);
	while (st.s < S.catch + 0.2) yield;
	fox.hold('fluff');
	while (st.s < 6.3) yield;
	fox.hold('happy');
	const toRobot = headingOf(rm.x - fox.mover.x, rm.z - fox.mover.z) + 0.8;
	fox.turnVia(toRobot);
	while (st.s < 8.6) yield;
	fox.rest();
	yield* fox.settle('sit');
	st.foxDone = true;
	fox.look([rm.x, 0.9, rm.z], 2);
	yield* fox.idleSit(1.5);
}

function* thornPart(fox: Fox): Run {
	const sim = fox.sim;
	const sc = sim.scene;
	const th = sim.thorn;
	const m = fox.mover;
	const on = () => sim.scene.name === 'thorn' && fox.inScene === 'thorn';
	sc.phase = 'going';
	const g = sim.thornGrass();
	// (Into it, and turned there to face the way out it will limp: stung, it is out of the grass at once.)
	if (!g || !(yield* fox.goTo(g.x, g.z, headingOf(g.lick.x - g.x, g.lick.z - g.z), 1.25)) || !on()) return;
	th.paw = fox.r() < 0.5 ? 0 : 1;
	th.in = true;
	fox.sore = th.paw;
	fox.limpTo = 1;
	sc.phase = 'yelp';
	const Y = THORN.yelp;
	yield* fox.playBeats('thornYelp', Y.dur, [[Y.at, 'thorn_yelp', Y.long], [Y.shake, 'paw_shake', Y.shakeDur]]);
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
	if (Math.abs(Math.atan2(Math.sin(out - m.h), Math.cos(out - m.h))) > 0.3) yield* fox.turnTo(out);
	yield* fox.goTo(lick.x, lick.z, headingOf(a.x - lick.x, a.z - lick.z), THORN.limp.speed);
	if (!on()) return;
	yield* fox.settle('sit');
	yield* fox.playBeats('lickPaw', THORN.lick.dur, [[THORN.lick.at, 'paw_lick', THORN.lick.long]]);
	if (!on()) return;
	// On over to the robot on three legs, and sat before it, the paw held out.
	sc.phase = 'come';
	yield* fox.settle('stand');
	if (!(yield* fox.goTo(a.x, a.z, a.face, THORN.limp.speed)) || !on()) return;
	// (Squarely to the robot, as it was told where to stand: its last steps in may leave it a little round.)
	if (Math.abs(Math.atan2(Math.sin(a.face - m.h), Math.cos(a.face - m.h))) > 0.06) yield* fox.turnTo(a.face);
	yield* fox.settle('sit');
	fox.hold('pawOut');
	sc.phase = 'ask';
	th.asked = sim.time;
	let whimpers = 0;
	while (on() && (sc.phase === 'ask' || sc.phase === 'take' || sc.phase === 'pull' || sc.phase === 'wrap') && sim.time - th.asked < 30) {
		// (A whimper as it sits, and again now and then while the robot is not yet here.)
		const due = THORN.ask.whimper + whimpers * 7;
		if (sim.time - th.asked >= due && (whimpers === 0 || sc.phase === 'ask')) {
			sim.beat(fox, 'fox_whimper', THORN.ask.long, whimpers ? 0.7 : 1);
			whimpers++;
		}
		yield;
	}
	if (!on() || sc.phase !== 'done') return;
	fox.sore = null;
	yield* fox.settle('stand');
	yield* fox.playBeats('pawTest', THORN.test.dur, [[THORN.test.at, 'paw_test']]);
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
		if (!fox.open({ x, z }) || !fox.grid.path([m.x, m.z], [x, z], fox.planDiscs())) continue;
		if (!near || Math.hypot(x - m.x, z - m.z) < Math.hypot(near.x - m.x, near.z - m.z)) near = { x, z, face: headingOf(rm.x - x, rm.z - z) };
	}
	if (!on() || !near) return;
	if (Math.hypot(near.x - m.x, near.z - m.z) > 0.05) {
		if (!(yield* fox.goTo(near.x, near.z, near.face, 0.7))) return;
	} else if (Math.abs(turnTo(m.h, near.face)) > 0.3) yield* fox.turnTo(near.face);
	if (!on()) return;
	sc.phase = 'thank';
	yield* fox.until(() => rb.act === 'handLow' && rb.actT > 0.85, 5);
	if (!on()) return;
	yield* fox.playBeats('handLick', THORN.thanks.dur, [[THORN.thanks.at[0], 'hand_lick'], [THORN.thanks.at[1], 'hand_lick', 0, 0.7]]);
	sc.phase = 'after';
	yield* fox.play('happy', 1.4);
}
/** The bandage worn its while (`life`): sat, it takes it in its teeth, pulls it off, and drops it there (`Sim.thornTick`). */
export function* foxBandageOff(fox: Fox): Run {
	fox.count('bandageOff');
	yield* fox.settle('sit');
	yield* fox.play('bandagePull', THORN.off.dur);
}
/** How far the robot's hand on its back has soothed it (eased). */

export function* foxScenePart(fox: Fox, name: SceneName): Run {
	fox.inScene = name;
	fox.count(`scene ${name}`);
	if (name === 'pet') yield* askPart(fox);
	else if (name === 'comfort') yield* lowPart(fox);
	else if (name === 'greet') yield* greetPart(fox);
	else if (name === 'sleep') yield* sleepPart(fox);
	else if (name === 'visitor') yield* visitorPart(fox);
	else if (name === 'thorn') yield* thornPart(fox);
	else yield* firePart(fox);
	fox.hackled = false;
	fox.inScene = null;
}
function sceneOn(fox: Fox, name: SceneName): boolean {
	return fox.sim.scene.name === name;
}
/** To the robot at its keys: sits close and looks up, the tail sweeping the ground; a nudge at its leg; the hand. */
function* askPart(fox: Fox): Run {
	const sim = fox.sim;
	const sc = sim.scene;
	// (Once the robot is at its keys, and has typed a moment.)
	if (!(yield* fox.until(() => !sceneOn(fox, 'pet') || (sc.phase === 'typing' && sim.robot.act === 'type'), 14)) || !sceneOn(fox, 'pet')) return;
	// A look across at it, busy; and it makes up its mind.
	const rm = sim.robot.mover;
	fox.look([rm.x, 0.75, rm.z], 1);
	yield* fox.wait(0.5 + 0.5 * fox.r());
	if (!sceneOn(fox, 'pet')) return;
	const s = sim.sceneSpot('near', fox);
	if (!s) return;
	const far = Math.hypot(s.x - fox.mover.x, s.z - fox.mover.z);
	if (!(yield* fox.goTo(s.x, s.z, s.face, far > 1.8 ? 1.3 : 0.62)) || !sceneOn(fox, 'pet')) return;
	yield* fox.settle('sit');
	sc.phase = 'beg';
	yield* fox.playBeats('beg', BEG.dur, [[BEG.whine, 'fox_beg', BEG.whineDur]]);
	if (!sceneOn(fox, 'pet')) return;
	yield* fox.playBeats('nudge', NUDGE.dur, [[NUDGE.at[0], 'fox_nudge'], [NUDGE.at[1], 'fox_nudge', 0, NUDGE.second]]);
	sc.phase = 'nudged';
	fox.hold('beg');
	if (!(yield* fox.until(() => !sceneOn(fox, 'pet') || sc.phase === 'pet', 6)) || !sceneOn(fox, 'pet')) {
		yield* fox.playBeats('sigh', SIGH.dur, [[SIGH.told, 'fox_sigh', SIGH.long]]);
		return;
	}
	// The hand coming: still looking up at it; then eyes shut, head up into it.
	yield* fox.wait(LEAN.after);
	sim.beat(fox, 'fox_lean', LEAN.long);
	fox.hold('leanInto');
	yield* fox.until(() => !sceneOn(fox, 'pet') || sc.phase !== 'pet', 8);
	yield* fox.play('content', LEAN.content);
	// Then down at its feet a while, or off about its business.
	if (fox.r() < 0.65 && sceneOn(fox, 'pet')) {
		yield* fox.settle('lie');
		fox.snug = true;
		yield* fox.idleSit(5 + 4 * fox.r(), 'lie');
		fox.snug = false;
	}
}
/** Low: lies curled out by the cold hearth (or in the rain), sighing; the robot's hand; the head comes up and it presses close. */
function* lowPart(fox: Fox): Run {
	const sim = fox.sim;
	const sc = sim.scene;
	const m = fox.mover;
	const rm = sim.robot.mover;
	// (A few steps off the robot, in the open: across the clearing its walk over would take the scene, and in a
	// corner it would have nowhere to sit by it.)
	const s = sim.sceneSpot('low', fox);
	if (!s) return;
	// (A slow, low walk there.)
	fox.hold('sad');
	if (!(yield* fox.goTo(s.x, s.z, s.face, 0.42)) || !sceneOn(fox, 'comfort')) return;
	yield* fox.turnTo(s.face + 2.4);
	yield* fox.turnTo(s.face);
	fox.hold('sad');
	yield* fox.settle('lie');
	yield* fox.settle('curl');
	if (fox.posture !== 'curl') yield* fox.settle('lie');
	sc.phase = 'sad';
	sim.beat(fox, 'fox_sad', SAD.long);
	let next = sim.time + 1.6;
	const end = sim.time + 24;
	while (sceneOn(fox, 'comfort') && sc.phase === 'sad' && sim.time < end) {
		if (sim.time > next) {
			yield* fox.playBeats('sigh', SIGH.dur, [[SIGH.told, 'fox_sigh', SIGH.long]]);
			fox.hold('sad');
			next = sim.time + SAD.every + SAD.more * fox.r();
		}
		yield;
	}
	if (!sceneOn(fox, 'comfort') || sc.phase === 'sad') {
		yield* fox.wakeUp();
		return;
	}
	// The hand on its back: a moment, eyes closing; then the head comes up and it leans into the robot.
	yield* fox.wait(PRESS.after);
	fox.hold('press');
	yield* fox.settle('lie');
	sc.phase = 'press';
	sim.beat(fox, 'fox_press', PRESS.long);
	yield* fox.until(() => !sceneOn(fox, 'comfort') || sc.phase === 'release', 9);
	yield* fox.wait(0.6);
	fox.rest();
	yield* fox.settle('stand');
	yield* fox.play('shake', 1.0);
	yield* fox.play('happy', 1.5);
}
/** Of a morning: runs to the robot, all of its back end wagging; patted; a bounce. */

/**
 * A visitor's eyes in the dark (`Sim.visitor`): it sees them, stands, turns to them stiff and staring, hackles up,
 * tail low and bushed; growls, low; when they come nearer, one sharp bark, and it backs off to the robot (as foxes
 * do from a coyote) and stares on from there till they are gone; then a shake, and to the robot for a pat.
 */
function* visitorPart(fox: Fox): Run {
	const sim = fox.sim;
	const sc = sim.scene;
	const v = sim.visitor;
	const on = () => sceneOn(fox, 'visitor');
	const here = () => on() && sim.visitorHere;
	sc.phase = 'eyes';
	fox.look(sim.visitorLook(), VISITOR.notice + 0.5);
	yield* fox.wait(VISITOR.notice);
	if (!here()) return;
	if (fox.posture !== 'stand') yield* fox.settle('stand');
	const at = sim.visitorLook();
	yield* fox.turnTo(headingOf(at[0] - fox.mover.x, at[2] - fox.mover.z));
	if (!here()) return;
	sc.phase = 'hackles';
	fox.hackled = true;
	fox.voice('hackles', HACKLES.rise);
	fox.hold('hackles');
	yield* fox.wait(VISITOR.growl);
	if (!here()) return;
	sc.phase = 'growl';
	yield* fox.play('growl', GROWL.dur);
	fox.hold('hackles');
	// Nearer: a bark, and back to the robot.
	yield* fox.until(() => !here() || v.near > VISITOR.barkAt, 8);
	if (here()) {
		sc.phase = 'bark';
		yield* fox.play('bark', BARK.dur);
		sc.phase = 'back';
		const n = sim.sceneSpot('shelter', fox);
		if (n) yield* fox.goTo(n.x, n.z, n.face, 0.9);
		if (on()) sc.phase = 'by';
		fox.hold('hackles');
		yield* fox.until(() => !here(), 12);
	}
	if (!on()) return;
	// Gone: a long look after them, the fur going down; a shake.
	yield* fox.wait(0.9);
	fox.hackled = false;
	fox.rest();
	yield* fox.wait(0.5);
	yield* fox.play('shake', 1.0);
	// And to the robot for a pat, if it is not in reach already (by it, from the shelter).
	const rm = sim.robot.mover;
	const n = on() && Math.hypot(rm.x - fox.mover.x, rm.z - fox.mover.z) > VISITOR_REACH - 0.1 ? sim.sceneSpot('near', fox) : null;
	if (n && !(yield* fox.goTo(n.x, n.z, n.face, 0.62))) return;
	if (!on()) return;
	sc.phase = 'calm';
	yield* fox.until(() => !on() || sc.phase === 'done', 6);
	yield* fox.play('content', 1.5);
}
function* greetPart(fox: Fox): Run {
	const sim = fox.sim;
	const sc = sim.scene;
	const s = sim.sceneSpot('near', fox);
	if (!s || !(yield* fox.goTo(s.x, s.z, s.face, 1.7)) || !sceneOn(fox, 'greet')) return;
	sc.phase = 'here';
	sim.beat(fox, 'fox_wiggle', WIGGLE.long);
	fox.hold('wiggle');
	yield* fox.until(() => !sceneOn(fox, 'greet') || sc.phase === 'done', 7);
	yield* fox.play('happy', 1.4);
}
/** Nightfall: curls up against the robot's feet by the fire, and sleeps there till dawn. */
function* sleepPart(fox: Fox): Run {
	const sim = fox.sim;
	const sc = sim.scene;
	const rm = sim.robot.mover;
	// (The robot first: where it watched the fire, or its place by the firebox.)
	yield* fox.until(() => !sceneOn(fox, 'sleep') || (sc.phase === 'settled' && rm.still), 14);
	const s = sceneOn(fox, 'sleep') ? sim.sceneSpot('curl', fox) : null;
	if (!s || !(yield* fox.goTo(s.x, s.z, s.face + 0.5, 0.62)) || !sceneOn(fox, 'sleep')) return;
	// Round on the spot, and down, curled along its feet.
	yield* fox.turnTo(s.face);
	yield* fox.settle('lie');
	sim.beat(fox, 'fox_snuggle', SNUGGLE.long);
	yield* fox.settle('curl');
	fox.asleep = true;
	sc.phase = 'curl';
	fox.count('nightSleep');
	while (sim.isNight) yield;
	// It sleeps in: on past dawn until the robot has risen beside it and stretched, and a breath or two more.
	yield* fox.until(() => !sceneOn(fox, 'sleep') || sc.phase === 'morning', 12);
	yield* fox.wait(0.5 + 0.7 * fox.r());
	yield* fox.wakeUp();
}
/** The tail fire: sat in the dry grass, the tail sweeping behind it; it catches; a jump back; then sorry. */
function* firePart(fox: Fox): Run {
	const sim = fox.sim;
	const sc = sim.scene;
	const b = sim.blaze;
	const s = sim.sceneSpot('fire', fox);
	if (!s || !(yield* fox.goTo(s.x, s.z, s.face, 0.62)) || !sceneOn(fox, 'tailFire')) return;
	yield* fox.settle('sit');
	fox.fireAt = [s.x - Math.cos(s.face) * 0.42 + Math.sin(s.face) * 0.12, FLOOR + 0.05, s.z + Math.sin(s.face) * 0.42 + Math.cos(s.face) * 0.12];
	// (One act, held on as it catches: played and then held again it would start over, the tail let go for a step.)
	fox.hold('tailSweep');
	yield* fox.wait(TAIL_FIRE.sweep);
	// It catches where the tip lies.
	const tip = foxBones(fox.pose, fox.tailScratch).tailTip;
	b.x = tip[0];
	b.z = tip[2];
	b.lit = sim.time;
	b.out = -1e9;
	sim.beat(fox, 'tail_ignite');
	yield* fox.wait(TAIL_FIRE.grow);
	sim.beat(fox, 'fire_grow', TAIL_FIRE.growDur);
	// A sniff of smoke, a look round, and up and away from it.
	fox.look([b.x, 0.1, b.z], 3);
	yield* fox.wait(TAIL_FIRE.jump);
	sc.phase = 'fire';
	sim.beat(fox, 'fox_startle');
	const m = fox.mover;
	const ux = m.x - b.x;
	const uz = m.z - b.z;
	const ul = Math.hypot(ux, uz) || 1;
	const away = { x: m.x + (ux / ul) * 0.7, z: m.z + (uz / ul) * 0.7 };
	fox.posture = fox.posture === 'sit' ? 'stand' : fox.posture;
	fox.hold('startle');
	if (fox.open(away) && fox.grid.open(away.x, away.z)) yield* fox.goTo(away.x, away.z, headingOf(b.x - away.x, b.z - away.z), 2);
	fox.hold('fret');
	yield* fox.until(() => !sceneOn(fox, 'tailFire') || sc.phase === 'out', 30);
	if (!sceneOn(fox, 'tailFire')) return;
	yield* fox.wait(TAIL_FIRE.sorry);
	// Sheepish, to the robot's side (its left: the kettle is in its right hand).
	sim.beat(fox, 'fox_sheepish', TAIL_FIRE.sheepish);
	fox.hold('sheepish');
	const n = sim.sceneSpot('near', fox);
	if (n) yield* fox.goTo(n.x, n.z, n.face, 0.4);
	fox.hold('sheepish');
	sc.phase = 'sorry';
	yield* fox.until(() => !sceneOn(fox, 'tailFire') || sc.phase === 'forgiven', 7);
	yield* fox.play('content', 1.5);
}

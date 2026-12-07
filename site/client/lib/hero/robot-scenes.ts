/**
 * Standalone scene, weather, story, night, and errand routines for the robot, taking `r: Robot`.
 * Holds zero state of its own and adds zero fields to `Robot` so `state.ts`'s graph layout stays byte-identical.
 */
import { Math } from './dmath';
import { type V3, clamp, xform } from './math';
import { type P2, clear, dirOf, headingOf, solidDist, turnTo } from './nav';
import { ABONE, FX, POLE, RB, elbowAt, foxBones, robotBody, robotHead } from './rig';
import { DAY } from './sky';
import { THORN, VISITOR } from './foxacts';
import { ARM_BALLS, ARM_RS, HEAD_RS, SELF_GAP, armClear, armRoom, solidDist3, toLocal } from './body';
import { worksDue } from './projects';
import { PLACES } from './world';
import {
	DAWN,
	IDENT,
	KEY_BALL,
	PET_HAND,
	PET_HULL,
	PET_MARKS,
	PET_REACH,
	PET_ROOM,
	PLANT_REACH,
	ROBOT_ACTS,
	type Run,
	S,
	SPOTS,
	STORY_AT,
	type SceneName,
	THORN_AWAY,
	THORN_IN,
	THORN_SHORT,
	THORN_THANK,
	VISITOR_REACH,
	eyeSideRight,
	handSide,
	seenTurned,
} from './sim-types';
import type { Robot } from './robot';

export function* robotErrand(rob: Robot, which: 'gauge' | 'kettle' | 'puddle' | 'edge'): Run {
	const s = SPOTS[which];
	if (!rob.open(s) || !(yield* rob.goTo(s.x, s.z, s.face, 0.52))) {
		yield* rob.idle(0.8);
		return;
	}
	rob.count(which);
	if (which === 'gauge') {
		yield* rob.play('gaugeLook', 1.3);
		yield* rob.play('gaugeTap', 1.5);
		yield* rob.play('nod', 0.9);
	} else if (which === 'kettle') {
		yield* rob.play('kettlePeer', 1.6);
		yield* rob.play('kettleLid', 2.6);
		yield* rob.play('nod', 0.8);
	} else if (which === 'puddle') {
		yield* rob.play('peer', 2.4 + rob.r());
		yield* rob.play('wave', 1.3);
	} else {
		yield* rob.play('lookUp', 2.6 + rob.r());
		yield* rob.idle(0.8 + rob.r());
	}
}

export function* robotNightPart(rob: Robot): Run {
	const sim = rob.sim;
	if (!rob.down) {
		const s = SPOTS.firebox;
		const at = Math.hypot(rob.mover.x - s.x, rob.mover.z - s.z) < 0.1;
		// (Kept up by a story till the night is all but over, it waits for the light where it is: no walk to its
		// night place, nod and power-down that would end in the morning. Its walk about 0.6 m/s, with the turns.)
		if (!at && DAWN - sim.d < Math.hypot(rob.mover.x - s.x, rob.mover.z - s.z) / 0.6 + 4.5) {
			while (sim.isNight) yield;
			return;
		}
		if (!at && rob.open(s)) yield* rob.goTo(s.x, s.z, s.face, 0.5);
		if (!sim.isNight) return;
		yield* rob.play('nod', 0.8);
		yield* rob.play('powerDown', 2.6);
		rob.down = true;
		rob.count('powerDown');
	}
	// A new story wakes it by interrupting; otherwise it sleeps till dawn.
	while (sim.isNight) yield;
	yield* rob.rise();
	yield* rob.play('stretch', 1.5);
	// First thing: how did the pressure hold overnight? (Unless a beat of what it builds wants the morning.)
	if (!sim.raining && sim.story.phase === 'none' && rob.r() < 0.75 && !worksDue(sim)) {
		rob.last = 'gauge';
		yield* robotErrand(rob, 'gauge');
	}
}

/** Its part in the fire story: to the terminal, a struck key, the look at the fox, the turn to the fire, arms up. */
export function* robotStoryPart(rob: Robot): Run {
	const st = rob.sim.story;
	const t = SPOTS.terminal;
	yield* rob.rise();
	while (st.phase === 'gather') {
		const at = Math.hypot(rob.mover.x - t.x, rob.mover.z - t.z) < 0.06;
		if (!at) {
			rob.ready = false;
			if (!(yield* rob.goTo(t.x, t.z, t.face, 0.58))) yield* rob.wait(0.6);
			continue;
		}
		if (rob.mover.face === null && Math.abs(turnTo(rob.mover.h, t.face)) > 0.05) yield* rob.turnTo(t.face);
		rob.ready = true;
		yield* rob.typeFor(30, () => st.phase !== 'gather');
	}
	if (st.phase !== 'run') return;
	rob.count('story');
	const fox = rob.sim.fox.mover;
	const door = PLACES.door;
	rob.hold('storyKey', S.key + 0.45);
	while (st.s < S.key + 0.3) yield;
	rob.sim.newLine();
	rob.hold('toFox');
	while (st.s < S.touch) yield;
	// It starts back from the terminal as the spark leaves it, and comes round to the firebox to see it catch.
	// (Not square on: the fire is straight away from the eye, and a body turned part way shows its shoulders
	// and arms. And the steps back clear the stone straight below the door on the picture, where the fire lies
	// mirrored when there is water: `hidesFire`.)
	const a = SPOTS.back;
	const round = headingOf(door[0] - a.x, door[2] - a.z) - 0.55;
	if (rob.open(a)) rob.mover.sidle([a.x, a.z], round, 0.58);
	else rob.mover.turn(round);
	yield* rob.play('startle', 0.5);
	rob.hold('watch');
	while (st.s < S.catch + 0.25) yield;
	yield* rob.play('awe', S.cheer - S.catch - 0.25);
	rob.hold('cheer');
	while (st.s < 6.0) yield;
	rob.mover.turn(headingOf(fox.x - rob.mover.x, fox.z - rob.mover.z));
	while (st.s < 8.7) yield;
	yield* rob.play('nod', 0.9);
	rob.rest();
	// It stays to watch until the fire dies down: the day's one event (unless morning light is already up with a work beat waiting).
	rob.mover.turn(round + 0.25);
	while (st.phase === 'run' && st.s < S.settle + 1.2 && !rob.sim.isNight && !rob.sim.storm && !worksDue(rob.sim)) {
		if (!rob.gaze && rob.r() < 0.012) rob.look(rob.r() < 0.6 ? [door[0], door[1], door[2] + 0.5] : [fox.x, 0.4, fox.z], 1.5 + 2 * rob.r());
		yield;
	}
	st.robotDone = true;
	if (!rob.sim.isNight && !rob.sim.mirror && !worksDue(rob.sim) && (yield* rob.goTo(t.x, t.z, t.face, 0.5))) yield* rob.typeFor(2.5, () => false);
}
/**
 * Before it sets off: its head goes first to where it is going, and it sinks a little onto its feet; then the
 * body follows, the way round that sweeps nothing into the fox (`turnClear`). (Not the head first when a walk is
 * one of many in a hurry: the story's.)
 */

export function* robotStormPart(rob: Robot): Run {
	const sim = rob.sim;
	const s = SPOTS.firebox;
	const m = rob.mover;
	const door = PLACES.door;
	yield* rob.rise();
	if (Math.hypot(m.x - s.x, m.z - s.z) > 0.1 && (!rob.open(s) || !(yield* rob.goTo(s.x, s.z, s.face, 0.58)))) {
		yield* rob.idle(1);
		return;
	}
	rob.count('stormFire');
	let wipe = sim.time + 1.5 + 3 * rob.r();
	let seen = sim.flashAt;
	while (sim.storm && sim.fireLit && rob.calm) {
		if (sim.flashAt !== seen) {
			seen = sim.flashAt;
			rob.look([m.x + 1.5, 4.5, m.z - 2.5], 1.6);
		} else if (sim.time > wipe) {
			yield* rob.play('wipe', 1.8);
			wipe = sim.time + 5 + 6 * rob.r();
		} else if (!rob.gaze && rob.r() < 0.012) rob.look(rob.r() < 0.6 ? [door[0], door[1], door[2] + 0.5] : [sim.fox.mover.x, 0.3, sim.fox.mover.z], 2 + 2 * rob.r());
		yield;
	}
	if (!sim.storm && rob.calm) yield* rob.play('handOut', 1.9);
}
/** The first drops: it looks up, holds a hand out, and makes up its mind. */
export function* robotRainStart(rob: Robot): Run {
	rob.count('rainLook');
	rob.mover.halt();
	yield* rob.play('rainLook', 2.6);
	rob.sheltering = rob.r() < 0.6;
}
/** Stands in the dry under the machine's side until it stops, putting a hand out now and then to see. */
export function* robotShelterPart(rob: Robot): Run {
	const sim = rob.sim;
	const s = sim.dryPlace('robot');
	if (!s || !rob.open(s) || !(yield* rob.goTo(s.x, s.z, s.face, 0.6))) {
		rob.sheltering = false;
		return;
	}
	rob.count('shelter');
	let next = sim.time + 3 + 3 * rob.r();
	while (sim.raining && rob.calm && !sim.isNight) {
		if (sim.time > next) {
			yield* rob.play('handOut', 1.9);
			next = sim.time + 4 + 4 * rob.r();
		} else if (rob.r() < 0.003) yield* rob.play('wipe', 1.8);
		else if (rob.r() < 0.01) rob.look([rob.mover.x + 2 - 4 * rob.r(), 1.6 + rob.r(), rob.mover.z + 3], 1.5);
		yield;
	}
	if (!sim.raining) {
		yield* rob.play('handOut', 1.9);
		yield* rob.play('nod', 0.8);
	}
	rob.sheltering = false;
}
/**
 * The reader copied the line while the fire burns: a look their way (toward the eye) and a nod. Where it was
 * called (stopped on its way somewhere) is where it does it, unless that is a place no stand is chosen (`open`):
 * stopped crossing the fire's mirror image, it nodded there for four seconds.
 */

export function* robotScenePart(rob: Robot, name: SceneName): Run {
	rob.inScene = name;
	rob.count(`scene ${name}`);
	if (name === 'pet') yield* petPart(rob);
	else if (name === 'comfort') yield* comfortPart(rob);
	else if (name === 'greet') yield* greetPart(rob);
	else if (name === 'sleep') yield* sleepPart(rob);
	else if (name === 'visitor') yield* visitorPart(rob);
	else if (name === 'thorn') yield* thornPart(rob);
	else yield* dousePart(rob);
	rob.leadFox = null;
	rob.inScene = null;
}

/**
 * Turns so that (x, z) is `off` radians round to its right (or left), where that hand reaches it; for a pet
 * (`pet`), then steps to where its hand strokes the fox's head clear of it (`petStance`, which tests the pet's hand
 * places: a pat's are others).
 */
function* turnFor(rob: Robot, x: number, z: number, right: boolean, off: number, pet = false): Run {
	rob.laysNext = right ? 1 : 0;
	try {
		yield* turnForIn(rob, x, z, right, off, pet);
	} finally {
		rob.laysNext = -1;
	}
}
function* turnForIn(rob: Robot, x: number, z: number, right: boolean, off: number, pet: boolean): Run {
	const m = rob.mover;
	const h = headingOf(x - m.x, z - m.z) + (right ? off : -off);
	// (For a pet its arms come down from a tuck into the stroke: its hand rises from them, to wait over the head.)
	if (pet) {
		yield* rob.rise();
		yield* rob.turnClear(h, false, true);
	} else yield* rob.turnTo(h);
	const f = rob.sim.fox;
	if (!pet || x !== f.mover.x || z !== f.mover.z || !f.balls.length || f.mover.level !== m.level) return;
	const at = petStance(rob, right, off);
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
function petStance(rob: Robot, right: boolean, off: number): P2 | null {
	const m = rob.mover;
	const head = rob.sim.fox.balls[1];
	const side = right ? 1 : -1;
	const near = rob.sim.solids.filter((q) => q.h > 0.3 && solidDist(q, m.x, m.z) < 1.5);
	const fox = rob.sim.fox;
	const body = rob.pose ? robotBody(rob.pose) : null;
	if (!body) return null;
	const fb = foxBones(fox.pose, rob.foxBuf);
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
		if (rob.sweepGap(x, z, m.h, near) < PET_ROOM) return false;
		const ok = (px: number, pz: number) => rob.walkerFree(px, pz, m.h) && rob.barrelGap(px, pz) >= PET_ROOM;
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
function playing(rob: Robot, name: SceneName): boolean {
	return rob.sim.scene.name === name && rob.sim.fox.inScene === name;
}
/** What it does while it waits for the fox to get somewhere: works on at the keys if it is at them, else stands. */
function keepBusy(rob: Robot) {
	const t = SPOTS.terminal;
	if (Math.hypot(rob.mover.x - t.x, rob.mover.z - t.z) < 0.15 && rob.mover.still) rob.hold('type');
	else if (rob.act === 'type') rob.rest();
}
/** The fox at the desk, asking: it does not see it at first; the nudge stops it; a look down, a turn, a fuss. */
function* petPart(rob: Robot): Run {
	const sim = rob.sim;
	const sc = sim.scene;
	const on = () => playing(rob, 'pet');
	// To its keys first, if it is not at them.
	const t = SPOTS.terminal;
	if (Math.hypot(rob.mover.x - t.x, rob.mover.z - t.z) > 0.15 && (!rob.open(t) || !(yield* rob.goTo(t.x, t.z, t.face, 0.5)))) return;
	sc.phase = 'typing';
	while (on() && sc.phase !== 'nudged' && sim.time - sc.began < 24) {
		keepBusy(rob);
		yield;
	}
	if (!on() || sc.phase !== 'nudged') return;
	// The hands stop on the keys; the head turns down to it; a beat.
	yield* rob.playBeats('notice', 1.3, [[0.3, 'robot_notice']]);
	if (!on()) return;
	// (The hand on the eye's side, as it will face: from behind, a stroke is a back bent over nothing.)
	const f = sim.fox.mover;
	const right = handSide('pet', headingOf(f.x - rob.mover.x, f.z - rob.mover.z), 0.75) ?? rob.foxRight();
	yield* turnFor(rob, f.x, f.z, right, 0.75, true);
	rob.leadFox = right;
	sc.phase = 'pet';
	// (The hand up over its head waits there until the fox has ducked into it: it comes down onto a head already
	// down, not into one coming up.)
	const ducked = () => sim.rehearsing || sim.fox.act !== 'beg' && (sim.fox.act !== 'leanInto' || sim.fox.actT >= PET_HAND.ducked);
	yield* rob.playBeats('pet', ROBOT_ACTS.pet.dur, [[1.05, 'pet_start'], [1.35, 'pet_stroke'], [2.4, 'pet_stroke'], [3.45, 'pet_stroke'], [4.55, 'ear_scratch', 0.6]], { at: PET_HAND.waits, until: ducked, most: PET_HAND.most });
	sc.phase = 'after';
	sim.beat(rob, 'pet_end');
	rob.leadFox = null;
	// Back to its work; one look back at the fox before it starts again.
	yield* rob.turnTo(SPOTS.terminal.face);
	rob.hold('type');
	yield* rob.wait(1.4);
	rob.look([sim.fox.mover.x, 0.45, sim.fox.mover.z], 1.2);
	yield* rob.play('glance', 1.6);
}
/** The fox lying low: it sees it from where it is, comes over carefully, settles by it with a hand on its back. */
function* comfortPart(rob: Robot): Run {
	const sim = rob.sim;
	const sc = sim.scene;
	const on = () => playing(rob, 'comfort');
	let since = -1;
	while (on() && sim.time - sc.began < 30) {
		if (sc.phase === 'sad') {
			if (since < 0) since = sim.time;
			// (A few breaths before it sees: it is working.)
			if (sim.time - since > 2.2) break;
		}
		keepBusy(rob);
		yield;
	}
	if (!on() || since < 0) return;
	const fm = sim.fox.mover;
	rob.rest();
	rob.look([fm.x, 0.3, fm.z], 2.4);
	yield* rob.playBeats('notice', 1.6, [[0.25, 'robot_notice']]);
	const s = sim.sceneSpot('comfort', rob);
	if (!on() || !s) return;
	sim.beat(rob, 'robot_come');
	if (!(yield* rob.goTo(s.x, s.z, null, 0.42)) || !on()) return;
	const back = foxBack(rob);
	// (With the hand on the eye's side as it will stand: its right, unless only its left is. Its place was chosen so
	// that one is; should the fox have shifted since so that neither is, the hand on the eye's side as it faces it.)
	const to = headingOf(back[0] - rob.mover.x, back[2] - rob.mover.z);
	const right = handSide('comfort', to, 1.0) ?? eyeSideRight(to);
	yield* turnFor(rob, back[0], back[2], right, 1.0);
	rob.leadFox = right;
	sc.phase = 'touch';
	yield* rob.playBeats('comfort', ROBOT_ACTS.comfort.dur, [[1.4, 'comfort_touch', 4]]);
	sc.phase = 'release';
	sim.beat(rob, 'comfort_end');
	rob.leadFox = null;
	yield* rob.play('nod', 0.8);
}
/**
 * The thorn: called by the fox's yelp (`Sim.thornCall`, once what it was doing is done). It sees it limping, comes
 * to where it will stand at the paw as the fox comes over, and once it sits holding the paw out bows to it, takes it in one hand, pulls the thorn with the other's tips
 * and flicks it away, winds the strip round it, and lets go; it watches the fox try the paw, and holds a hand
 * down to it when it comes back.
 */
function* thornPart(rob: Robot): Run {
	const sim = rob.sim;
	const sc = sim.scene;
	const th = sim.thorn;
	const on = () => playing(rob, 'thorn');
	const fm = sim.fox.mover;
	rob.rest();
	rob.look([fm.x, 0.35, fm.z], 2.4);
	yield* rob.playBeats('notice', 0.9, [[0.25, 'robot_notice']]);
	// To where it will stand at the paw, as the fox comes (from where it will sit); then, the paw held out, set right to it.
	const off = () => {
		// (Nowhere to stand at it: the fox works it out by itself.)
		if (on()) sc.phase = 'off';
	};
	const s = on() ? sim.thornStand() : null;
	if (!s) return off();
	sim.beat(rob, 'robot_come');
	if (!(yield* rob.goTo(s.x, s.z, s.face, 0.42)) || !on()) return off();
	const fox = sim.fox;
	while (on() && (sc.phase === 'limp' || sc.phase === 'come' || fox.act !== 'pawOut' || fox.actT < 0.9)) {
		rob.look([fm.x, 0.3, fm.z], 0.3);
		yield;
	}
	const s2 = on() && sc.phase === 'ask' ? sim.thornStand() : null;
	if (!s2) return off();
	if (Math.hypot(s2.x - rob.mover.x, s2.z - rob.mover.z) > 0.15 && (!(yield* rob.goTo(s2.x, s2.z, s2.face, 0.3)) || !on())) return off();
	if (Math.abs(Math.atan2(Math.sin(s2.face - rob.mover.h), Math.cos(s2.face - rob.mover.h))) > 0.05) yield* rob.turnTo(s2.face);
	// (Side on to the eye, `sideOn`: the hand on the eye's side holds the leg from under it, so the paw is seen over it;
	// the other works at the pad from its far side, over it on the picture, and flicks the thorn away out there.)
	rob.leadFox = eyeSideRight(rob.mover.h);
	// (Its holding hand's arm short of every place on the leg clear of it (`thornHold`), bowed to it from here as it
	// will be (`thornBowed`): one step in toward the paw, by about that much, where there is room for it. Bowed, its
	// arm gets nearer the leg's top, up from the pad: the leg is then lower in its body's frame, under its shoulder.)
	const ls = rob.leadFox ? 1 : -1;
	const bowed = rob.thornBowed(ls);
	const hold = bowed ? rob.thornHold(ls, bowed) : null;
	if (hold && hold.short > THORN_SHORT) {
		const m = rob.mover;
		const step = Math.min(1.5 * hold.short, THORN_IN);
		yield* rob.goTo(m.x + Math.cos(m.h) * step, m.z - Math.sin(m.h) * step, m.h, 0.2);
		if (!on()) return;
	}
	rob.thornAt = hold ? hold.at : 0;
	rob.thornOff = hold ? hold.off : 0;
	sc.phase = 'take';
	yield* rob.playBeats('pawTake', ROBOT_ACTS.pawTake.dur, [[THORN.take.at, 'paw_take']]);
	if (!on()) return;
	sc.phase = 'pull';
	yield* rob.playBeats('thornPull', ROBOT_ACTS.thornPull.dur, [[THORN.pull.tug, 'thorn_pull']]);
	if (!on()) return;
	sc.phase = 'wrap';
	yield* rob.playBeats('bandageWrap', ROBOT_ACTS.bandageWrap.dur, [[THORN.wrap.at, 'bandage_wrap', THORN.wrap.long]]);
	th.wrap = 1;
	th.worn = true;
	th.offAt = sim.time + THORN.wear + THORN.more * rob.r();
	yield* rob.play('pawLet', ROBOT_ACTS.pawLet.dur);
	rob.leadFox = null;
	sc.phase = 'done';
	// It watches it try the paw and go off on it; it comes back to it: a hand held down to it.
	const done = sim.time;
	while (on() && sc.phase !== 'thank' && sim.time - done < 12) {
		rob.look([fm.x, 0.3, fm.z], 0.3);
		yield;
	}
	if (!on() || sc.phase !== 'thank') return;
	rob.leadFox = rob.foxRight();
	yield* rob.play('handLow', ROBOT_ACTS.handLow.dur);
	rob.leadFox = null;
	yield* rob.play('nod', 0.8);
}
/** The thorn's sore paw, its pad (or `at` in the leg's lower bone); in a rehearsal (no fox), where a fox would hold it out before it, over the ground it stands on. */

/** The fox's back, over its chest and belly: where a hand rests on it. */
function foxBack(rob: Robot): V3 {
	foxBones(rob.sim.fox.pose, rob.foxBuf);
	const c = rob.foxBuf[ABONE.foxChest];
	const b = rob.foxBuf[ABONE.foxBelly];
	return [(c[12] + b[12]) / 2, (c[13] + b[13]) / 2, (c[14] + b[14]) / 2];
}
/** Of a morning: the fox comes running; it turns to it and pats its head. */
function* greetPart(rob: Robot): Run {
	const sim = rob.sim;
	const sc = sim.scene;
	const on = () => playing(rob, 'greet');
	const fm = sim.fox.mover;
	while (on() && sc.phase !== 'here' && sim.time - sc.began < 10) {
		rob.look([fm.x, 0.45, fm.z], 0.3);
		yield;
	}
	if (!on() || sc.phase !== 'here') return;
	yield* rob.playBeats('notice', 0.7, []);
	const right = handSide('pat', headingOf(fm.x - rob.mover.x, fm.z - rob.mover.z), 0.75) ?? rob.foxRight();
	yield* turnFor(rob, fm.x, fm.z, right, 0.75);
	rob.leadFox = right;
	sc.phase = 'pat';
	yield* rob.playBeats('pat', ROBOT_ACTS.pat.dur, [[0.95, 'greet_pat'], [1.6, 'greet_pat']]);
	sc.phase = 'done';
}
/**
 * Nightfall: a few steps to a place with room for a fox at its feet (`bedSpot`), facing the fire; the fox curls
 * up against its feet; a hand on it, and it powers down there with it. At dawn it wakes first, stretches, and
 * looks down at the fox still asleep before it goes about its day.
 */
function* sleepPart(rob: Robot): Run {
	const sim = rob.sim;
	const sc = sim.scene;
	const m = rob.mover;
	const on = () => playing(rob, 'sleep');
	const s = sim.bedSpot();
	if (!s || (Math.hypot(m.x - s.x, m.z - s.z) > 0.1 && !(yield* rob.goTo(s.x, s.z, s.face, 0.6)))) return;
	if (!on()) return;
	sc.phase = 'settled';
	const fm = sim.fox.mover;
	while (on() && sc.phase !== 'curl' && sim.time - sc.began < 18) {
		rob.look([fm.x, 0.3, fm.z], 0.3);
		yield;
	}
	if (on() && sc.phase === 'curl') {
		yield* rob.playBeats('notice', 1.2, []);
		// A turn on the spot to it, the hand on the eye's side toward it: reached for round its own side, the hand would
		// go wide, into whatever stands there.
		const back = foxBack(rob);
		const to = headingOf(back[0] - m.x, back[2] - m.z);
		yield* turnFor(rob, back[0], back[2], handSide('goodnight', to, 0.9) ?? eyeSideRight(to), 0.9);
		rob.leadFox = rob.foxRight();
		sc.phase = 'touch';
		yield* rob.playBeats('goodnight', ROBOT_ACTS.goodnight.dur, [[1.3, 'goodnight_touch', 1.6]]);
		sc.phase = 'night';
		rob.leadFox = null;
	}
	if (!sim.isNight) return;
	yield* rob.play('powerDown', 2.6);
	rob.down = true;
	rob.count('powerDown');
	if (!on()) return;
	while (sim.isNight) yield;
	sim.sceneDay.slept = Math.floor((sim.time - DAWN) / DAY);
	yield* rob.rise();
	// Its stretch stirs the fox; it looks down at it as it wakes, a moment longer than a glance.
	sc.phase = 'morning';
	yield* rob.play('stretch', 1.5);
	if (!on()) return;
	rob.look([fm.x, 0.25, fm.z], 2.2);
	yield* rob.wait(2.2);
}
/**
 * A visitor in the dark: it works on till the fox growls; a look down at it, then round the way it stares, and it
 * watches the dark; once the fox has come back to its side (or a while after its bark), its lamps turned up and
 * held on what is out there (`lamp`; `Sim.visitor` `lampOn`) till it is gone; and a pat for the fox once it has
 * shaken it off.
 */
function* visitorPart(rob: Robot): Run {
	const sim = rob.sim;
	const sc = sim.scene;
	const v = sim.visitor;
	const on = () => playing(rob, 'visitor');
	const roused = () => sc.phase === 'growl' || sc.phase === 'bark' || sc.phase === 'back' || sc.phase === 'by';
	while (on() && !roused() && sim.visitorHere) {
		keepBusy(rob);
		yield;
	}
	if (!on() || !sim.visitorHere) return;
	rob.rest();
	yield* rob.playBeats('notice', 0.9, [[0.25, 'robot_notice']]);
	if (!on()) return;
	const at = sim.visitorLook();
	rob.look(at, 2);
	if (sim.visitorHere) yield* rob.turnTo(headingOf(at[0] - rob.mover.x, at[2] - rob.mover.z));
	const since = sim.time;
	while (on() && sim.visitorHere && sc.phase !== 'by' && sim.time - since < 7) {
		rob.look(sim.visitorLook(), 0.3);
		yield;
	}
	if (!on()) return;
	if (sim.visitorHere) {
		v.lampOn = true;
		sim.beat(rob, 'robot_lamp', VISITOR.lampUp);
		rob.hold('lamp');
		yield* rob.until(() => !on() || !sim.visitorHere, 14);
		rob.rest();
	}
	if (!on()) return;
	// It watches the dark a moment more, then the fox.
	const fm = sim.fox.mover;
	yield* rob.wait(0.6);
	rob.look([fm.x, 0.4, fm.z], 3);
	if (!(yield* rob.until(() => !on() || sc.phase === 'calm', 10)) || !on()) return;
	if (Math.hypot(fm.x - rob.mover.x, fm.z - rob.mover.z) > VISITOR_REACH) return;
	const right = handSide('pat', headingOf(fm.x - rob.mover.x, fm.z - rob.mover.z), 0.75) ?? rob.foxRight();
	yield* turnFor(rob, fm.x, fm.z, right, 0.75);
	rob.leadFox = right;
	sc.phase = 'pat';
	yield* rob.playBeats('pat', ROBOT_ACTS.pat.dur, [[0.95, 'visitor_pat'], [1.6, 'visitor_pat']]);
	sc.phase = 'done';
}
/** The tuft alight: a start, the kettle, the fire put out; then a look at the fox, and a forgiving pat. */
function* dousePart(rob: Robot): Run {
	const sim = rob.sim;
	const sc = sim.scene;
	const b = sim.blaze;
	const on = () => playing(rob, 'tailFire');
	while (on() && sc.phase !== 'fire' && sim.time - sc.began < 30) {
		keepBusy(rob);
		yield;
	}
	if (!on() || sc.phase !== 'fire') return;
	rob.rest();
	rob.look([b.x, 0.25, b.z], 2.4);
	yield* rob.playBeats('alarm', 0.9, [[0.12, 'robot_alarm']]);
	// To the kettle as fast as it can waddle.
	const k = SPOTS.kettle;
	if (!(yield* rob.goTo(k.x, k.z, k.face, 0.62))) return;
	yield* rob.playBeats('kettleGrab', 1.2, [[0.7, 'kettle_grab']]);
	const d = sim.sceneSpot('douse', rob);
	if (d && (yield* rob.goTo(d.x, d.z, headingOf(b.x - d.x, b.z - d.z), 0.62))) {
		yield* rob.playBeats('douse', ROBOT_ACTS.douse.dur, [[0.95, 'douse'], [1.05, 'steam', 2.5]]);
		sc.phase = 'out';
		const fm = sim.fox.mover;
		rob.look([fm.x, 0.4, fm.z], 2.5);
		yield* rob.wait(1.2);
		if ((yield* rob.until(() => !on() || sc.phase === 'sorry', 9)) && on()) {
			// (The kettle is in its right hand: the left pats.)
			// (Turned so far round to the fox that the pat shows: at the first of these turns that is in `turned` with
			// the left on the eye's side, or failing that in `turned`; with none, a look is all it gets.)
			const to = headingOf(fm.x - rob.mover.x, fm.z - rob.mover.z);
			const offs = [0.75, 0.45, 1.05];
			const off = offs.find((o) => seenTurned('pat', to - o) && !eyeSideRight(to - o)) ?? offs.find((o) => seenTurned('pat', to - o));
			rob.leadFox = false;
			if (off !== undefined) {
				yield* turnFor(rob, fm.x, fm.z, false, off);
				yield* rob.playBeats('pat', ROBOT_ACTS.pat.dur, [[0.95, 'forgive_pat'], [1.6, 'forgive_pat']]);
			} else yield* rob.wait(1.4);
			sc.phase = 'forgiven';
			rob.leadFox = null;
		}
	}
	yield* robotReturnKettle(rob);
}
/** The kettle back on the stove. */
export function* robotReturnKettle(rob: Robot): Run {
	const k = SPOTS.kettle;
	if (!(yield* rob.goTo(k.x, k.z, k.face, 0.5))) {
		yield* rob.wait(1);
		return;
	}
	yield* rob.playBeats('kettlePut', 1.2, [[0.75, 'kettle_back']]);
}

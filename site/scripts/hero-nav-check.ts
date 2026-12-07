/**
 * The proof that the robot and the fox of "First fire" never walk through anything: the behaviour simulation
 * (client/lib/hero/behave.ts) run headless (no GPU, no page) for many simulated minutes over several seeds, at the
 * simulation's own step (1/60 s), with presses, pokes, ground clicks, a wandering pointer and the visit's weather
 * thrown at it. Every step, for each of the two, it asserts:
 *
 *   overlap    its body circle is clear of every footprint (world.ts `SOLIDS`, the exact distance, nav.ts `solidDist`)
 *   apart      the two body circles do not overlap
 *   bounds     it is inside the walkable ground (`WALK`: the clearing, and the meadow up to the left of it)
 *   teleport   it moved no further than its top speed allows
 *   slide      a foot that is down stays where it was put down (the soles' places come from the same skeleton
 *              functions the picture uses, rig.ts): no more than `SLIDE` metres of drift while planted
 *   snap       no part jumps: the body's, head's and hands' bones move no more than `SNAP` metres in a step,
 *              over and above what the whole walker moved
 *   pierce     no part of its body is more than `PIERCE` (5 mm) into anything: the balls of its real skeleton as
 *              posed and solved that step (body.ts `foxParts`, `robotParts`: nose, muzzle, skull, chest, hips, every
 *              part of the tail, paws; barrel, head, upper arms, forearms, hands, shoes) against every solid at its
 *              height, the ground, and the other one's parts
 *   feet       a planted foot's sole is within `PIERCE` of the ground under it (slab tops, the path, pool floors)
 *   stuck      the fire story, once asked for, is not abandoned (both reach their marks)
 *   gave up    no more than `GIVE_UP` walk in half an hour is given up for want of a way
 *   roamed     the fox out exploring (behave.ts `Fox.explore`) comes home: never up the meadow (outside the old
 *              clearing, `MEADOW`) for more than `ROAM` seconds at a time, nor while the fire story plays
 *   sent       the fox sent off exploring to each of the places worth finding (world.ts `FINDS`) in turn, of a dry
 *              morning (behave.ts `Fox.explore`), from wherever it is then, nobody touching anything: it gets there,
 *              and every check above holds on the way there and home, and through the fire story after; and sent up
 *              onto the machine's top (`Fox.roofOuting`, jump by jump, world.ts `HOPS`): it gets up there and is
 *              back down on the ground by the run's end
 *   flight     in the air between two levels (behave.ts `Mover.hop`) every part of the fox keeps out of what stands
 *              on the level it lands on as on the one it left, and out of the top of each (the ground, the drum's
 *              lid, the catwalk's deck, the roof's plate: world.ts `TOP_DEPTH` thick); the checks above that see it from above
 *              (overlap, bounds) wait till it lands
 *   edge       a planted paw up on the machine is on the place it stands on (world.ts `SURFACES`), not over its edge
 *   finds      over the run of seeds (10 minutes each or more), the fox went exploring of its own accord at all
 *   climbed    up on the machine (behave.ts `Fox.roofOuting`) it is down again within `UP` seconds and before the
 *              fire story plays; over the run of seeds (10 minutes each or more), it went up of its own accord at all
 *   meadow     before anything walks, the way to every find from every fox spot keeps `MEADOW_ROOM` beyond the
 *              fox's body: nothing set down up the meadow may narrow it to a squeeze
 *   walk back  before anything walks, from every place on the ground the fox's body fits, within reach of the yard's
 *              open cells (nav.ts `Grid.snap`'s 1.2 m), there is a way to the hearth: no pocket of open cells nearer
 *              than the yard holds it there
 * and it fails (exit 1) if any seed breaks any of them, printing for each kind of breach how many steps broke it and
 * where and when the first was.
 *
 *   bun scripts/hero-nav-check.ts                          30 minutes each of seeds 1..4
 *   bun scripts/hero-nav-check.ts --minutes 5 --seeds 7,8
 *   bun scripts/hero-nav-check.ts --plant desk             leave one footprint out of what the walkers know: must FAIL
 *   bun scripts/hero-nav-check.ts --plant narrow           routes, goals and standing places planned for a circle, as
 *                                                          they once were: must FAIL on every seed (the whole-body plan
 *                                                          is what keeps the muzzle and the tail out of things)
 *   bun scripts/hero-nav-check.ts --plant tail             the tail made to ignore solids: must FAIL
 *   bun scripts/hero-nav-check.ts --plant pocket           a path's ends snapped each to its nearest open cell,
 *                                                          whatever stretch of cells that is in: `walk back` must FAIL
 *   bun scripts/hero-nav-check.ts --plant self             the robot's arms not kept out of its own body, and its
 *                                                          stretch straight up over its head: the sweep must FAIL
 *   bun scripts/hero-nav-check.ts --scene thorn@200 --minutes 5 --seeds 1
 *                                                          those scenes asked for, as hero-timeline.ts `--scene` asks
 *   bun scripts/hero-nav-check.ts --weather storm          that weather the whole run (the fire story every minute)
 *   bun scripts/hero-nav-check.ts --spans explore,atFind  each outing (or any Fox run named) printed as it ends, to
 *                                                          place a failure's second in what the fox was doing
 *   bun scripts/hero-nav-check.ts --why                    with each breach, what the two were doing; and where the
 *                                                          steps inside something and the feet off the ground went
 *   bun scripts/hero-nav-check.ts --trace 2:290:290.5:1    one seed between two seconds, for looking into a moment:
 *                                                          the fox's state every n-th step (the last number; 6 if
 *                                                          left out), and with 1 the tail's solver, 2 / 3 the robot's
 *                                                          left / right arm, 4 the fox's head, 5 its feet (7: every
 *                                                          step), 6 who refuses whom when the two stand in each
 *                                                          other's way
 *   bun scripts/hero-nav-check.ts --map /tmp/nav.png       also draw the top-down picture: the grid (shut cells for
 *                                                          the robot dark, for the fox lighter), the footprints, the
 *                                                          puddles, the named spots with their facings, and the first
 *                                                          minutes of both walkers' tracks (needs ImageMagick)
 *   bun scripts/hero-nav-check.ts --send roof              only the sent outings named (finds, or roof), each on its
 *                                                          own seed as in the full run: the short loop for one of them
 *   --fair   no weather;  --quiet   one line a seed
 */
// (engine.ts first: world.ts and shaders.wgsl.ts import each other through it, and entered at world.ts the shader
// module runs before `POOLS` exists.)
import '../client/lib/hero/engine';
import { cameraAxes } from '../client/lib/hero/frames';
import { DT, Fox, ROBOT_ACTS, type Rehearsed, type Robot, S, SPOTS, STORY_AT, Sim, type SimInput, arcY, askedScenes, groundAt, hidesFire, seenTurned } from '../client/lib/hero/behave';
import { type M4, type V3, rng } from '../client/lib/hero/math';
import { CELL, Grid, nearest, pathLength, within } from '../client/lib/hero/nav';
import { ABONE, FX, RB, foxBones, robotBones } from '../client/lib/hero/rig';
import { DAY, type Spell, weatherAt } from '../client/lib/hero/sky';
import { BARREL_R, FOX_FEET, FOX_TRUNK, bodySolids, foxParts, foxRoom as spineRoom, handShown, robotParts, robotSelf, solidDist3 } from '../client/lib/hero/body';
import { layWorld } from '../client/lib/hero/scene';
import { fillOf } from '../client/lib/hero/water';
import { FINDS, type FindName, type Level, POOLS, SOLIDS, SURFACES, TOP_DEPTH, WALK, topAt } from '../client/lib/hero/world';
import { heavyProcess } from './heavy';
import { WORKS_ACTS } from '../client/lib/hero/projects';

// One of the Mac's heavy slots while this runs (none more when a run that holds one started it): scripts/heavy.ts.
await heavyProcess('hero-nav-check');

const arg = (name: string): string | undefined => {
	const i = process.argv.indexOf(`--${name}`);
	return i < 0 ? undefined : (process.argv[i + 1] ?? '');
};
const has = (name: string) => process.argv.includes(`--${name}`);
const MINUTES = Number(arg('minutes') ?? 30);
const SEEDS = (arg('seeds') ?? '1,2,3,4').split(',').map(Number);
const PLANT = arg('plant');
const MAP = arg('map');
const FAIR = has('fair');
const TRACE = arg('trace')?.split(':').map(Number);
/** No part of either body may be further than this into a solid, the ground or the other one, in any step; and a planted foot no further than this off the ground under it. */
const PIERCE = 0.005;
/** --weather storm (or rain, fog...): that weather the whole run. */
const FORCE = arg('weather') as Spell['force'];
const QUIET = has('quiet');
/** --send roof,log: only those sent outings (the `sent` check), nothing else. */
const SEND_ONLY = arg('send')?.split(',');

/** A planted foot may drift this far from where it was put down (the leg's reach pulling it), and no further. */
/** Walks either may give up in half an hour (no way, or stopped four times on the way) before the check fails. */
const GIVE_UP = 1;
const WHY = process.argv.includes('--why');
/**
 * --spans explore,atFind: each call of those Fox methods (its runs: generators) printed as it ends, with its first
 * argument, the seconds it ran and where the fox ended up, to set beside a failure's time (which outing it fell in).
 */
for (const name of arg('spans')?.split(',') ?? []) {
	const proto = Fox.prototype as unknown as Record<string, (...a: unknown[]) => Generator<unknown, unknown, unknown>>;
	const f = proto[name];
	if (typeof f !== 'function') throw new Error(`--spans: Fox has no method ${name}`);
	proto[name] = function* (this: { sim: Sim; mover: { x: number; z: number } }, ...a: unknown[]) {
		const t0 = this.sim.time;
		try {
			return yield* f.apply(this, a);
		} finally {
			console.log(`  span ${name}(${a[0] ?? ''}) ${t0.toFixed(1)}..${this.sim.time.toFixed(1)} s, ending at (${this.mover.x.toFixed(2)}, ${this.mover.z.toFixed(2)})`);
		}
	};
}
const SLIDE = 0.012;
/** No bone of the body, the head or a hand may move further than this in one step, beyond its walker's own step (3.6 m/s: a leap leaves the ground at 2); the ends of the long levers (the tail's tip, the hands) twice that. */
const SNAP = 0.06;
const EPS = 1e-6;
/** The old clearing's far edges: left of `x` or behind `z` the fox is up the meadow, out exploring. */
const MEADOW = { x: -7.4, z: -1.25 };
/** The longest it may stay up the meadow at a time (two finds, the trails to them and the way back down), seconds. */
const ROAM = 70;
/** What the way to each find keeps beyond the fox's body (the `meadow` check). */
const MEADOW_ROOM = 0.1;
/** How often each find was reached, over all the seeds. */
const FOUND = new Map<string, number>(Object.keys(FINDS).map((k) => [k, 0]));
/** The fox's outings up the meadow over all the seeds. */
let TRIPS = 0;
/** The longest the fox may be up on the machine at a time (up, its round of the roof, down), seconds. */
const UP = 60;
/** The fox's outings up the machine over all the seeds, and how often it got to the roof, peered down, sunned. */
const CLIMBS = { climb: 0, roof: 0, peer: 0, sun: 0 };
/**
 * A sent outing (the `sent` check): from the first moment after `SEND_AT` that both are awake and out of the story, of
 * a dry morning, light (`Sim.night` under 0.2, as `Fox.mayRoam` asks), with the time for it before the gathering, the
 * robot about its machine (within 3 m of its keys; anywhere, for the roof, as the fox goes up of its own accord). A
 * night scene still running on past dawn is called off by it (both interrupted: `Sim.direct` then ends it), so the send
 * does not hang on how long other lanes' scenes last. The robot stands where it is meanwhile (`Robot.idle`, `SEND_IDLE`
 * seconds), so that what is checked is the fox's own way there and back (the two meeting on the way is the seeds'
 * part); the run lasts `SEND_MINUTES`, and `SEND_AFTER` seconds past the send at least, through the fire story after.
 */
const SEND_AT = 60;
const SEND_MINUTES = 5;
const SEND_AFTER = 150;
/** Where the fox is sent: a find, or up onto the machine's top. */
type Target = FindName | 'roof';
/** How much of the day must be left to send it (seconds before the gathering): the machine's top asks for more. */
const SEND_LEFT = { find: 22, roof: 26 };
/** The seeds the outings are sent on, by turns (fixed: the moment each is sent is part of what is checked). */
const SEND_SEEDS = [1, 2];
const SEND_IDLE = 40;

// The clearing as the page lays it (the crowns give the shelter the two look for in rain).
layWorld();

type Fail = { seed: number; time: number; who: string; what: string; detail: string; steps: number };
type Track = { robot: [number, number][]; fox: [number, number][] };

function run(seed: number, track: Track | null, send: Target | null = null): { fails: Fail[]; stats: Record<string, number | string> } {
	const FAULT = PLANT === 'tail' || PLANT === 'narrow' || PLANT === 'self' ? PLANT : null;
	// (`pocket` is the walk back rule's, before anything walks.)
	const footprint = PLANT && !FAULT && PLANT !== 'pocket' ? PLANT : null;
	const known = footprint ? SOLIDS.filter((s) => s.name !== footprint) : SOLIDS;
	if (footprint && known.length === SOLIDS.length) throw new Error(`no footprint is named ${PLANT}: ${[...new Set(SOLIDS.map((s) => s.name))].join(', ')}`);
	const sim = new Sim(seed, known);
	if (FAULT) sim.fault(FAULT);
	// (A scene asked for in the seeds' runs; not in a send's, which it would cut across.)
	if (arg('scene') && !send) sim.asked = askedScenes(arg('scene') ?? '');
	const solids3 = bodySolids();
	const walls3 = solids3.filter((s) => s.h > 0.2);
	const lows3 = solids3.filter((s) => s.h <= 0.2);
	/** What a body on a level meets (world.ts `SURFACES`): the ground's solids, or that raised place's, and which stand as high as a fox's body above its top. */
	const decks = SURFACES.map((s, l) => (l ? { solids: s.solids, walls: s.solids.filter((k) => k.h > topAt(l, k.x, k.z) + 0.2), lows: s.solids.filter((k) => k.h <= topAt(l, k.x, k.z) + 0.2), at: s.at } : { solids: solids3, walls: walls3, lows: lows3, at: WALK }));
	const pierce = new Map<string, { depth: number; text: string }>();
	const insideFor = new Map<string, number>();
	let foxRoom = { d: Infinity, at: '' };
	const where = new Map<string, number>();
	const counted = new Set<string>();
	let partClear = Infinity;
	/** The least room between each part of the robot's arms and each of its own parts, over the run. */
	const selfRoom = new Map<string, number>();
	let partClearAt = '';
	let offGround = 0;
	const feetOff = new Map<string, { n: number; worst: number; at: string }>();
	const r = rng(seed * 31 + 5);
	const input: SimInput = { pointer: [0, -50, 0], push: 0, pressed: -1e9, poked: [-1e9, -1e9] };
	// (A sent outing: nobody touches anything, in fair weather.)
	let nextPress = send ? Infinity : 50 + 90 * r();
	let nextPoke = send ? Infinity : 20 + 60 * r();
	let nextCopy = send ? Infinity : 45 + 100 * r();
	let nextSend = send ? Infinity : 15 + 40 * r();
	let ptrUntil = 0;
	let ptrFrom = send ? Infinity : 10;
	let sentAt = -1;
	const ptr: V3 = [0, 0.1, 2];
	let steps = Math.round(((send ? SEND_MINUTES : MINUTES) * 60) / DT);
	const who = [
		{ name: 'robot', w: sim.robot as Robot | Fox, r: RB.radius, top: sim.robot.cfg.top },
		{ name: 'fox', w: sim.fox as Robot | Fox, r: FX.radius, top: sim.fox.cfg.top },
	];
	const last = who.map((a) => [a.w.mover.x, a.w.mover.z]);
	const inMirror = [0, 0];
	/** The height of the fox's middle last step: in the air, its arc's (`arcY`); else 0 (only a jump's rise is taken off a bone's move, `snap`). */
	let foxY = 0;
	const bones: M4[] = [];
	let prevBones: M4[] = [];
	const ROBOT_BONES: number[] = [ABONE.robotBody, ABONE.robotHead, ABONE.robotForeL, ABONE.robotForeR];
	const ENDS: number[] = [ABONE.foxTail3, ABONE.robotForeL, ABONE.robotForeR];
	const WATCH = ROBOT_BONES.concat([ABONE.foxChest, ABONE.foxHips, ABONE.foxHead, ABONE.foxTail3]);
	// Where each foot was put down, to measure its drift: robot 2, fox 4.
	const down: ([number, number, number] | null)[] = [null, null, null, null, null, null];
	const st = { clearAt: '', clear: Infinity, apart: Infinity, speedR: 0, speedF: 0, slide: 0, snap: 0, whip: 0, walkedR: 0, walkedF: 0, movingR: 0, movingF: 0, stories: 0, abandoned: 0, storyAtStill: -1, reach: 0 };
	const fails = new Map<string, Fail>();
	const bad = (who: string, what: string, detail: string) => {
		const f = fails.get(`${who} ${what}`);
		if (f) f.steps++;
		else fails.set(`${who} ${what}`, { seed, time: sim.time, who, what, detail, steps: 1 });
	};
	let phase = sim.story.phase;
	/** The fox up the meadow: whether now, for how long this time, the longest, how many times it went, in all. */
	const roam = { on: false, for: 0, most: 0, trips: 0, total: 0 };
	/** The fox up on the machine: for how long this time, the longest. */
	const up = { for: 0, most: 0 };
	for (let k = 0; k < steps; k++) {
		const t = (k + 1) * DT;
		// ---- what a visitor might do ----
		if (!FAIR && !send) input.weather = weatherAt(t, { seed, origin: 0, force: FORCE });
		if (send && sentAt < 0 && t > SEND_AT && sim.night < 0.2 && sim.untilGather > SEND_LEFT[send === 'roof' ? 'roof' : 'find'] && sim.story.phase === 'none' && sim.robot.awake && !sim.robot.down && (send === 'roof' || Math.hypot(sim.robot.mover.x - SPOTS.terminal.x, sim.robot.mover.z - SPOTS.terminal.z) < 3) && sim.fox.awake && !sim.fox.asleep) {
			sim.robot.interrupt(sim.robot.idle(SEND_IDLE));
			sim.fox.interrupt(send === 'roof' ? sim.fox.roofOuting() : sim.fox.explore([send]));
			sentAt = t;
			steps = Math.max(steps, Math.round((t + SEND_AFTER) / DT));
		}
		if (t > nextPress) {
			input.pressed = t;
			nextPress = t + 60 + 140 * r();
		}
		if (t > nextCopy) {
			input.copied = t;
			nextCopy = t + 70 + 160 * r();
		}
		if (t > nextPoke) {
			input.poked = r() < 0.5 ? [t, input.poked[1]] : [input.poked[0], t];
			nextPoke = t + 25 + 90 * r();
		}
		if (t > nextSend) {
			input.sent = [WALK.x0 + 1 + r() * (WALK.x1 - WALK.x0 - 2), WALK.z0 + 0.5 + r() * (WALK.z1 - WALK.z0 - 1), t];
			nextSend = t + 20 + 70 * r();
		}
		if (t > ptrFrom && t > ptrUntil) {
			ptrUntil = t + 3 + 8 * r();
			ptrFrom = ptrUntil + 5 + 25 * r();
		}
		const on = t < ptrUntil;
		ptr[0] = -1 + 3 * Math.sin(t * 0.7 + seed) + Math.sin(t * 2.1);
		ptr[2] = 1.5 + 2 * Math.cos(t * 0.5) + 0.5 * Math.sin(t * 1.7);
		input.pointer = on ? ptr : [0, -50, 0];
		input.push = on ? 0.6 : 0;
		if (TRACE && seed === TRACE[0]) sim.fox.tail.log = t >= TRACE[1] && t <= TRACE[2] && TRACE[3] === 1 ? (line) => console.log(line) : null;
		// (`:4`: the fox's head's solver.)
		if (TRACE && seed === TRACE[0] && TRACE[3] === 4) sim.fox.head.log = t >= TRACE[1] && t <= TRACE[2] ? (line) => console.log(line.slice(0, 220)) : null;
		// (`:2`: the robot's left arm's solver, and where its hand is; `:3`: its right.)
		if (TRACE && seed === TRACE[0] && (TRACE[3] === 2 || TRACE[3] === 3)) {
			const arm = sim.robot.armGives[TRACE[3] - 2];
			const on = t >= TRACE[1] && t <= TRACE[2];
			arm.log = on ? (line) => console.log(line.slice(0, 220)) : null;
			if (on && arm.pts) console.log(`  ${t.toFixed(2)} robot at (${sim.robot.mover.x.toFixed(2)}, ${sim.robot.mover.z.toFixed(2)}) heading ${sim.robot.mover.h.toFixed(2)} "${sim.robot.act}" hand at ${arm.pts[2].map((v) => v.toFixed(3)).join(' ')}; left ${(arm.deep * 1000).toFixed(1)} mm in`);
		}
		sim.step(input);

		// ---- the asserts ----
		// While the fire burns over standing water, neither may stand where it would hide the fire's mirror image.
		// (Stopped there for more than three seconds: one that finds itself there when the fire or the water comes up
		// moves out within that.)
		const mirror = (sim.story.phase === 'run' ? sim.story.s > S.catch + 1 : sim.fireLit && sim.story.phase === 'none') && sim.wx.pool > 0.3;
		[sim.robot, sim.fox].forEach((w, i) => {
			const m = w.mover;
			inMirror[i] = mirror && m.still && hidesFire(m.x, m.z, i ? FX.radius : RB.radius, i ? 0.6 : 1.05) ? inMirror[i] + DT : 0;
			if (inMirror[i] > 3) bad(i ? 'fox' : 'robot', 'mirror', `stands in the way of the fire's mirror image at (${m.x.toFixed(2)}, ${m.z.toFixed(2)})`);
		});
		const stepOf: [number, number, number][] = [];
		// (In the air the fox's middle rises and falls on its arc: that is taken off its bones' moves, as its step is.)
		const fl = sim.fox.mover.flight;
		const foxYNow = fl ? arcY(fl, fl.t / fl.dur) : 0;
		const foxRise = fl || foxY ? (fl ? foxYNow : groundAt(sim.fox.mover.x, sim.fox.mover.z, sim.fox.mover.level)) - (foxY || groundAt(last[1][0], last[1][1], sim.fox.mover.level)) : 0;
		who.forEach((a, i) => {
			const m = a.w.mover;
			stepOf.push([m.x - last[i][0], m.z - last[i][1], i ? foxRise : 0]);
			if (!Number.isFinite(m.x) || !Number.isFinite(m.z) || !Number.isFinite(m.h)) return bad(a.name, 'nan', `${m.x}, ${m.z}, ${m.h}`);
			const lv: Level = m.level;
			const n = nearest(m.x, m.z, lv ? SURFACES[lv].solids : SOLIDS);
			// (The fox on its way somewhere, outside the fire story whose marks are set: a route planned for its
			// whole length keeps off things; one planned for a circle brushes them.)
			if (a.name === 'fox' && !m.still && m.left > 0.5 && sim.story.phase === 'none' && n.d - a.r < foxRoom.d) foxRoom = { d: n.d - a.r, at: `(${m.x.toFixed(2)}, ${m.z.toFixed(2)}), ${sim.time.toFixed(1)} s, by ${n.s?.name}` };
			if (!(i && fl) && n.d - a.r < st.clear) {
				st.clear = n.d - a.r;
				st.clearAt = `${a.name} at (${m.x.toFixed(2)}, ${m.z.toFixed(2)}), ${sim.time.toFixed(1)} s, by ${n.s?.name}`;
			}
			// (The robot's body is its circle. The fox's is its length at its heading, body.ts `FOX_SPINE`: side on to a
			// wall its middle is nearer the wall than a circle round it would let it be, and that is as it should be.
			// Its whole length keeps out of what stands as high as its body; its feet, under its chest and hips, off the
			// footprints of the low things its head and tail pass over.)
			if (a.name === 'fox') {
				const dk = decks[lv];
				const room = Math.min(spineRoom(m.x, m.z, m.h, dk.walls, [], []), spineRoom(m.x, m.z, m.h, dk.lows, [], [], FOX_FEET));
				if (room < -EPS && !fl) {
					const which = dk.solids.find((s) => spineRoom(m.x, m.z, m.h, [s], [], [], dk.walls.includes(s) ? undefined : FOX_FEET) < -EPS);
					bad(a.name, 'overlap', `its body's line is ${(-room).toFixed(3)} m inside the footprint of ${which?.name}, at (${m.x.toFixed(2)}, ${m.z.toFixed(2)}) heading ${m.h.toFixed(2)}; ${sim.fox.posture} "${sim.fox.act}"; ${sim.fox.walkState}`);
				}
			} else if (n.d < a.r - EPS) bad(a.name, 'overlap', `inside ${n.s?.name} by ${(a.r - n.d).toFixed(3)} m at (${m.x.toFixed(2)}, ${m.z.toFixed(2)})`);
			const edge = a.name === 'fox' ? 0.12 : a.r;
			if (!(i && fl) && !within(decks[lv].at, m.x, m.z, edge - EPS)) bad(a.name, 'bounds', `(${m.x.toFixed(2)}, ${m.z.toFixed(2)})${lv ? ` up on the ${SURFACES[lv].name}` : ''}`);
			const moved = Math.hypot(m.x - last[i][0], m.z - last[i][1]);
			const v = moved / DT;
			if (i === 0) st.speedR = Math.max(st.speedR, v);
			else if (!fl && !foxY) st.speedF = Math.max(st.speedF, v);
			// (In the air, `Mover.hop`: no faster than twice the jump's length over its time, the arc's own top speed.)
			const top = i && fl ? (2 * Math.hypot(fl.bx - fl.ax, fl.bz - fl.az)) / fl.dur : i && foxY ? Infinity : a.top;
			if (v > top + 1e-3) bad(a.name, 'teleport', `${v.toFixed(2)} m/s, its top speed is ${top.toFixed(2)}`);
			if (i === 0) {
				st.walkedR += moved;
				if (v > 0.05) st.movingR += DT;
			} else {
				st.walkedF += moved;
				if (v > 0.05) st.movingF += DT;
			}
			last[i] = [m.x, m.z];
		});
		const rm = sim.robot.mover;
		const fm = sim.fox.mover;
		// (The robot's barrel and the fox's trunk, neck to rump: its head it turns and ducks, and is held to account
		// for as a part, below.)
		const gap = spineRoom(fm.x, fm.z, fm.h, [], [{ x: rm.x, z: rm.z, r: BARREL_R, top: 2 }], [], FOX_TRUNK);
		if (fm.level === rm.level) st.apart = Math.min(st.apart, gap);
		if (gap < -EPS && fm.level === rm.level) bad('both', 'apart', `the two overlap by ${(-gap).toFixed(3)} m at (${fm.x.toFixed(2)}, ${fm.z.toFixed(2)})`);
		// Feet, from the skeletons the picture uses.
		const rb = robotBones(sim.robot.pose, bones);
		const fb = foxBones(sim.fox.pose, bones);
		const soles = rb.soles.concat(fb.soles);
		// ---- bodies: every part against every solid, with its height, and against the other's parts ----
		// (Meant contacts are left out: the robot's hands on the kettle and the gauges, the tail on the terminal in the story,
		// its hands on what it builds in an act of the works, projects.ts.)
		const parts = [robotParts(bones, rb), foxParts(bones, fb)];
		counted.clear();
		// (`--trace seed:from:to`: what the fox and its tail were doing, ten times a second, for looking into one moment.)
		if (TRACE && seed === TRACE[0] && sim.time >= TRACE[1] && sim.time <= TRACE[2] && Math.round(sim.time / DT) % (TRACE[3] === 7 ? 1 : (TRACE[3] ?? 6)) === 0) {
			console.log(`  ${sim.time.toFixed(2)} fox ${sim.fox.posture} "${sim.fox.act}" at (${sim.fox.mover.x.toFixed(2)}, ${sim.fox.mover.z.toFixed(2)}) heading ${sim.fox.mover.h.toFixed(2)} turning ${sim.fox.mover.omega.toFixed(1)}, ${sim.fox.tailState}; robot "${sim.robot.act}" at (${sim.robot.mover.x.toFixed(2)}, ${sim.robot.mover.z.toFixed(2)}); story ${sim.story.phase}\n         fox's walk: ${sim.fox.walkState}\n         tail parts ${parts[1].filter((q) => q.name.startsWith('tail')).map((q) => q.p.map((v) => v.toFixed(2)).join(' ')).join(' | ')}`);
			// (`:6`: the two of them in each other's way: who is refused, and whether the fox would step aside.)
			if (TRACE?.[3] === 6) {
				const fx = sim.fox as unknown as { yields: boolean; movedOver: number; doing: string };
				const side = sim.aside(sim.fox, rm);
				console.log(`         robot ${rm.path ? `on a path, ${rm.left.toFixed(2)} m left` : 'on no path'}, refused ${rm.blocked.toFixed(2)} s, "${sim.robot.act}"; fox ${fm.still ? 'still' : 'moving'}, refused ${fm.blocked.toFixed(2)} s, yields ${fx.yields}, last moved over ${(sim.time - fx.movedOver).toFixed(1)} s ago; a place aside: ${side ? `(${side[0].toFixed(2)}, ${side[1].toFixed(2)})` : 'none'}; the fox's room from the barrel ${spineRoom(fm.x, fm.z, fm.h, [], [{ x: rm.x, z: rm.z, r: BARREL_R, top: 1.4 }], []).toFixed(3)}, from its arms ${spineRoom(fm.x, fm.z, fm.h, [], [], sim.robot.limbs).toFixed(3)}, its head's from walls and the robot ${(sim.fox as unknown as { headRoom(x: number, z: number, h: number): number[] }).headRoom(fm.x, fm.z, fm.h).map((v) => v.toFixed(3)).join(' ')}; hands at ${sim.robot.limbs.filter((_, i) => i % 3 === 2).map((b) => b.p.map((v) => v.toFixed(2)).join(' ')).join(' | ')}; the robot's room from the fox's trunk ${sim.fox.balls.reduce((least, b, i) => Math.min(least, Math.hypot(rm.x - b.p[0], rm.z - b.p[2]) - b.r - (i >= 3 ? 0.47 : BARREL_R)), Infinity).toFixed(3)}`);
			}
			// (`:5`: its feet: where each is, planted or how far through its swing, and how far its sole is off the ground.)
			// (`:7`: the same, every step.)
			if (TRACE?.[3] === 5 || TRACE?.[3] === 7) console.log(`         feet ${sim.fox.pose.feet.map((f, i) => `(${f.x.toFixed(2)}, ${f.z.toFixed(2)}) ${f.planted ? 'down' : `swing ${f.swing.toFixed(2)}`} to (${f.tx.toFixed(2)}, ${f.tz.toFixed(2)}) ground there ${(groundAt(f.tx, f.tz, fm.level) * 1000).toFixed(0)} here ${(groundAt(f.x, f.z, fm.level) * 1000).toFixed(0)}, sole ${((fb.soles[i][1] - groundAt(fb.soles[i][0], fb.soles[i][2], fm.level)) * 1000).toFixed(0)} mm`).join(' | ')}; speed ${Math.hypot(sim.fox.mover.vx, sim.fox.mover.vz).toFixed(2)}`);
		}
		const hit = (who: string, part: string, depth: number, into: string, p: V3) => {
			const key = `${who} ${part}`;
			const was = pierce.get(key);
			if (!was || depth > was.depth) pierce.set(key, { depth, text: `${(depth * 1000).toFixed(0)} mm into ${into} at (${p[0].toFixed(2)}, ${p[1].toFixed(2)}, ${p[2].toFixed(2)}), ${sim.time.toFixed(1)} s${WHY ? ` [fox ${sim.fox.posture} "${sim.fox.act}" ${sim.fox.mover.still ? 'still' : 'walking'} at (${sim.fox.mover.x.toFixed(2)}, ${sim.fox.mover.z.toFixed(2)}) heading ${sim.fox.mover.h.toFixed(2)}, ${sim.fox.tailState}; robot "${sim.robot.act}" ${sim.robot.mover.still ? 'still' : 'walking'} at (${sim.robot.mover.x.toFixed(2)}, ${sim.robot.mover.z.toFixed(2)}); story ${sim.story.phase}]` : ''}` });
			const inside = (insideFor.get(key) ?? 0) + (depth > PIERCE && !counted.has(key) ? 1 : 0);
			if (depth > PIERCE) counted.add(key);
			if (WHY && depth > PIERCE) {
				// (Where the steps spent inside something go: by part, thing and what the two were doing.)
				const w = who === 'fox' ? sim.fox : sim.robot;
				const k = `${who} ${part.replace(/ [0-9LR]$| tip$/, '')} in ${into}, ${who === 'fox' ? sim.fox.posture + ' ' : ''}"${w.act}" ${w.mover.still ? 'still' : 'walking'}, story ${sim.story.phase}`;
				where.set(k, (where.get(k) ?? 0) + 1);
			}
			insideFor.set(key, inside);
			if (depth > PIERCE) bad(who, `pierce ${part}`, `${(depth * 1000).toFixed(0)} mm into ${into} at (${p[0].toFixed(2)}, ${p[1].toFixed(2)}, ${p[2].toFixed(2)})`);
		};
		parts.forEach((ps, w) => {
			const who = w ? 'fox' : 'robot';
			const walking = !(w ? sim.fox : sim.robot).mover.still;
			for (const p of ps)
				for (const s of decks[(w ? sim.fox : sim.robot).mover.level].solids) {
					const far = s.hx + s.hz + 0.6;
					if (Math.abs(p.p[0] - s.x) > far || Math.abs(p.p[2] - s.z) > far) continue;
					if (!w && (p.name.startsWith('hand') || p.name.startsWith('elbow') || p.name.startsWith('forearm')) && (s.name === 'stove' || s.name === 'machine' || (s.name.startsWith('works') && sim.robot.act in WORKS_ACTS))) continue;
					const d = solidDist3(s, p.p) - p.r;
					if (d < 0) hit(who, p.name, -d, s.name, p.p);
					if (walking && d < partClear) {
						partClear = d;
						partClearAt = `${who} ${p.name} by ${s.name} at (${p.p[0].toFixed(2)}, ${p.p[2].toFixed(2)}), ${sim.time.toFixed(1)} s`;
					}
				}
		});
		// ---- in the air between two levels: clear of what stands where it lands, and above every top it is over ----
		if (fl)
			for (const p of parts[1]) {
				for (const s of decks[fl.to].solids) {
					const d = solidDist3(s, p.p) - p.r;
					if (d < -PIERCE) bad('fox', 'flight', `its ${p.name} ${(-d * 1000).toFixed(0)} mm into ${s.name} on the ${SURFACES[fl.to].name} at (${p.p[0].toFixed(2)}, ${p.p[1].toFixed(2)}, ${p.p[2].toFixed(2)}), jumping from the ${SURFACES[fm.level].name}`);
				}
				for (const lv of [fm.level, fl.to]) {
					if (lv && !within(decks[lv].at, p.p[0], p.p[2], 0)) continue;
					const top = lv ? topAt(lv, p.p[0], p.p[2]) : groundAt(p.p[0], p.p[2]);
					const into = top - (p.p[1] - p.r);
					if (into > PIERCE && (!lv || p.p[1] + p.r > top - TOP_DEPTH)) bad('fox', 'flight', `its ${p.name} ${(into * 1000).toFixed(0)} mm into the top of the ${SURFACES[lv].name} at (${p.p[0].toFixed(2)}, ${p.p[1].toFixed(2)}, ${p.p[2].toFixed(2)}), jumping from the ${SURFACES[fm.level].name} to the ${SURFACES[fl.to].name}`);
				}
			}
		foxY = foxYNow;
		for (const a of parts[0])
			for (const b of parts[1]) {
				const d = Math.hypot(a.p[0] - b.p[0], a.p[1] - b.p[1], a.p[2] - b.p[2]) - a.r - b.r;
				if (d < 0) hit('fox', b.name, -d, `the robot's ${a.name}`, b.p);
			}
		// ---- the robot against itself: each arm's parts against its own head, aerial, barrel and other arm ----
		for (const s of robotSelf(bones, RB.aerialLen)) {
			const key = `${s.part} by ${s.against}`;
			if (s.room < (selfRoom.get(key) ?? Infinity)) selfRoom.set(key, s.room);
			if (s.room < 0) hit('robot', `${s.part} in itself`, -s.room, `its own ${s.against}`, [rm.x, sim.robot.pose.ground[0], rm.z]);
		}
		// Planted feet rest on the ground under them.
		// (Each on the top of the level it stands on, world.ts `SURFACES`.)
		const under = (p: V3, i: number) => groundAt(p[0], p[2], i < 2 ? rm.level : fm.level);
		soles.forEach((p, i) => {
			if (!(i < 2 ? sim.robot.pose.feet[i].planted : fb.planted[i - 2])) return;
			if (i >= 2 && fm.level && !within(decks[fm.level].at, p[0], p[2], 0)) bad('fox', `paw ${i - 2} over the edge`, `planted at (${p[0].toFixed(2)}, ${p[2].toFixed(2)}), off the ${SURFACES[fm.level].name}; fox ${sim.fox.posture} "${sim.fox.act}"`);
			const off = Math.abs(p[1] - under(p, i));
			offGround = Math.max(offGround, off);
			if (off > PIERCE) {
				const k = `${i < 2 ? 'robot' : `fox ${sim.fox.posture}`} "${(i < 2 ? sim.robot : sim.fox).act}" ${(i < 2 ? rm : fm).still ? 'still' : 'walking'}`;
				const w = feetOff.get(k) ?? { n: 0, worst: 0, at: '' };
				w.n++;
				if (off > w.worst) {
					w.worst = off;
					w.at = `foot ${i < 2 ? i : i - 2} ${(off * 1000).toFixed(0)} mm ${p[1] > under(p, i) ? 'above' : 'in'} at (${p[0].toFixed(2)}, ${p[2].toFixed(2)}), ${sim.time.toFixed(1)} s`;
				}
				feetOff.set(k, w);
			}
			if (off > PIERCE) bad(i < 2 ? 'robot' : 'fox', `foot ${i < 2 ? i : i - 2} off the ground`, `${(off * 1000).toFixed(0)} mm ${p[1] > under(p, i) ? 'above' : 'in'} the ground at (${p[0].toFixed(2)}, ${p[2].toFixed(2)}); ${i < 2 ? '' : `fox ${sim.fox.posture} "${sim.fox.act}"`}`);
		});
		const planted = sim.robot.pose.feet.map((f) => f.planted).concat(fb.planted);
		soles.forEach((p, i) => {
			if (!planted[i]) {
				down[i] = null;
				return;
			}
			const d0 = down[i];
			if (!d0) {
				down[i] = [p[0], p[1], p[2]];
				return;
			}
			const drift = Math.hypot(p[0] - d0[0], p[2] - d0[2]);
			st.slide = Math.max(st.slide, drift);
			if (drift > SLIDE) bad(i < 2 ? 'robot' : 'fox', 'slide', `foot ${i < 2 ? i : i - 2} drifted ${(drift * 1000).toFixed(1)} mm while planted (${sim.fox.posture}, act "${(i < 2 ? sim.robot : sim.fox).act}")`);
		});
		// The robot's feet stay under it.
		for (const f of sim.robot.pose.feet) st.reach = Math.max(st.reach, Math.hypot(f.x - rm.x, f.z - rm.z));
		if (prevBones.length)
			for (const b of WATCH) {
				const a = bones[b];
				const q = prevBones[b];
				const mine = stepOf[ROBOT_BONES.includes(b) ? 0 : 1];
				const jump = Math.hypot(a[12] - q[12] - mine[0], a[13] - q[13] - mine[2], a[14] - q[14] - mine[1]);
				if (!ENDS.includes(b)) st.snap = Math.max(st.snap, jump);
				else st.whip = Math.max(st.whip, jump);
				if (jump > (ENDS.includes(b) ? 2 * SNAP : SNAP)) bad(ROBOT_BONES.includes(b) ? 'robot' : 'fox', 'snap', `bone ${b} jumped ${(jump * 100).toFixed(1)} cm in one step, ${((a[12] - q[12] - mine[0]) * 100).toFixed(1)} / ${((a[13] - q[13]) * 100).toFixed(1)} / ${((a[14] - q[14] - mine[1]) * 100).toFixed(1)} cm in x / y / z (acts "${sim.robot.act}", "${sim.fox.act}", fox ${sim.fox.posture}; fox at (${fm.x.toFixed(2)}, ${fm.z.toFixed(2)}), the ground under its feet ${sim.fox.pose.ground.map((v) => (v * 100).toFixed(1)).join(' ')} cm, head ${sim.fox.head.ang ? `solved, ${(sim.fox.head.deep * 1000).toFixed(0)} mm in` : 'as posed'})`);
			}
		prevBones = bones.slice();
		// Out exploring: up the meadow, and back.
		if (fm.level === 0 && (fm.x < MEADOW.x || fm.z < MEADOW.z)) {
			if (!roam.on) roam.trips++;
			roam.on = true;
			roam.for += DT;
			roam.total += DT;
			roam.most = Math.max(roam.most, roam.for);
			if (roam.for > ROAM) bad('fox', 'roamed', `up the meadow more than ${ROAM} s at a time, at (${fm.x.toFixed(2)}, ${fm.z.toFixed(2)}): ${sim.fox.posture} "${sim.fox.act}"; ${sim.fox.walkState}`);
			if (sim.story.phase === 'run') bad('fox', 'roamed', `up the meadow while the fire story plays, at (${fm.x.toFixed(2)}, ${fm.z.toFixed(2)})`);
		} else {
			roam.on = false;
			roam.for = 0;
		}
		// Up on the machine: down again in time.
		if (fm.level || fm.flight) {
			up.for += DT;
			up.most = Math.max(up.most, up.for);
			if (up.for > UP) bad('fox', 'climbed', `up on the machine more than ${UP} s at a time, on the ${SURFACES[fm.level].name} at (${fm.x.toFixed(2)}, ${fm.z.toFixed(2)}): ${sim.fox.posture} "${sim.fox.act}"; ${sim.fox.walkState}`);
			if (sim.story.phase === 'run') bad('fox', 'climbed', `up on the ${SURFACES[fm.level].name} while the fire story plays, at (${fm.x.toFixed(2)}, ${fm.z.toFixed(2)})`);
		} else up.for = 0;
		// The story.
		if (sim.story.phase !== phase) {
			if (phase === 'gather' && sim.story.phase === 'none') {
				st.abandoned++;
				bad('both', 'stuck', `the fire story was abandoned: robot ready ${sim.robot.ready} at (${rm.x.toFixed(2)}, ${rm.z.toFixed(2)}), fox ready ${sim.fox.ready} at (${fm.x.toFixed(2)}, ${fm.z.toFixed(2)})`);
			}
			if (phase === 'run') st.stories++;
			phase = sim.story.phase;
		}
		if (Math.abs(t - (STORY_AT + 6.9)) < DT / 2) st.storyAtStill = sim.story.phase === 'run' ? sim.story.s : -1;
		if (track && k % 6 === 0 && t < 4 * DAY) {
			track.robot.push([rm.x, rm.z]);
			track.fox.push([fm.x, fm.z]);
		}
	}
	if (send) {
		if (sentAt < 0) bad('fox', 'sent', `never free to send to the ${send} after ${SEND_AT} s`);
		else if (!sim.fox.done[send === 'roof' ? 'roof' : `find ${send}`]) bad('fox', 'sent', `sent to the ${send} at ${sentAt.toFixed(1)} s, never got there`);
		else if (sim.fox.mover.level) bad('fox', 'sent', `still up on the ${SURFACES[sim.fox.mover.level].name} at the run's end`);
	} else {
		for (const name of Object.keys(FINDS)) FOUND.set(name, (FOUND.get(name) ?? 0) + (sim.fox.done[`find ${name}`] ?? 0));
		TRIPS += roam.trips;
		for (const k of Object.keys(CLIMBS) as (keyof typeof CLIMBS)[]) CLIMBS[k] += sim.fox.done[k] ?? 0;
	}
	const did = (w: Robot | Fox) =>
		Object.entries(w.done)
			.map(([k, v]) => `${k} ${v}`)
			.join(', ');
	// A walk given up is not a breach (the walker stops and thinks again), but many of them is a behaviour that does
	// not know its own ground: more than `GIVE_UP` in half an hour fails.
	for (const [who, w] of [['robot', sim.robot], ['fox', sim.fox]] as const) {
		if (WHY) for (const g of w.gaveUp) console.log(`       seed ${seed} ${who} gave up a walk at ${g}`);
		if (w.failed > Math.ceil((GIVE_UP * MINUTES) / 30)) {
			sim.time = 0;
			bad(who, 'gave up', `${w.failed} walks given up (more than ${Math.ceil((GIVE_UP * MINUTES) / 30)}); the first at ${w.gaveUp[0]}`);
		}
	}
	return {
		fails: [...fails.values()],
		stats: {
			'least clearance to a footprint (m)': `${st.clear.toFixed(3)} (${st.clearAt})`,
			'least room round the fox on its way somewhere (m)': `${foxRoom.d.toFixed(3)} (${foxRoom.at})`,
			'least gap between the two (m)': st.apart.toFixed(3),
			'top speed seen, robot / fox (m/s)': `${st.speedR.toFixed(2)} / ${st.speedF.toFixed(2)}`,
			'walked, robot / fox (m)': `${st.walkedR.toFixed(0)} / ${st.walkedF.toFixed(0)}`,
			'time on the move, robot / fox (%)': `${((100 * st.movingR) / (steps * DT)).toFixed(0)} / ${((100 * st.movingF) / (steps * DT)).toFixed(0)}`,
			'worst drift of a planted foot (mm)': (st.slide * 1000).toFixed(1),
			'worst a planted foot stood off the ground (mm)': (offGround * 1000).toFixed(1),
			...(WHY ? { 'planted feet off the ground, by what was going on (foot-steps, worst)': [...feetOff.entries()].sort((a, b) => b[1].n - a[1].n).slice(0, 8).map(([k, w]) => `${w.n}: ${k} (${w.at})`).join(' | ') } : {}),
			'least room of any body part while walking (m)': `${partClear.toFixed(3)} (${partClearAt})`,
			...(WHY ? { 'steps inside something, by what was going on (part-steps)': [...where].sort((a, b) => b[1] - a[1]).slice(0, 14).map(([k, n]) => `${n}: ${k}`).join(' | ') } : {}),
			'body parts that went into something (worst each; share of the run more than 5 mm in)': [...pierce].sort((a, b) => b[1].depth - a[1].depth).slice(0, 10).map(([k, v]) => `${k}: ${v.text}, ${((100 * (insideFor.get(k) ?? 0)) / steps).toFixed(2)}%`).join('; ') || 'none',
			"the robot's arms against itself: least room, tightest eight (mm)": [...selfRoom].sort((a, b) => a[1] - b[1]).slice(0, 8).map(([k, v]) => `${k} ${(v * 1000).toFixed(0)}`).join('; '),
			'worst jump in a step of a body or head bone / of a hand or the tail tip (cm)': `${(st.snap * 100).toFixed(1)} / ${(st.whip * 100).toFixed(1)}`,
			"robot's feet, furthest from its middle (m)": st.reach.toFixed(2),
			'fire stories played / abandoned': `${st.stories} / ${st.abandoned}`,
			"the story's clock at the still's second": st.storyAtStill.toFixed(2),
			'walks given up (no way), robot / fox': `${sim.robot.failed} / ${sim.fox.failed}`,
			'the fox up the meadow: times, in all (s), longest at a time (s)': `${roam.trips}, ${roam.total.toFixed(0)}, ${roam.most.toFixed(1)}`,
			'the fox up the machine: times, to the roof, longest at a time (s)': `${sim.fox.done.climb ?? 0}, ${sim.fox.done.roof ?? 0}, ${up.most.toFixed(1)}`,
			'robot did': did(sim.robot),
			'fox did': did(sim.fox),
		},
	};
}

/** The top-down picture: the grid, the footprints, the spots, the tracks. */
async function draw(path: string, track: Track) {
	const K = 90;
	const pad = 30;
	const X = (x: number) => pad + (x - WALK.x0) * K;
	const Z = (z: number) => pad + (z - WALK.z0) * K;
	const W = Math.round((WALK.x1 - WALK.x0) * K + pad * 2);
	const H = Math.round((WALK.z1 - WALK.z0) * K + pad * 2 + 40);
	const out: string[] = [`<svg xmlns="http://www.w3.org/2000/svg" width="${W}" height="${H}" viewBox="0 0 ${W} ${H}" font-family="Menlo, monospace" font-size="12">`, `<rect width="${W}" height="${H}" fill="#f4efe2"/>`];
	const gr = new Grid(RB.radius);
	const gf = new Grid(FX.radius);
	for (let j = 0; j < gr.nz; j++)
		for (let i = 0; i < gr.nx; i++) {
			const [x, z] = gr.centre(i, j);
			const shutR = gr.blocked[j * gr.nx + i];
			const shutF = gf.blocked[j * gf.nx + i];
			if (shutR || shutF) out.push(`<rect x="${X(x - CELL / 2).toFixed(1)}" y="${Z(z - CELL / 2).toFixed(1)}" width="${(CELL * K).toFixed(1)}" height="${(CELL * K).toFixed(1)}" fill="${shutF ? '#cfc6b2' : '#e3dccb'}"/>`);
		}
	// The hollows (world.ts `POOLS`): brim-full as a dashed outline, and the water that stands in fair weather.
	for (const h of POOLS) {
		const turn = `transform="rotate(${(-h.yaw * 180) / Math.PI} ${X(h.x)} ${Z(h.z)})"`;
		out.push(`<ellipse cx="${X(h.x)}" cy="${Z(h.z)}" rx="${h.rx * K}" ry="${h.rz * K}" ${turn} fill="#9fc3cf" fill-opacity="0.18" stroke="#5f93a3" stroke-dasharray="5 4"/>`);
		const f = Math.sqrt(fillOf(h, 0));
		if (f > 0) out.push(`<ellipse cx="${X(h.x)}" cy="${Z(h.z)}" rx="${h.rx * f * K}" ry="${h.rz * f * K}" ${turn} fill="#9fc3cf" fill-opacity="0.6" stroke="#5f93a3"/>`);
	}
	for (const s of SOLIDS) {
		if (s.x < WALK.x0 - 1 || s.x > WALK.x1 + 1 || s.z < WALK.z0 - 4 || s.z > WALK.z1 + 1) continue;
		if (s.r !== undefined) out.push(`<circle cx="${X(s.x)}" cy="${Z(s.z)}" r="${s.r * K}" fill="#8a6f52" fill-opacity="0.55" stroke="#3b3531"/>`);
		else out.push(`<rect x="${-s.hx * K}" y="${-s.hz * K}" width="${2 * s.hx * K}" height="${2 * s.hz * K}" transform="translate(${X(s.x)} ${Z(s.z)}) rotate(${(-s.yaw * 180) / Math.PI})" fill="#8a6f52" fill-opacity="0.55" stroke="#3b3531"/>`);
	}
	const line = (pts: [number, number][], col: string) => out.push(`<polyline points="${pts.map(([x, z]) => `${X(x).toFixed(1)},${Z(z).toFixed(1)}`).join(' ')}" fill="none" stroke="${col}" stroke-width="1.2" stroke-opacity="0.75"/>`);
	line(track.fox, '#d5401c');
	line(track.robot, '#1f5f8a');
	for (const [name, s] of Object.entries(SPOTS)) {
		const fox = ['beside', 'mark', 'warm', 'watch', 'nest', 'hearth', 'hearthDry', 'pool', ...Object.keys(FINDS)].includes(name);
		const r = (fox ? FX.radius : RB.radius) * K;
		const col = fox ? '#d5401c' : '#1f5f8a';
		out.push(`<circle cx="${X(s.x)}" cy="${Z(s.z)}" r="${r}" fill="none" stroke="${col}" stroke-width="1.5" stroke-dasharray="4 3"/>`);
		out.push(`<line x1="${X(s.x)}" y1="${Z(s.z)}" x2="${X(s.x + Math.cos(s.face) * 0.5)}" y2="${Z(s.z - Math.sin(s.face) * 0.5)}" stroke="${col}" stroke-width="2"/>`);
		out.push(`<text x="${X(s.x) + 4}" y="${Z(s.z) - r - 3}" fill="${col}">${name}</text>`);
	}
	out.push(`<text x="${pad}" y="${H - 16}" fill="#3b3531">top-down, +x right, +z down (toward the camera); blue the robot (r ${RB.radius}), red the fox (r ${FX.radius}); dark cells shut to both, pale to the robot only; dashed circles the named spots with their facings; lines the first ${Math.min(MINUTES, (4 * DAY) / 60).toFixed(1)} minutes walked</text>`);
	out.push('</svg>');
	const svg = path.replace(/\.png$/, '.svg');
	await Bun.write(svg, out.join('\n'));
	const p = Bun.spawnSync(['magick', svg, path]);
	if (p.exitCode !== 0) throw new Error(`magick could not draw ${path}: ${p.stderr.toString()}`);
	console.log(`map: ${path}`);
}

/** From anything toward the picture's fixed eye (mount.ts: 45 degrees round, 30 down). */
const TO_EYE: V3 = (() => {
	const f = cameraAxes(Math.PI / 4, Math.PI / 6).fwd;
	return [-f[0], -f[1], -f[2]];
})();
/** A rehearsal's time a part over its act's own: to get up, walk or turn to it and blend in (some 0.3 s on average, 2026-12-06). */
const REHEARSE_EACH = 1;
/** An acting hand at the height of its act shows at least this much of itself past the robot's head and barrel, on average over the act's middle. */
const SHOWN = 0.6;

/**
 * The robot against itself, act by act (behave.ts `ROBOT_ACTS`, played by `Sim.rehearse` in the open at the
 * clearing's edge, no weather, nobody pressing anything):
 *   1. every act straight after every other (an Euler circuit of all the ordered pairs), so every blend from one
 *      pose to the next is stepped through: no part of either arm (upper arm, elbow, forearm, hand) more than `PIERCE`
 *      into its own head (with its ears), aerial or barrel, or into the other arm;
 *   2. every act with acting hands at eight facings, turning between (or at its own place, as it faces there, for
 *      one played only there: the gauge's, the kettle's, the last key's): the same, and the acting hands show from
 *      the eye (`SHOWN` of the hand, on average over the act's middle, body.ts `handShown`).
 */
function selfSweep(): { fails: string[]; stats: Record<string, string> } {
	const names = Object.keys(ROBOT_ACTS);
	const outs = names.map((_, i) => names.map((_, j) => j).filter((j) => j !== i));
	const stack = [0];
	const circuit: number[] = [];
	while (stack.length) {
		const v = stack[stack.length - 1];
		const next = outs[v].pop();
		if (next !== undefined) stack.push(next);
		else circuit.push(stack.pop() as number);
	}
	circuit.reverse();
	const parts: Rehearsed[] = circuit.map((i, n) => ({ act: names[i], dur: ROBOT_ACTS[names[i]].dur, ...(n === 0 ? { spot: SPOTS.edge } : {}) }));
	const acting = names.filter((n) => ROBOT_ACTS[n].hands !== 'none');
	const FACES = 8;
	const second = parts.length;
	// (An act a scene places, at the facings it is placed at: `turned`.)
	for (let f = 0; f < FACES; f++) for (const a of acting) if (!ROBOT_ACTS[a].spot && seenTurned(a, -Math.PI / 4 + (f * 2 * Math.PI) / FACES)) parts.push({ act: a, dur: ROBOT_ACTS[a].dur, face: -Math.PI / 4 + (f * 2 * Math.PI) / FACES });
	for (const a of acting) {
		const at = ROBOT_ACTS[a].spot;
		if (at) parts.push({ act: a, dur: ROBOT_ACTS[a].dur, spot: SPOTS[at] });
	}
	const sim = new Sim(1);
	if (PLANT === 'self') sim.fault('self');
	sim.rehearse(parts);
	const input: SimInput = { pointer: [0, -50, 0], push: 0, pressed: -1e9, poked: [-1e9, -1e9] };
	const bones: M4[] = [];
	const pierce = new Map<string, { depth: number; n: number; at: string }>();
	const least = new Map<string, number>();
	const seenPairs = new Set<string>();
	/** For each act and facing: the hands' share shown, summed over the act's middle, and how many steps. */
	const shown = new Map<string, { sum: number; n: number }>();
	let prev = '';
	let was = '';
	let played = 0;
	// (Its time: the acts' own, and `REHEARSE_EACH` a part to get up, walk or turn to it and blend in: the circuit grows
	// as the square of the acts, so a fixed hour ran out as they were added, with nothing stuck.)
	const budget = parts.reduce((n, p) => n + p.dur, 0) + REHEARSE_EACH * parts.length;
	const limit = Math.round(budget / DT);
	for (let k = 0; k < limit && sim.rehearsing; k++) {
		sim.step(input);
		const r = sim.robot;
		if (r.act && r.act !== was) {
			if (was) prev = was;
			played++;
			seenPairs.add(`${prev}>${r.act}`);
		}
		if (r.act) was = r.act;
		robotBones(r.pose, bones);
		for (const s of robotSelf(bones, RB.aerialLen)) {
			const key = `${s.part} by ${s.against}`;
			if (s.room < (least.get(key) ?? Infinity)) least.set(key, s.room);
			if (-s.room <= PIERCE) continue;
			const it = `${s.part} into its own ${s.against}`;
			const w = pierce.get(it);
			const at = `"${r.act || `after ${was}`}"${prev && r.act ? ` after "${prev}"` : ''} ${r.act ? `${r.actT.toFixed(2)} s in` : ''}, heading ${r.mover.h.toFixed(2)}, ${sim.time.toFixed(2)} s`;
			if (!w) pierce.set(it, { depth: -s.room, n: 1, at });
			else {
				w.n++;
				if (-s.room > w.depth) Object.assign(w, { depth: -s.room, at });
			}
		}
		// (The second pass: the acting hands, in the middle of the act, from the eye.)
		const hands = ROBOT_ACTS[r.act]?.hands;
		if (played > second && hands && hands !== 'none' && r.actT > 0.4 * r.actDur && r.actT < 0.8 * r.actDur) {
			const sides = hands === 'both' ? [-1, 1] : hands === 'right' ? [1] : [r.leadR ? 1 : -1];
			// (By the facing it was asked to play the act at: it may turn toward the eye as it plays it.)
			const asked = parts[played - 1]?.face ?? r.mover.h;
			const face = Math.round((((asked + Math.PI / 4) / (2 * Math.PI)) * FACES + FACES * 4) % FACES) % FACES;
			for (const side of sides) {
				const key = `${r.act} ${side < 0 ? 'L' : 'R'} @${face}`;
				const v = shown.get(key) ?? { sum: 0, n: 0 };
				v.sum += handShown(bones, side, TO_EYE);
				v.n++;
				shown.set(key, v);
			}
		}
	}
	const fails: string[] = [];
	if (sim.rehearsing) fails.push(`the rehearsal of ${parts.length} acts did not finish in its ${budget.toFixed(0)} s (${REHEARSE_EACH} s a part over the acts' own; it was at "${sim.robot.act}")`);
	const missed = circuit.slice(1).map((v, i) => `${names[circuit[i]]}>${names[v]}`).filter((p) => !seenPairs.has(p));
	if (missed.length) fails.push(`${missed.length} of ${circuit.length - 1} act-after-act blends were not played (the first: ${missed[0]})`);
	for (const [k, v] of [...pierce].sort((a, b) => b[1].depth - a[1].depth)) fails.push(`${k}: ${(v.depth * 1000).toFixed(0)} mm, ${v.n} step(s), the deepest ${v.at}`);
	const hidden = [...shown].map(([k, v]) => [k, v.sum / v.n] as const).sort((a, b) => a[1] - b[1]);
	for (const [k, v] of hidden) if (v < SHOWN) fails.push(`hand hidden from the eye: ${k} (turned ${45 * Number(k.split('@')[1])} degrees from the eye) shows ${(v * 100).toFixed(0)}%, under ${SHOWN * 100}%`);
	return {
		fails,
		stats: {
			'acts played, blends among them': `${played} acts, ${seenPairs.size} blends (${circuit.length - 1} pairs asked)`,
			'least room, tightest six (mm)': [...least].sort((a, b) => a[1] - b[1]).slice(0, 6).map(([k, v]) => `${k} ${(v * 1000).toFixed(0)}`).join('; '),
			'acting hands seen from the eye, least six (share of the hand, act middle)': hidden.slice(0, 6).map(([k, v]) => `${k} ${(v * 100).toFixed(0)}%`).join('; '),
		},
	};
}

const t0 = performance.now();
let failed = false;
// The robot's arms against its own body, every act after every other, and the acting hands from the eye.
if (!SEND_ONLY && (!PLANT || PLANT === 'self')) {
	const t = performance.now();
	const { fails, stats } = selfSweep();
	if (fails.length) failed = true;
	for (const f of fails) console.log(`FAIL self: ${f}`);
	console.log(`${fails.length ? 'FAIL' : 'ok  '} self: the robot's arms against its own head, aerial, barrel and other arm, every act after every other, and every acting hand at eight facings, in ${((performance.now() - t) / 1000).toFixed(1)} s`);
	if (!QUIET) for (const [k, v] of Object.entries(stats)) console.log(`       ${k}: ${v}`);
}
// Before anything walks: every named spot can be stood on, and every one of a walker's spots can be reached from every other.
{
	const FOXES = ['beside', 'mark', 'warm', 'watch', 'nest', 'hearth', 'hearthDry', 'pool', ...Object.keys(FINDS)];
	const grids = { robot: new Grid(RB.radius), fox: new Grid(FX.radius) };
	const names = Object.keys(SPOTS) as (keyof typeof SPOTS)[];
	let longest = 0;
	for (const a of names) {
		const fa = FOXES.includes(a);
		const ra = fa ? FX.radius : RB.radius;
		if (nearest(SPOTS[a].x, SPOTS[a].z).d < ra) {
			failed = true;
			console.log(`FAIL spot ${a} (${SPOTS[a].x.toFixed(2)}, ${SPOTS[a].z.toFixed(2)}) is inside ${nearest(SPOTS[a].x, SPOTS[a].z).s?.name}`);
		}
		for (const b of names) {
			if (a >= b || FOXES.includes(b) !== fa) continue;
			const p = (fa ? grids.fox : grids.robot).path([SPOTS[a].x, SPOTS[a].z], [SPOTS[b].x, SPOTS[b].z]);
			if (!p) {
				failed = true;
				console.log(`FAIL no way from ${a} to ${b}`);
			} else if (!fa) longest = Math.max(longest, pathLength(p));
		}
	}
	console.log(`spots: ${names.length} named, all ${failed ? 'NOT ' : ''}clear and reachable; the robot's longest way between two of its own is ${longest.toFixed(1)} m`);
	// The way up the meadow to each find, from each of the fox's own spots, has room to spare (MEADOW_ROOM beyond the
	// fox's body): a thing set down near it, or a body grown a little, must not shut the meadow off.
	const roomy = new Grid(FX.radius + MEADOW_ROOM);
	const shut: string[] = [];
	for (const f of Object.keys(FINDS) as (keyof typeof FINDS)[])
		for (const a of FOXES) if (a !== f && !roomy.path([SPOTS[a as keyof typeof SPOTS].x, SPOTS[a as keyof typeof SPOTS].z], [SPOTS[f].x, SPOTS[f].z])) shut.push(`${a} -> ${f}`);
	if (shut.length) failed = true;
	console.log(`${shut.length ? 'FAIL' : 'ok  '} meadow: every find reached from every fox spot with ${MEADOW_ROOM * 100} cm to spare${shut.length ? `; not: ${shut.join(', ')}` : ''}`);
	// From every place on the ground the fox's body fits (a cell's middle that far from every footprint) and the yard's
	// open cells are within a snap of, there is a way to the hearth. A fox stood close against the stack, where the
	// nearest open cells were a pocket of three between its feet, and had no way anywhere for the rest of the run.
	const back = grids.fox;
	if (PLANT === 'pocket') back.blind = true;
	const home: [number, number] = [SPOTS.hearth.x, SPOTS.hearth.z];
	const yard = back.roomAt(back.snap(home[0], home[1]) ?? home);
	const held: string[] = [];
	let places = 0;
	for (let j = 0; j < back.nz; j++)
		for (let i = 0; i < back.nx; i++) {
			const p = back.centre(i, j);
			if (back.open(p[0], p[1]) || nearest(p[0], p[1]).d < FX.radius || !back.reachable(home, p[0], p[1])) continue;
			places++;
			if (!back.path(p, home)) held.push(`(${p[0].toFixed(2)}, ${p[1].toFixed(2)})`);
		}
	if (held.length) failed = true;
	console.log(`${held.length ? 'FAIL' : 'ok  '} walk back: a way to the hearth from all ${places} places by a footprint the fox fits${held.length ? `; not from ${held.length}: ${held.slice(0, 8).join(', ')}${held.length > 8 ? ', ...' : ''}` : ''}${yard ? '' : ' (the hearth on no open cell)'}`);
}
const track: Track = { robot: [], fox: [] };
for (const [i, seed] of (SEND_ONLY ? [] : SEEDS).entries()) {
	const { fails, stats } = run(seed, MAP && i === 0 ? track : null);
	if (fails.length) failed = true;
	else console.log(`ok   seed ${seed}: ${MINUTES} simulated minutes, ${Math.round((MINUTES * 60) / DT)} steps`);
	for (const f of fails) console.log(`FAIL seed ${seed}: ${f.who}: ${f.what} in ${f.steps} step(s), first at ${f.time.toFixed(2)} s (${(f.time / 60).toFixed(1)} min): ${f.detail}`);
	if (!QUIET) for (const [k, v] of Object.entries(stats)) console.log(`       ${k}: ${v}`);
}
// The fox sent to each place worth finding in turn (seed by seed), of a dry morning; and over the seeds it went
// exploring of its own accord (when they run long enough to give it its mornings).
if (!PLANT) {
	const names: Target[] = [...(Object.keys(FINDS) as FindName[]), 'roof'];
	const unknown = SEND_ONLY?.filter((n) => !(names as string[]).includes(n));
	if (unknown?.length) throw new Error(`--send: no outing is named ${unknown.join(', ')}: ${names.join(', ')}`);
	for (const [i, name] of names.entries()) {
		if (SEND_ONLY && !SEND_ONLY.includes(name)) continue;
		const seed = SEND_SEEDS[i % SEND_SEEDS.length];
		const { fails, stats } = run(seed, null, name);
		if (fails.length) failed = true;
		else console.log(`ok   sent: seed ${seed}, ${name === 'roof' ? `up onto the machine's top (${stats['fox did']?.toString().match(/jump \d+/)?.[0] ?? 'no jumps'})` : `to the ${name}`} and home, ${SEND_MINUTES} simulated minutes`);
		for (const f of fails) console.log(`FAIL sent to the ${name}, seed ${seed}: ${f.who}: ${f.what} in ${f.steps} step(s), first at ${f.time.toFixed(2)} s: ${f.detail}`);
		if (!QUIET) console.log(`       fox did: ${stats['fox did']}`);
	}
	if (MINUTES >= 10 && !SEND_ONLY) {
		if (!TRIPS) failed = true;
		console.log(`${TRIPS ? 'ok  ' : 'FAIL'} finds: of its own accord ${TRIPS} outing(s) up the meadow; reached ${[...FOUND].map(([k, n]) => `${k} ${n}`).join(', ')}`);
		if (!CLIMBS.climb) failed = true;
		console.log(`${CLIMBS.climb ? 'ok  ' : 'FAIL'} climbed: of its own accord ${CLIMBS.climb} outing(s) up the machine; on the roof ${CLIMBS.roof}, peered down ${CLIMBS.peer}, sunned ${CLIMBS.sun}`);
	}
}
if (MAP) await draw(MAP, track);
console.log(`${failed ? 'FAIL' : 'PASS'}: ${SEEDS.length} seed(s) x ${MINUTES} min in ${((performance.now() - t0) / 1000).toFixed(1)} s${PLANT === 'tail' ? ' (the tail made to ignore solids: a FAIL is the right answer)' : PLANT === 'narrow' ? ' (routes and facings planned for a circle only: a FAIL is the right answer)' : PLANT === 'pocket' ? " (a path's ends snapped each on its own: a FAIL is the right answer)" : PLANT ? ` (footprint "${PLANT}" left out of what the walkers know: a FAIL is the right answer)` : ''}`);
process.exit(failed ? 1 : 0);

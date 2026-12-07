/**
 * The proof that nobody in "First fire" passes through anybody or anything: the behaviour simulation (behave.ts) run
 * headless, and every step the bodies posed as the picture poses them (rig.ts `robotBones`, `foxBones`) into their
 * capsules (hull.ts `Hull`: fitted from the meshes the picture draws, every * vertex inside them). Every step it measures:
 *
 *   pair    every capsule of the robot against every capsule of the fox (arms, hands, legs, shoes, barrel, head,
 *           aerial against chest, belly, legs, head, ears, every link of the tail): how far one is into the other
 *   world   every capsule of each against every solid of the world at its height (body.ts `drawnSolids`: the desk's
 *           crate and terminal, the cabinets, drums, crates, stove, post, logs, rocks...), the broadphase a tree of
 *           boxes over the solids
 *   ground  every capsule but the soles' (the robot's shoes and legs, the fox's lower legs: hero-nav-check holds a
 *           planted foot to the ground) against the ground under it
 *   smooth  what the resolution does to the motion, the pose as drawn against the pose as asked for (body.ts
 *           `Give.drawnPts` against `Give.posedPts`: the robot's two hands and its lean, the fox's nose and its tail's
 *           tip): no pop (a second difference in a step more than `POP` over the pose's own) and no shake (a part turning back where its pose
 *           does not, more than `TURNS` times a second). The pose's own motion is the animation's (a shake of the
 *           head, a tail flicked round to be touched, a pose that jumps and that the giving way smooths): only what the
 *           resolution adds is held here
 * Each breach is a record: its kind (`into`: a capsule's mesh into another's, a solid or the ground; `pop`; `shake`),
 * who and which part, what it is into, how bad at worst (metres, or turns a second) and where, and every act it
 * happened in (the robot's act, or idle or walking; the fox's posture and act): what to fix it in.
 *
 * It runs two ways:
 *
 *   rehearsed  every act played by direct asks, each from a fresh start with the other held still, in fair weather
 *              (`REHEARSAL`): each of the robot's acts (behave.ts `ROBOT_ACTS`, at its own place or at the terminal,
 *              the fox sat beside it), the fox standing, sitting, lying and curled with its acts in each, at each of
 *              its places (`SPOTS`, the robot at its keys), the robot's quiet spells with a bird come to it (the fox
 *              held curled in its nest), each scene, the fox after a bird and its outing up onto the machine's roof
 *              asked for (`askedScenes`), and every route each walks between its places (routes.ts `routeLegs`:
 *              each ordered pair of places once, the other held still). Every part meets what those acts bring it to by construction,
 *              however the rest of the behaviour changes: the random minutes are not asked for, so a change elsewhere
 *              does not send them another way
 *   seeded     simulated minutes over several seeds, with the visit's weather and a visitor's presses, pokes and
 *              pointer (as hero-nav-check.ts throws them): what the two come to of their own accord
 *
 * Absolute (`--seeded`, the default with `--minutes`, `--seeds`, `--quick` or `--scene`) it fails (exit 1) on
 * any breach in the seeded minutes. As a ratchet (`--ratchet`, check:hero) the rehearsal is held to
 * scripts/hero-collide-baseline.json, its breaches known when it was set: it fails on a breach not in it (a part into
 * something it was never into) or one worse than its entry by more than `SLACK`; an entry that no longer happens is
 * reported ("run --ratchet --shrink": `--shrink` writes the file without it, never adding one), so the baseline only
 * ever shrinks. Then 3 minutes of seeds 1 and 2 are run and their breaches the rehearsal does not have are listed,
 * not held. Fix an entry where it comes from (the act's pose keys, timing or approach), one entry a commit. It also
 * times the hull (posing it, the broadphase and every query) per step: the CPU cost of collision in a frame. The
 * rehearsal's parts run in `JOBS` processes at once.
 *
 *   bun scripts/hero-collide-check.ts --ratchet       the rehearsal against the baseline, then the seeded minutes (check:hero)
 *   bun scripts/hero-collide-check.ts --ratchet --shrink
 *                                                     and the baseline written without what no longer happens
 *   bun scripts/hero-collide-check.ts --ratchet --plant tail
 *                                                     the fox's tail ignores the solids (behave.ts `Sim.fault('tail')`):
 *                                                     breaches not in the baseline, must FAIL
 *   bun scripts/hero-collide-check.ts --ratchet --plant blind
 *                                                     the fox's tail's and head's solvers keep out of things a shape
 *                                                     0.6 of the drawn one's (behave.ts `Sim.fault('blind')`):
 *                                                     `blind` breaches, must FAIL
 *   bun scripts/hero-collide-check.ts --ratchet --only 'scene pet,scene greet'
 *                                                     a quick partial ratchet: only those parts (see ONLY)
 *   bun scripts/hero-collide-check.ts --ratchet --only changed
 *                                                     only the parts the change since the map reaches (scripts/part-map.ts:
 *                                                     a whole ratchet that passes writes scripts/hero-collide-map.json)
 *   bun scripts/hero-collide-check.ts --rehearsal [--only robot|fox|spell|scene]
 *                                                     the rehearsal alone, every breach (--only: those parts)
 *   bun scripts/hero-collide-check.ts                 10 simulated minutes each of seeds 1, 2, 3, 4, every breach
 *   bun scripts/hero-collide-check.ts --quick         3 minutes each of seeds 1, 2
 *   bun scripts/hero-collide-check.ts --minutes 30 --seeds 5,6
 *   bun scripts/hero-collide-check.ts --scene bird@600 --minutes 15 --seeds 1
 *                                                     those scenes asked for, as hero-timeline.ts `--scene` asks
 *   --why  with each breach, what the two were doing;  --top 12  how many breaches to print a run
 *   --part <n|name> --at t [--span s]  a moment of a part, step by step: what both do, the arm and the head, each
 *     part's giving way and motion, told as a jump, jitter (from giving way or in the pose) or smooth (`INSPECT`)
 */
// (engine.ts first: world.ts and shaders.wgsl.ts import each other through it.)
import { writeFileSync } from 'node:fs';
import '../client/lib/hero/engine';
import { type RouteWalker, routeLegs, routeStarts, walkRoutes } from '../client/lib/hero/routes';
import { DT, HEAD_FIT_NOSE, OPENING, SPOTS, Sim, type SimInput, askedScenes } from '../client/lib/hero/behave';
import { Hull, WHO_HULL } from '../client/lib/hero/hull';
import { SQ_REHEARSAL, legAt, squirrelBones } from '../client/lib/hero/squirrel';
import { type Give, drawnSolids } from '../client/lib/hero/body';
import { type M4, type V3, rng } from '../client/lib/hero/math';
import { ABONE, foxBones, robotBones } from '../client/lib/hero/rig';
import { weatherAt } from '../client/lib/hero/sky';
import { layWorld } from '../client/lib/hero/scene';
import { BONE, CATWALK, CRATES, FLOOR, SOLIDS, SURFACES, WALK, drawnGroundAt, heapDepth } from '../client/lib/hero/world';
import { heavyProcess } from './heavy';
import { CONTROLS, DEFAULT_JOBS, changedParts, light, readMap, recorder, runPool, servePool } from './part-map';
import { AT, PARTS, PROJECTS, WORKS_ACTS, worksBalls } from '../client/lib/hero/projects';
import { type Part, foxHeld, robotActParts, robotHeld, sceneParts, spellPart, worksParts } from './hero-rehearsal';
import { solidDist3 } from '../client/lib/hero/body';

const arg = (name: string): string | undefined => {
	const i = process.argv.indexOf(`--${name}`);
	return i < 0 ? undefined : (process.argv[i + 1] ?? '');
};
const has = (name: string) => process.argv.includes(`--${name}`);
/** The breaches of the rehearsal known when the ratchet was set (`--ratchet`), each at its worst. Only ever fewer and smaller (`--shrink`). */
type Baseline = { breaches: Breach[] };
const BASELINE = new URL('./hero-collide-baseline.json', import.meta.url).pathname;
const RATCHET = has('ratchet');
const base: Baseline | null = RATCHET ? await Bun.file(BASELINE).json() : null;
const QUICK = has('quick') || RATCHET;
const MINUTES = Number(arg('minutes') ?? (QUICK ? 3 : 10));
const SEEDS = (arg('seeds') ?? (QUICK ? '1,2' : '1,2,3,4')).split(',').map(Number);
const PLANT = arg('plant');
/**
 * How far the fox's tail or head as drawn may be in a solid while its solver has it clear before that is a `blind`
 * breach (metres): each solver keeps the drawn mesh 3 mm clear (body.ts `Give`; behave.ts `tailHull`, `headMesh`),
 * so none, but for the step the body moves after they are solved.
 */
const BLIND = 0.005;
/** The solver a fox piece is fitted by, if a tail's or a head's (its head, jaw and ears): whose `deep` 0 says clear. */
const solverOf = (sim: Sim, part: string): Give | null => (part.startsWith('foxTail') ? sim.fox.tail : /^fox(Head|Jaw|Ear)/.test(part) ? sim.fox.head : null);
if (PLANT && PLANT !== 'tail' && PLANT !== 'blind') throw new Error(`--plant: tail or blind (got ${PLANT})`);
/** The rehearsal (`--rehearsal`, `--ratchet`, `--write-baseline`); its part `--part n` alone, as one of the processes that run it, printing its breaches as JSON. */
const REHEARSE = RATCHET || has('rehearsal') || has('write-baseline');
const PART = arg('part');
/**
 * `--only <name>[,<name>...]`: those parts of the rehearsal alone (a part's whole name or its first words: `scene pet`,
 * `works feeder`, `robot`). With `--ratchet` it is a quick partial ratchet for a change to those parts: new and worse
 * entries are held as ever, gone ones are not told (the other parts did not run), `--shrink` is refused, and (collide)
 * the seeded minutes are skipped. check:hero always runs the whole. `--only changed`: the parts the change since the map
 * reaches (`CHANGED`).
 */
const ONLY = arg('only')?.split(',').map((s) => s.trim());
const chosen = (name: string) => (CHANGED ? CHANGED.run === null || CHANGED.run.has(name) : !ONLY || ONLY.some((o) => name === o || name.startsWith(`${o} `)));
if (ONLY && has('shrink')) throw new Error('--only with --shrink: the baseline only shrinks from a whole run');
/** How many persistent worker processes run the rehearsal's parts at once. */
const JOBS = Math.max(1, Number(arg('jobs') ?? DEFAULT_JOBS));
const WORKER = has('worker');
/** How many legs of the routes a part of the rehearsal walks. */
const LEGS_A_PART = 6;
const WHY = has('why');
/**
 * `--part n --dump file@t1,t2,...`: the bones of both bodies as posed at those seconds of the part, and the kettle's
 * when the robot carries it, written to file as JSON ({t, bones, kettle}[], each bone 16 numbers), for a picture of the
 * moment (scratch strip tools draw them).
 */
const DUMP = arg('dump')?.match(/^(.+)@([\d.,]+)$/) ?? null;
const dumped: { t: number; bones: number[][]; kettle: number[] | null }[] = [];
const TOP = Number(arg('top') ?? 8);
/** `--trace head|tail|armL|armR|lean@from-to`: that solver (the fox's head or tail, the robot's arms or lean), step by step, between two times (seconds). */
const TRACE = arg('trace')?.match(/^(head|tail|armL|armR|lean)@([\d.]+)-([\d.]+)$/) ?? null;
const traced = (sim: Sim, w: string): Give => (w === 'head' ? sim.fox.head : w === 'tail' ? sim.fox.tail : w === 'lean' ? sim.robot['lean'] : sim.robot.armGives[w === 'armL' ? 0 : 1]);
/**
 * `--part <n|name> --at t [--span s]`: the moment inspected, each step from t - s to t + s (s 0.1 by default). Each
 * line is one step:
 * - what both are doing, when it changes (their acts, how far into each, the fox's posture, the scene and its phase);
 * - the arm nearer the fox's head (the one that leads), from its shoulder: the head how far off, flat and how much
 *   lower, the elbow how much over the head and how far from it flat, and the hand how far from where the pose put it
 *   (its solver's target);
 * - each smoothness part (`SMOOTH`): how far it gave way from its pose (mm), its second difference as drawn and as
 *   posed (mm a step), `<` where its motion turned back as drawn, `<p` as posed;
 * - the deepest the two bodies' meshes are into each other, and which pieces.
 * Then each part over the span, told as a jump (a pop with no back and forth), jitter from giving way (it turns back
 * as drawn, its pose does not: the solver fights something), jitter in the pose itself (what it was asked to do turns
 * back: an act, a look, a target that moves), or smooth. Prints no breaches; the part runs only to t + s.
 */
const INSPECT = arg('at') === undefined ? null : { at: Number(arg('at')), span: Number(arg('span') ?? 0.1) };
if (INSPECT && PART === undefined) throw new Error('--at: name the part (--part n|name)');
/** A part of the rehearsal by its index or its name (`scene pet`, `robot kettleGrab`). */
function partOf(p: string): number {
	if (/^\d+$/.test(p)) return Number(p);
	const i = REHEARSAL.findIndex((r) => r.name === p);
	if (i < 0) throw new Error(`--part: no part "${p}" (${REHEARSAL.map((r) => r.name).join(', ')})`);
	return i;
}
const inspected: string[] = [];
/** Per smoothness part over the span: turns back as drawn and as posed, the worst pop (mm a step past its pose's), the most it gave way (mm). */
const inspectSum = new Map<string, { backD: number; backP: number; pop: number; give: number }>();
const mm = (v: number) => (v * 1000).toFixed(1);
const at3 = (m: M4): V3 => [m[12], m[13], m[14]];
/** One step of the moment inspected (`INSPECT`), from the step's history of each smoothness part (`hist`, last three). */
function inspectStep(sim: Sim, bones: M4[], hist: [V3, V3][][], last: { doing: string }) {
	const r = sim.robot;
	const f = sim.fox;
	const key = `${r.act}|${f.posture}|${f.act}|${sim.scene.name}|${sim.scene.phase}`;
	if (key !== last.doing) inspected.push(`  robot "${r.act}" from ${r.actT.toFixed(2)} of ${r.actDur.toFixed(2)} s; fox ${f.posture} "${f.act}" from ${f.actT.toFixed(2)} s; scene ${sim.scene.name ?? '-'}/${sim.scene.phase || '-'}`);
	last.doing = key;
	const head = at3(bones[ABONE.foxHead]);
	const lr = r.leadR ? 1 : 0;
	const sh = at3(bones[lr ? ABONE.robotArmR : ABONE.robotArmL]);
	const el = at3(bones[lr ? ABONE.robotForeR : ABONE.robotForeL]);
	const flat = (a: V3, b: V3) => Math.hypot(a[0] - b[0], a[2] - b[2]);
	const [hd, hp] = both(r.armGives[lr], 2);
	const arm = `arm ${lr ? 'R' : 'L'}: head ${mm(flat(sh, head))} flat, ${mm(sh[1] - head[1])} under the shoulder; elbow ${mm(el[1] - head[1])} over it, ${mm(flat(el, head))} off; hand ${mm(Math.hypot(hd[0] - hp[0], hd[1] - hp[1], hd[2] - hp[2]))} from its target`;
	const parts = SMOOTH.map((w, n) => {
		const h = hist[n];
		if (h.length < 3) return `${w.name} -`;
		const d2 = (k: 0 | 1) => Math.hypot(h[2][k][0] - 2 * h[1][k][0] + h[0][k][0], h[2][k][1] - 2 * h[1][k][1] + h[0][k][1], h[2][k][2] - 2 * h[1][k][2] + h[0][k][2]);
		const back = (k: 0 | 1) => {
			const v0 = [0, 1, 2].map((i) => h[1][k][i] - h[0][k][i]);
			const v1 = [0, 1, 2].map((i) => h[2][k][i] - h[1][k][i]);
			return Math.hypot(...v0) / DT > 0.1 && Math.hypot(...v1) / DT > 0.1 && v0[0] * v1[0] + v0[1] * v1[1] + v0[2] * v1[2] < 0;
		};
		const give = Math.hypot(h[2][0][0] - h[2][1][0], h[2][0][1] - h[2][1][1], h[2][0][2] - h[2][1][2]);
		const s = inspectSum.get(w.name) ?? { backD: 0, backP: 0, pop: 0, give: 0 };
		s.backD += back(0) ? 1 : 0;
		s.backP += back(1) ? 1 : 0;
		s.pop = Math.max(s.pop, d2(0) - d2(1));
		s.give = Math.max(s.give, give);
		inspectSum.set(w.name, s);
		return `${w.name} ${mm(give)} ${mm(d2(0))}/${mm(d2(1))}${back(0) ? ' <' : ''}${back(1) ? ' <p' : ''}`;
	});
	const md = hull.meshDepth(WHO_HULL.robot, WHO_HULL.fox);
	const into = md.depth > 0 ? `; ${WHO[hull.pieces[md.a].who]} ${hull.pieces[md.a].part} into ${WHO[hull.pieces[md.b].who]} ${hull.pieces[md.b].part} ${mm(md.depth)}` : '';
	inspected.push(`${sim.time.toFixed(3)} ${arm} | ${parts.join(' | ')}${into}`);
}
/** The moment inspected, printed, and each part's motion over it told. */
function inspectPrint(label: string) {
	if (!INSPECT) return;
	console.log(`${label} from ${(INSPECT.at - INSPECT.span).toFixed(3)} to ${(INSPECT.at + INSPECT.span).toFixed(3)} s (mm; a part: gave way, second difference drawn/posed, < turned back, <p turned back as posed):`);
	for (const l of inspected) console.log(l);
	for (const [name, s] of inspectSum) {
		const what =
			s.backP >= 3
				? `jitter in the pose itself: turned back ${s.backP} times as posed (${s.backD} as drawn); what it is asked to do goes back and forth`
				: s.backD >= 3
					? `jitter from giving way: turned back ${s.backD} times as drawn, ${s.backP} as posed; its solver fights something`
					: s.pop > POP
						? `a jump: ${mm(s.pop)} mm in a step past its pose's, no back and forth`
						: 'smooth';
		console.log(`  ${name}: ${what}; gave way up to ${mm(s.give)} mm`);
	}
}
/** Nothing may be further than this into anything, in any step. */
const LIMIT = 0.002;
/** A step whose second difference of a part as drawn is over this more than its pose's own is a pop. */
const POP = 0.012;
/** And turning back (its velocity reversed, both ways over 0.1 m/s) more than this many times a second, over a second, is a shake. */
const TURNS = 6;
/**
 * How much worse than its baseline entry a breach may be before the ratchet fails: a tenth, and at least this much
 * (metres into or of a pop, turns a second). Any change to what the two do sends their minutes another way, and a
 * breach a little deeper by that is not a new one; a part into something new is, however shallow.
 */
const SLACK = { into: 0.001, pop: 0.003, shake: 1, float: 0.003 };
const slack = (b: Breach) => Math.max(SLACK[b.kind], b.worst * 0.1);
/**
 * A breach: a kind, who, which part, what it is into (`into`: a capsule of the other body, a solid, the ground), how
 * bad at worst (metres; a shake's turns a second) and where that was, and the acts it happened in (both bodies' for
 * the two in each other).
 */
/**
 * One kind of breach at its worst over the run. A baseline entry raised by hand past what the ratchet would take says
 * why in `note` (what made it deeper, and what is to bring it down again): a shrink keeps it.
 */
type Breach = { kind: 'into' | 'pop' | 'shake' | 'float' | 'blind'; who: string; part: string; into: string; worst: number; at: string; acts: string[]; note?: string };
const keyOf = (b: Breach) => `${b.kind} | ${b.who} ${b.part} | ${b.into}`;
const show = (b: Breach) => `${b.kind === 'into' ? `${b.who} ${b.part} into ${b.into}` : b.kind === 'blind' ? `${b.who} ${b.part} into ${b.into}, its solver blind to it` : b.kind === 'float' ? `${b.who} ${b.part} off ${b.into}` : `${b.kind} of ${b.who} ${b.part}`}: ${b.kind === 'shake' ? `${b.worst} turns/s` : `${(b.worst * 1000).toFixed(1)} mm`}`;
/** The two as one, worst of both, every act of both. */
const merge = (a: Breach | undefined, b: Breach): Breach => {
	if (!a) return b;
	const w = b.worst > a.worst ? b : a;
	return { ...w, acts: [...new Set([...a.acts, ...b.acts])].sort() };
};

layWorld();
// (The world as drawn, with the kettle on its stove and without: the robot carries it off in the tail fire.)
const solids = drawnSolids(true);
const solidsBare = drawnSolids(false);
const hull = new Hull().setWorld(solids);
const caps = hull.caps;
const pieceIx = new Map(hull.pieces.map((p, i) => [p.bone, i]));
const WHO = ['robot', 'fox', 'bird A', 'bird B', 'squirrel'];
/** What each body is at: the robot's act (or idle, walking), the fox's posture and act. */
/** In a part of the rehearsal that walks the routes: who walks them, and the leg it is on (from > to). */
let walkingLeg: [number, () => string] | null = null;
const actOf = (sim: Sim, who: number) => {
	if (who === WHO_HULL.squirrel) {
		const l = legAt(sim.squirrel.legs, sim.time);
		return `squirrel ${l?.kind === 'still' ? l.act : (l?.kind ?? 'away')} on ${l?.where ?? 'gone'}`;
	}
	const w = who === WHO_HULL.robot ? sim.robot : sim.fox;
	const act = w.act || (w.mover.still ? 'idle' : walkingLeg && walkingLeg[0] === who ? `walking ${walkingLeg[1]()}` : 'walking');
	return who === WHO_HULL.robot ? `robot ${act}` : `fox ${sim.fox.posture} ${act}`;
};
/** The robot's forearms, its hands at their ends: they hold what it builds (projects.ts). */
const FORE = new Set<number>([ABONE.robotForeL, ABONE.robotForeR]);
/** What the robot builds, by part (the `works` breaches' parts). */
const WORKS_PART = PARTS.map((p) => p.name);
/** The solid standing for each part's project once built (world.ts `works-<project>`, where there is one): the one it may be inside. */
const WORKS_OWN = PARTS.map((p) => PROJECTS[p.project].own ?? `works-${PROJECTS[p.project].name}`);
/** The squirrel's hind feet (they stand on what it is on: `float`), and how far off it they may be. */
const SQ_FEET = pieceIx.get(BONE.sqHind) as number;
const SQ_FLOAT = 0.02;
/**
 * What else it stands on that the walkers' solids do not have as drawn: the crates' tops (world.ts `CRATES`, stood on
 * the floor or on another), the catwalk's top rail.
 */
const CRATE_TOPS = CRATES.map((c) => ({ name: c.up > 0 ? 'crate (stacked)' : 'crate top', x: c.x, z: c.z, hx: c.w / 2, hz: c.d / 2, yaw: c.yaw, h: FLOOR + c.up + c.h }));
const RAIL_TOP = { y: CATWALK.y + 1.0, z: CATWALK.z1, r: 0.028 };
/** The soles: the robot's shoes and legs, the fox's lower legs and paws (they stand on the ground: hero-nav-check). */
const SOLE = new Set<number>([ABONE.robotFootL, ABONE.robotFootR, ABONE.foxLFl, ABONE.foxRFl, ABONE.foxLHl, ABONE.foxRHl]);
/**
 * Each part held to no pop and no shake: where it was drawn this step, and where its pose alone would have put it
 * (the same where nothing gave way).
 */
const SMOOTH: { who: number; name: string; at: (sim: Sim) => [drawn: V3, posed: V3] }[] = [
	...(['hand L', 'hand R'] as const).map((name, i) => ({ who: WHO_HULL.robot, name, at: (sim: Sim) => both(sim.robot.armGives[i], 2) })),
	{ who: WHO_HULL.robot, name: 'lean', at: (sim: Sim) => both(sim.robot['lean']) },
	{ who: WHO_HULL.fox, name: 'nose', at: (sim: Sim) => both(sim.fox.head, HEAD_FIT_NOSE) },
	{ who: WHO_HULL.fox, name: 'tail', at: (sim: Sim) => both(sim.fox.tail) },
];
/** A solver's point `j` (by default its last: the tail's tip; an arm's hand is its third; the head's nose, behave.ts `HEAD_FIT_NOSE`) as drawn and as posed. */
function both(g: Give, j = -1): [V3, V3] {
	const posed = g.posedPts();
	const drawn = g.drawnPts();
	if (!posed || !drawn) return [[0, 0, 0], [0, 0, 0]];
	return [drawn.at(j) as V3, posed.at(j) as V3];
}

/** What drives a run: the input of each step (`t`, its second), and when it is over (before `steps`). */
type Drive = { steps: number; input: (t: number, input: SimInput) => void; done?: () => boolean; label: string };
/** The seeded minutes: the visit's weather, presses, copies, pokes, sends and the pointer, as hero-nav-check throws them. */
function seeded(seed: number): { sim: Sim; drive: Drive } {
	const sim = new Sim(seed);
	if (PLANT === 'tail' || PLANT === 'blind') sim.fault(PLANT);
	if (arg('scene')) sim.asked = askedScenes(arg('scene') ?? '');
	const r = rng(seed * 31 + 5);
	let nextPress = 50 + 90 * r();
	let nextPoke = 20 + 60 * r();
	let nextCopy = 45 + 100 * r();
	let nextSend = 15 + 40 * r();
	let ptrUntil = 0;
	let ptrFrom = 10;
	const ptr: V3 = [0, 0.1, 2];
	const input = (t: number, input: SimInput) => {
		input.weather = weatherAt(t, { seed, origin: 0 });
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
	};
	return { sim, drive: { steps: Math.round((MINUTES * 60) / DT), input, label: `seed ${seed}` } };
}

/** The fox's places to stand, sit, lie and curl at, and its acts in each posture (with each act's length, as behave.ts plays it). */
const FOX_SPOTS = ['beside', 'mark', 'markOut', 'warm', 'watch', 'nest', 'pool', 'hearth', 'hearthDry'] as const;
const FOX_DOES = {
	stand: [['shake', 1.1], ['stretch', 2.3], ['sniff', 1.4], ['happy', 1.5], ['pawLift', 1.2], ['sneeze', 0.75], ['dig', 1.6], ['alert', 0.4], ['tailTouch', 2]],
	sit: [['yawn', 1.9], ['scratchEar', 1.4], ['watchKeys', 2], ['sleepyLook', 1.6], ['content', 1.5]],
	lie: [['yawn', 1.8], ['shiver', 0.9], ['sleepyLook', 1.6]],
	curl: [],
} as const;
/** The routes' legs in parts of `LEGS_A_PART`. */
const routeParts = (who: RouteWalker): Part[] => {
	const all = routeLegs(who);
	const n = Math.ceil(all.length / LEGS_A_PART);
	return Array.from({ length: n }, (_, c): Part => {
		const legs = all.slice(c * LEGS_A_PART, (c + 1) * LEGS_A_PART);
		return {
			name: `${who} routes ${c + 1}/${n}: ${legs[0][0]} > ${legs.map((l) => l[1]).join(' > ')}`,
			secs: 30 * legs.length + 30,
			at: routeStarts(who, legs),
			start: (sim) => {
				const w = walkRoutes(sim, who, legs);
				walkingLeg = [who === 'robot' ? WHO_HULL.robot : WHO_HULL.fox, () => `${legs[w.leg()][0]} > ${legs[w.leg()][1]}`];
				return w.done;
			},
		};
	});
};
const REHEARSAL: Part[] = [
	// Each of the robot's acts, at its place or as it stands at its keys, the fox sat beside it.
	...robotActParts(),
	// The fox at each of its places, in each posture, its acts in it played one after another.
	...FOX_SPOTS.flatMap((spot) =>
		(['stand', 'sit', 'lie', 'curl'] as const).map((posture): Part => ({
			name: `fox ${posture} at ${spot}`,
			secs: 40,
			at: { ...OPENING, fox: SPOTS[spot], foxPosture: 'stand' },
			start: (sim) => {
				robotHeld(sim);
				const fox = sim.fox;
				const at = SPOTS[spot];
				let over = false;
				fox.interrupt(
					(function* () {
						yield* fox.goTo(at.x, at.z, at.face, 0.6);
						yield* fox.settle(posture);
						for (const [act, dur] of FOX_DOES[posture]) yield* fox.play(act, dur);
						yield* fox.wait(2);
						over = true;
					})(),
				);
				return () => over;
			},
		})),
	),
	// Every route each walks, the other held still.
	...routeParts('robot'),
	...routeParts('fox'),
	// The robot's quiet spells, a bird come to it; then each scene, the fox after a bird and its outing up onto the
	// machine's roof, asked for from the first second; over a few seconds after it is.
	spellPart('still'),
	spellPart('palm'),
	...sceneParts(['pet', 'comfort', 'greet', 'sleep', 'tailFire', 'bird', 'roof', 'thorn']),
	// The squirrel's visits (squirrel.ts `SQ_REHEARSAL`): asked for from the first second, the two held at the robot's
	// keys; to the wood's edge again. The feeder's raid with the feeder built and its tray full.
	...SQ_REHEARSAL.map(({ name, kind, secs, feeder, baffle }): Part => ({
		name,
		secs,
		at: OPENING,
		start: (sim) => {
			robotHeld(sim);
			foxHeld(sim);
			if (feeder) {
				PARTS.forEach((p, k) => {
					if (p.project === 0 || (baffle && p.name === 'baffle')) sim.works.at[k] = AT.fitted;
				});
				sim.works.fill = 1;
			}
			sim.squirrel.ask(1, kind);
			return () => sim.time > 2 && sim.squirrel.gone;
		},
	})),
	// The fox after the squirrel (behave.ts `Fox.chasePart`): asked for from the first second, the fox stood out on the
	// pad where it will see it come, the robot stood at its keys (not a rehearsal, which the fox's own doings wait out);
	// over ten seconds after the fox gives up.
	{
		name: 'squirrel chase',
		secs: 120,
		at: { ...OPENING, fox: { x: -1.9, z: 1.3, face: Math.PI }, foxPosture: 'stand' },
		start: (sim) => {
			sim.robot.interrupt(
				(function* () {
					for (;;) yield;
				})(),
			);
			sim.asked = askedScenes('chase@1');
			let on = false;
			let off = Infinity;
			return () => {
				if (sim.fox.chaseOn) on = true;
				else if (on && off === Infinity) off = sim.time + 10;
				return sim.time > off;
			};
		},
	},
	// What the robot builds (projects.ts), from its start to its end.
	...worksParts(),
];
/** Which parts ran which lines (scripts/part-map.ts): written by a whole ratchet that passes, read by `--only changed`. */
const MAP = new URL('./hero-collide-map.json', import.meta.url).pathname;
/** `--only changed`: the parts the change since the map reaches, or every part (`run` null, a whole run) when it cannot tell. */
const CHANGED = REHEARSE && ONLY?.join(',') === 'changed' ? changedParts(readMap(MAP), MAP, import.meta.path, REHEARSAL.map((p) => p.name), '') : undefined;
if (CHANGED) for (const l of CHANGED.told) console.log(l);
if (CHANGED?.run?.size === 0) {
	console.log('PASS: the change reaches no part of the rehearsal');
	process.exit(0);
}
/** Only some of the parts run: a partial ratchet. */
const PARTIAL = ONLY !== undefined && CHANGED?.run !== null;
/** A whole ratchet that passes records the map (scripts/part-map.ts): every part run probed. */
const RECORD = RATCHET && !PARTIAL && !PLANT ? recorder(MAP, import.meta.path, REHEARSAL.map((p) => p.name), '') : null;
/** A partial run of a few parts, and each of its parts' processes, takes no heavy slot (part-map.ts `light`). */
const LIGHT = light(CHANGED);
// One of the Mac's heavy slots while this runs (none more when a run that holds one started it): scripts/heavy.ts.
if (!LIGHT && !WORKER) await heavyProcess('hero-collide-check');
/** The rehearsal's part `n` (in the order of `REHEARSAL`): from a fresh start, in fair weather, nobody touching anything. */
function rehearsed(n: number): { sim: Sim; drive: Drive } {
	walkingLeg = null;
	const p = REHEARSAL[n];
	const sim = new Sim(1, SOLIDS, p.at);
	if (PLANT === 'tail' || PLANT === 'blind') sim.fault(PLANT);
	const done = p.start(sim);
	return { sim, drive: { steps: Math.round(p.secs / DT), input: () => {}, done, label: p.name } };
}

function run(sim: Sim, drive: Drive) {
	const input: SimInput = { pointer: [0, -50, 0], push: 0, pressed: -1e9, poked: [-1e9, -1e9] };
	const steps = drive.steps;
	const seed = drive.label;
	const bones: M4[] = [];
	const worst = new Map<string, Breach>();
	const breach = (b: Omit<Breach, 'at' | 'acts'>, act: string, at: string) => {
		const k = keyOf({ ...b, at, acts: [] });
		const w = worst.get(k);
		if (w && b.worst <= w.worst && w.acts.includes(act)) return;
		worst.set(k, merge(w, { ...b, at, acts: [act] }));
	};
	let cost = 0;
	let costMax = 0;
	let near = 0;
	// Smoothness: each part's last three places, as drawn and as posed, and its turns of its own.
	const hist = SMOOTH.map(() => [] as [V3, V3][]);
	const turns = SMOOTH.map(() => [] as number[]);
	const contacts: ReturnType<Hull['pairs']> = [];
	const inspecting = { doing: '' };
	let kettleOn = true;
	hull.setWorld(solids);
	let k = 0;
	for (; k < steps && !drive.done?.(); k++) {
		const t = (k + 1) * DT;
		drive.input(t, input);
		if (TRACE) traced(sim, TRACE[1]).log = t >= Number(TRACE[2]) && t <= Number(TRACE[3]) ? (l) => console.log(`${t.toFixed(3)} ${l}`) : null;
		sim.step(input);

		robotBones(sim.robot.pose, bones);
		foxBones(sim.fox.pose, bones);
		// The squirrel, while it is in the clearing (squirrel.ts): posed and held like the two.
		const sqLeg = legAt(sim.squirrel.legs, sim.time);
		const sqHere = !!sqLeg && sqLeg.where !== 'gone';
		squirrelBones(bones, sim.squirrel.legs, sim.time);
		hull.on[WHO_HULL.squirrel] = sqHere;
		if (DUMP) for (const w of DUMP[2].split(',').map(Number)) if (Math.abs(t - w) < DT / 2) dumped.push({ t, bones: bones.map((m) => (m ? [...m] : [])), kettle: sim.robot.kettle ? [...sim.robot.kettle] : null });
		const c0 = performance.now();
		if (!sim.robot.kettle !== kettleOn) hull.setWorld((kettleOn = !sim.robot.kettle) ? solids : solidsBare);
		hull.pose(bones, sqHere ? [WHO_HULL.robot, WHO_HULL.fox, WHO_HULL.squirrel] : [WHO_HULL.robot, WHO_HULL.fox]);
		contacts.length = 0;
		hull.pairs(0.02, contacts);
		const dc = performance.now() - c0;
		cost += dc;
		costMax = Math.max(costMax, dc);
		// The meshes themselves where their bounds meet: the two bodies, each against the world's solids, the ground.
		const found: { a: number; into: string; acts: string; depth: number; p: V3 }[] = [];
		const both2 = `${actOf(sim, WHO_HULL.robot)}; ${actOf(sim, WHO_HULL.fox)}`;
		if (contacts.some((c) => c.depth > 0)) {
			const md = hull.meshDepth(WHO_HULL.robot, WHO_HULL.fox);
			if (md.depth > 0) found.push({ a: md.a, into: `${WHO[hull.pieces[md.b].who]} ${hull.pieces[md.b].part}`, acts: both2, depth: md.depth, p: md.p });
		}
		// The squirrel into neither of the two (the fox never catches it), and its hind feet on what it stands on.
		if (sqHere && sqLeg) {
			for (const other of [WHO_HULL.robot, WHO_HULL.fox]) {
				const md = hull.meshDepth(WHO_HULL.squirrel, other);
				if (md.depth > 0) found.push({ a: md.a, into: `${WHO[hull.pieces[md.b].who]} ${hull.pieces[md.b].part}`, acts: `${actOf(sim, WHO_HULL.squirrel)}; ${actOf(sim, other)}`, depth: md.depth, p: md.p });
			}
			// (Sat, foraging, eating, at rest upright: not in a leap, a run's bound or on the ladder.)
			if (sqLeg.kind === 'still' && sqLeg.u[1] > 0.9) {
				// (Its soles: the places of the piece within a centimetre of its lowest; the gap is the least of any to what is under it.)
				const m = bones[BONE.sqHind];
				const at = hull.pieces[SQ_FEET].at;
				const pts: V3[] = [];
				for (let i = 0; i < at.length; i += 3) pts.push([m[0] * at[i] + m[4] * at[i + 1] + m[8] * at[i + 2] + m[12], m[1] * at[i] + m[5] * at[i + 1] + m[9] * at[i + 2] + m[13], m[2] * at[i] + m[6] * at[i + 1] + m[10] * at[i + 2] + m[14]]);
				const lowest = Math.min(...pts.map((q) => q[1]));
				let gap = Infinity;
				let on = '';
				let low: V3 = pts[0];
				for (const q of pts) {
					if (q[1] > lowest + 0.01) continue;
					const tries: [number, string][] = [[q[1] - drawnGroundAt(q[0], q[2]), 'the ground'], ...[...(kettleOn ? solids : solidsBare), ...CRATE_TOPS].map((k): [number, string] => [solidDist3(k, q), k.name])];
					// (On the rail its feet grip it either side of its top: within a foot's width of it across.)
					if (q[0] > CATWALK.x0 && q[0] < CATWALK.x1 && Math.abs(q[2] - RAIL_TOP.z) < 0.07) tries.push([q[1] - (RAIL_TOP.y + RAIL_TOP.r), 'the catwalk rail']);
					for (const [d, n] of tries) if (d < gap) [gap, on, low] = [d, n, q];
				}
				if (gap > SQ_FLOAT) breach({ kind: 'float', who: 'squirrel', part: 'hind feet', into: sqLeg.where, worst: gap }, actOf(sim, WHO_HULL.squirrel), `(${low.map((v) => v.toFixed(2)).join(', ')}) over ${on}, ${seed}, ${sim.time.toFixed(2)} s`);
			}
		}
		const touching: ReturnType<Hull['pairs']> = [];
		hull.world(0, touching);
		for (const c of touching) {
			if (!c.solid) continue;
			const cap = caps[c.i];
			for (const b of cap.bone === cap.bone2 ? [cap.bone] : [cap.bone, cap.bone2]) {
				const pi = pieceIx.get(b) as number;
				const m = hull.meshInSolid(pi, c.solid);
				if (m.depth > 0) found.push({ a: pi, into: c.solid.name, acts: actOf(sim, hull.pieces[pi].who), depth: m.depth, p: m.p });
				// The fox's tail or head in a solid while its solver has it clear (body.ts `Give`'s `deep` 0): the
				// solver and the drawn mesh are not one shape. Never in the baseline: any is a failure.
				if (m.depth > BLIND && solverOf(sim, hull.pieces[pi].part)?.deep === 0)
					breach({ kind: 'blind', who: 'fox', part: hull.pieces[pi].part, into: c.solid.name, worst: m.depth }, actOf(sim, WHO_HULL.fox), `(${m.p.map((v) => v.toFixed(2)).join(', ')}), ${seed}, ${sim.time.toFixed(2)} s`);
			}
		}
		const g = hull.meshGround(drawnGroundAt, (pi) => !SOLE.has(hull.pieces[pi].bone));
		// (Up on the machine, its floor is that place's top: world.ts `SURFACES`.)
		const lv = g.depth > 0 ? hull.levelAt(g.p[0], g.p[1], g.p[2]) : 0;
		if (g.depth > 0) found.push({ a: g.a, into: lv ? `the ${SURFACES[lv].name}'s top` : 'the ground', acts: actOf(sim, hull.pieces[g.a].who), depth: g.depth, p: g.p });
		// (And the tail or the head under a floor while its solver has it clear: the same failure. Each one's
		// deepest piece.)
		for (const solver of [sim.fox.tail, sim.fox.head]) {
			if (solver.deep !== 0) continue;
			const gt = hull.meshGround(drawnGroundAt, (pi) => solverOf(sim, hull.pieces[pi].part) === solver);
			if (gt.depth <= BLIND) continue;
			const lt = hull.levelAt(gt.p[0], gt.p[1], gt.p[2]);
			breach({ kind: 'blind', who: 'fox', part: hull.pieces[gt.a].part, into: lt ? `the ${SURFACES[lt].name}'s top` : 'the ground', worst: gt.depth }, actOf(sim, WHO_HULL.fox), `(${gt.p.map((v) => v.toFixed(2)).join(', ')}), ${seed}, ${sim.time.toFixed(2)} s`);
		}
		// What the robot builds, carried, laid out or fitted (projects.ts `worksBalls`): into no body (but the
		// robot's forearms, which end in its hands, on a part it holds or in an act of the works, whose script puts
		// them on what it handles), nor into the world's solids but the one standing for its own project once built (a part of the feeder
		// skips `works-feeder`, its post's round, which what is fitted on the post is inside by design; the spinner has
		// none), nor into the ground. The scrap heap the parts lie on to be fetched is measured as drawn (world.ts
		// `heapDepth`: its mound and the scrap in it), not as the round about it that walkers go round.
		const handling = sim.robot.act in WORKS_ACTS;
		for (const b of worksBalls(sim)) {
			const [x, y, z] = b.p;
			for (let pi = 0; pi < hull.pieces.length; pi++) {
				const pc = hull.pieces[pi];
				if (!hull.on[pc.who]) continue;
				if (pc.who !== WHO_HULL.robot && pc.who !== WHO_HULL.fox && pc.who !== WHO_HULL.squirrel) continue;
				if (pc.who === WHO_HULL.robot && FORE.has(pc.bone) && (b.held || handling)) continue;
				const d = hull.depthIn(pi, x, y, z) + b.r;
				if (d > 0) found.push({ a: -1 - WORKS_PART.indexOf(b.part), into: `${WHO[pc.who]} ${pc.part}`, acts: actOf(sim, WHO_HULL.robot), depth: d, p: b.p });
			}
			for (const k of kettleOn ? solids : solidsBare)
				if (k.name !== WORKS_OWN[WORKS_PART.indexOf(b.part)]) {
					const d = k.name === 'heap' ? heapDepth(b.p, b.r) : b.r - solidDist3(k, b.p);
					if (d > 0) found.push({ a: -1 - WORKS_PART.indexOf(b.part), into: k.name, acts: actOf(sim, WHO_HULL.robot), depth: d, p: b.p });
				}
			const dg = drawnGroundAt(x, z) - (y - b.r);
			if (dg > 0) found.push({ a: -1 - WORKS_PART.indexOf(b.part), into: 'the ground', acts: actOf(sim, WHO_HULL.robot), depth: dg, p: b.p });
		}
		const doing = () => `robot "${sim.robot.act}" ${sim.robot.mover.still ? 'still' : 'walking'} at (${sim.robot.mover.x.toFixed(2)}, ${sim.robot.mover.z.toFixed(2)}); fox ${sim.fox.posture} "${sim.fox.act}" ${sim.fox.mover.still ? 'still' : 'walking'} at (${sim.fox.mover.x.toFixed(2)}, ${sim.fox.mover.z.toFixed(2)}); story ${sim.story.phase}`;
		for (const c of contacts) if (c.depth > -0.02) near++;
		const when = () => `${seed}, ${sim.time.toFixed(2)} s${WHY ? ` [${doing()}]` : ''}`;
		for (const c of found)
			if (c.depth > LIMIT) {
				const pc = c.a >= 0 ? hull.pieces[c.a] : { who: -1, part: WORKS_PART[-1 - c.a] };
				breach({ kind: 'into', who: pc.who < 0 ? 'works' : WHO[pc.who], part: pc.part, into: c.into, worst: c.depth }, c.acts, `(${c.p.map((v) => v.toFixed(2)).join(', ')}), ${when()}`);
			}
		// Smoothness: what the resolution does to each part's motion.
		SMOOTH.forEach((w, n) => {
			const h = hist[n];
			h.push(w.at(sim));
			if (h.length > 3) h.shift();
			if (h.length < 3) return;
			const acc = (k: 0 | 1) => Math.hypot(h[2][k][0] - 2 * h[1][k][0] + h[0][k][0], h[2][k][1] - 2 * h[1][k][1] + h[0][k][1], h[2][k][2] - 2 * h[1][k][2] + h[0][k][2]);
			const a = acc(0) - acc(1);
			if (a > POP) breach({ kind: 'pop', who: WHO[w.who], part: w.name, into: '', worst: a }, actOf(sim, w.who), when());
			const back = (k: 0 | 1) => {
				const v0: V3 = [h[1][k][0] - h[0][k][0], h[1][k][1] - h[0][k][1], h[1][k][2] - h[0][k][2]];
				const v1: V3 = [h[2][k][0] - h[1][k][0], h[2][k][1] - h[1][k][1], h[2][k][2] - h[1][k][2]];
				return Math.hypot(...v0) / DT > 0.1 && Math.hypot(...v1) / DT > 0.1 && v0[0] * v1[0] + v0[1] * v1[1] + v0[2] * v1[2] < 0;
			};
			if (back(0) && !back(1)) turns[n].push(sim.time);
			while (turns[n].length && turns[n][0] < sim.time - 1) turns[n].shift();
			if (turns[n].length > TURNS) breach({ kind: 'shake', who: WHO[w.who], part: w.name, into: '', worst: turns[n].length }, actOf(sim, w.who), `the second to ${when()}`);
		});
		if (INSPECT && t >= INSPECT.at - INSPECT.span - DT / 2) {
			if (t > INSPECT.at + INSPECT.span + DT / 2) break;
			inspectStep(sim, bones, hist, inspecting);
		}
	}
	inspectPrint(seed);
	if (DUMP) writeFileSync(DUMP[1], JSON.stringify(dumped));
	return { worst, cost: cost / k, costMax, near: near / k, steps: k };
}

const t0 = performance.now();
type Ran = { label: string; breaches: Breach[]; cost: number; costMax: number; near: number; steps: number };
function ran(sim: Sim, drive: Drive): Ran {
	const { worst, cost, costMax, near, steps } = run(sim, drive);
	const breaches = [...worst.values()].sort((a, b) => (b.kind === 'shake' ? b.worst / 1000 : b.worst) - (a.kind === 'shake' ? a.worst / 1000 : a.worst));
	return { label: drive.label, breaches, cost, costMax, near, steps };
}
type PoolReq = { kind: 'part'; idx: number } | { kind: 'seed'; seed: number };
if (WORKER) {
	await servePool<PoolReq, Ran>((req) => {
		if (req.kind === 'part') {
			const { sim, drive } = rehearsed(req.idx);
			return ran(sim, drive);
		}
		walkingLeg = null;
		const { sim, drive } = seeded(req.seed);
		return ran(sim, drive);
	});
}
if (PART !== undefined) {
	// (One of the processes that run the rehearsal: its part's breaches, as JSON, on the last line.)
	const { sim, drive } = rehearsed(partOf(PART));
	const r = ran(sim, drive);
	if (!INSPECT) console.log(JSON.stringify(r));
	process.exit(0);
}
const line = (r: Ran, tag: string) => `${tag} ${r.label}: ${(r.steps * DT).toFixed(1)} simulated s (${r.steps} steps); ${r.breaches.length} breach(es); hull ${(r.cost * 1000).toFixed(0)} us a step on average, ${(r.costMax * 1000).toFixed(0)} us at most; ${r.near.toFixed(1)} capsule pairs within 2 cm a step`;
/** Every breach of some runs, at its worst over them, with every act of each. */
const gather = (runs: Ran[]) => {
	const all = new Map<string, Breach>();
	for (const r of runs) for (const b of r.breaches) all.set(keyOf(b), merge(all.get(keyOf(b)), b));
	return all;
};
console.log(`hull: ${caps.length} capsules (robot ${caps.filter((c) => c.who === 0).length}, fox ${caps.filter((c) => c.who === 1).length}, birds ${caps.filter((c) => c.who >= 2).length}), ${solids.length} solids in the tree`);
let failed = false;
let rehearsal = new Map<string, Breach>();
const runSeeds = !REHEARSE || (RATCHET && !PARTIAL);
const poolArgs = [
	...(PLANT ? ['--plant', PLANT] : []),
	...(WHY ? ['--why'] : []),
	...(LIGHT ? ['--light'] : []),
	...(RATCHET ? ['--ratchet'] : []),
	...(has('quick') ? ['--quick'] : []),
	...(arg('minutes') ? ['--minutes', arg('minutes')!] : []),
	...(arg('scene') ? ['--scene', arg('scene')!] : []),
];
let seedRuns: Ran[] = [];
if (REHEARSE) {
	// Persistent LPT worker pool: overlap rehearsal parts and seeded minutes in one pool (zero cold-process storm, no seed barrier).
	const t = performance.now();
	const todo = REHEARSAL.map((p, i) => [p, i] as const).filter(([p]) => chosen(p.name));
	if (!todo.length) throw new Error(`--only ${ONLY}: no part (${REHEARSAL.map((p) => p.name).join(', ')})`);
	const tasks: { label: string; req: PoolReq; probe?: string; weight: number }[] = todo.map(([p, i]) => ({
		label: p.name,
		req: { kind: 'part', idx: i },
		probe: RECORD?.probe(p.name),
		weight: p.secs,
	}));
	if (runSeeds) {
		for (const seed of SEEDS) tasks.push({ label: `seed ${seed}`, req: { kind: 'seed', seed }, weight: MINUTES * 60 });
	}
	const allOut = await runPool<PoolReq, Ran>(import.meta.path, poolArgs, tasks, JOBS, Boolean(RECORD));
	const runs = allOut.slice(0, todo.length);
	if (runSeeds) seedRuns = allOut.slice(todo.length);
	rehearsal = gather(runs);
	const steps = runs.reduce((a, r) => a + r.steps, 0);
	const cost = runs.reduce((a, r) => a + r.cost * r.steps, 0) / steps;
	console.log(`rehearsal: ${runs.length} parts, ${(steps * DT).toFixed(0)} simulated s in ${((performance.now() - t) / 1000).toFixed(1)} s; ${rehearsal.size} breach(es); hull ${(cost * 1000).toFixed(0)} us a step on average, ${(Math.max(...runs.map((r) => r.costMax)) * 1000).toFixed(0)} us at most`);
	if (!base) {
		for (const r of runs) if (r.breaches.length) console.log(line(r, '   '));
		for (const b of [...rehearsal.values()].slice(0, TOP * 4)) console.log(`       ${show(b)} at ${b.at}; in ${b.acts.join(', ')}`);
		failed = rehearsal.size > 0;
	} else {
		const known = new Map(base.breaches.map((b) => [keyOf(b), b]));
		const fresh = [...rehearsal].filter(([k]) => !known.has(k)).map(([, b]) => b);
		const worse = [...rehearsal].filter(([k, b]) => known.has(k) && b.worst > (known.get(k) as Breach).worst + slack(known.get(k) as Breach)).map(([, b]) => b);
		const gone = PARTIAL ? [] : [...known].filter(([k]) => !rehearsal.has(k)).map(([, b]) => b);
		for (const b of fresh) console.log(`  NEW   ${show(b)} at ${b.at}; in ${b.acts.join(', ')}`);
		for (const b of worse) console.log(`  WORSE ${show(b)} at ${b.at}; the baseline's ${show(known.get(keyOf(b)) as Breach)}`);
		for (const b of gone) console.log(`  GONE  ${show(b)}: no longer happens`);
		console.log(`ratchet: ${rehearsal.size} breach(es) against ${known.size} in the baseline: ${fresh.length} new, ${worse.length} worse, ${gone.length} gone${gone.length && !has('shrink') ? ' (run --ratchet --shrink to take them out)' : ''}${PARTIAL ? ` (partial: --only ${ONLY?.join(',')})` : ''}`);
		failed = fresh.length + worse.length > 0;
		if (has('shrink') && !failed) {
			// (Each left as measured now, but no worse than it was; its note kept.)
			const kept = base.breaches.flatMap((b) => {
				const now = rehearsal.get(keyOf(b));
				if (!now) return [];
				const e = now.worst > b.worst ? { ...now, worst: b.worst, at: b.at } : now;
				return [b.note ? { ...e, note: b.note } : e];
			});
			await Bun.write(BASELINE, `${JSON.stringify({ breaches: kept }, null, '\t')}\n`);
			console.log(`baseline: ${kept.length} breach(es) left in ${BASELINE}`);
		}
	}
	if (has('write-baseline')) {
		if (await Bun.file(BASELINE).exists()) throw new Error(`${BASELINE} exists: it only shrinks (--ratchet --shrink)`);
		await Bun.write(BASELINE, `${JSON.stringify({ breaches: [...rehearsal.values()] }, null, '\t')}\n`);
		console.log(`baseline: ${rehearsal.size} breach(es) written to ${BASELINE}`);
		failed = false;
	}
	if (RECORD && !failed) {
		const m = RECORD.write(CONTROLS.collide);
		for (const l of m.told) console.log(l);
		failed = !m.ok;
	} else RECORD?.drop();
}
if (runSeeds) {
	// The seeded minutes: held absolutely on their own, listed only (what the rehearsal does not have) after a ratchet.
	if (!seedRuns.length) {
		const tasks = SEEDS.map((seed) => ({ label: `seed ${seed}`, req: { kind: 'seed', seed } as PoolReq, weight: MINUTES * 60 }));
		seedRuns = await runPool<PoolReq, Ran>(import.meta.path, poolArgs, tasks, JOBS, false);
	}
	for (const r of seedRuns) {
		console.log(line(r, RATCHET ? '    ' : r.breaches.length ? 'FAIL' : 'ok  '));
		if (!RATCHET) for (const b of r.breaches.slice(0, TOP)) console.log(`       ${show(b)} at ${b.at}; in ${b.acts.join(', ')}`);
	}
	const all = gather(seedRuns);
	if (RATCHET) {
		const not = [...all].filter(([k]) => !rehearsal.has(k)).map(([, b]) => b);
		console.log(`seeded: ${all.size} breach(es), ${not.length} the rehearsal does not have (listed, not held):`);
		for (const b of not) console.log(`  seen  ${show(b)} at ${b.at}; in ${b.acts.join(', ')}`);
	} else failed = all.size > 0;
}
console.log(`${failed ? 'FAIL' : 'PASS'} in ${((performance.now() - t0) / 1000).toFixed(1)} s${PLANT ? ` (planted ${PLANT}: a FAIL is the right answer)` : ''}`);
process.exit(failed ? 1 : 0);

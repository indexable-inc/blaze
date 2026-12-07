/**
 * The proof that the grass gives way to a body and comes back (client/lib/hero/trample.ts): asks the page's own
 * engine, frame by frame at 60 a second (client/lib/hero/trampleprobe.ts `trampleProbe`, through `Engine.probe`),
 * of every rooted plant a body comes near (grass, ferns, flowers' stems and heads):
 *   in     how deep any of it is drawn into a body's capsule (hull.ts: its vertices, its triangles' edges' middles and
 *          middles), above the last centimetre and a half over the ground (where a body lying is on the grass);
 *   back   a plant a body held bent and let go: how long it takes to stand again (within BACK of upright), unless it
 *          was held down long (a nest: then it must still be part way down NEST_AT seconds on);
 *   pops   let go, how much its bend's change changes from one frame to the next (a jump, or a start with no easing).
 * Runs: `nap`, the fox told to nap in the meadow (it walks through the grass, lies down, curls up, sleeps, gets up
 * and goes: the nest); `meadow`, the page's own frames of the fox exploring the meadow; `robot`, the page's own
 * frames of the robot walking through the grass by the terminal; `robot edge`, the robot's routes from the edge
 * (edge > firebox and on) for 50 s, kept for its planted bugs: a foot on a shut flower head pressed flat (openside)
 * and blades the solve leaves in a body for the push to put out (nopush; its `covers` line fails when the solve alone
 * keeps every blade out there, and the push is not exercised); the other runs stopped reaching either as the story
 * moved, and those two controls passed; `robot routes`, `fox routes`: each walks every route
 * between its places (client/lib/hero/routes.ts `routeLegs`: each ordered pair of places once, the other held still),
 * by construction rather than as the story's random draws happen to send it, in parts of `LEGS_A_RUN` legs (asked
 * for alone: `--runs routes`, about 9 minutes; not yet held, today they fail). Fails (exit 1) past a limit (LIMITS
 * below).
 *
 *   bun scripts/hero-trample-check.ts            the three runs (about 70 s of the story)
 *   bun scripts/hero-trample-check.ts --runs routes   every route of each walker (17 runs)
 *   bun scripts/hero-trample-check.ts --quick    shorter runs
 *   bun scripts/hero-trample-check.ts --plant nosolve|nopush|stuck|snap|openside   a planted bug in the engine's
 *                                                shaders (trampleprobe.ts TRAMPLE_PLANTS): must FAIL
 *   bun scripts/hero-trample-check.ts --quick --controls   every planted bug in turn over the same runs, and fails
 *                                                if any of them passes (a control that cannot fail proves nothing:
 *                                                site-ship runs it when its range touches one of
 *                                                scripts/trample-controls.ts's inputs)
 *   bun scripts/hero-trample-check.ts --why      after each run's `in` line, why its deepest plant is in a body
 *                                                (trampleprobe.ts `TrampleWhy`: what the plant is, open or shut, its
 *                                                bend, the worst triangle's corners as bent and as drawn, what the
 *                                                push did to each, how deep each is both ways)
 *   --src <dir>  measures <dir>/client;  --runs nap,robot,routes;  --json
 *
 * Needs Google Chrome with WebGPU (the Mac).
 */
import { join } from 'node:path';
// (engine.ts first: world.ts and shaders.wgsl.ts import each other through it.)
import '../client/lib/hero/engine';
import { routeLegs } from '../client/lib/hero/routes';
import { TRAMPLE_PLANTS, type TrampleResult, type TrampleRun } from '../client/lib/hero/trampleprobe';
import { clientDir, inChrome } from './hero-chrome';
import { heavyProcess } from './heavy';

// One of the Mac's heavy slots while this runs (none more when a run that holds one started it): scripts/heavy.ts.
await heavyProcess('hero-trample-check');

const arg = (name: string) => {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
};
const src = clientDir();
const plant = arg('plant');
const quick = process.argv.includes('--quick');
const json = process.argv.includes('--json');
const why = process.argv.includes('--why');
const only = arg('runs')?.split(',');
const controls = process.argv.includes('--controls');
const t0 = performance.now();

/**
 * The limits. In: at most SKIN into a body anywhere (m: float slack; trample.wgsl.ts puts each vertex half of it
 * out). Back: a blade let go stands again within BACK_S seconds (the spring settles in about one; the last blades
 * let go a fifth of a second after their neighbours). A nest still holds NEST_HELD of its bend three seconds on, and
 * the nap makes one of at least NEST_MIN plants. Pops: at most POP rad a frame, a frame (the spring's own, from a
 * blade flat on the ground, is about a third of it).
 */
const LIMITS = { skin: 0.004, backS: 1.6, nestHeld: 0.4, nestMin: 20, pop: 0.06 };
/**
 * A run kept for its planted bugs (`covers`), and what it must still exercise: 'push', some blade the solve leaves
 * deeper than the skin in a body for the push to put out (as bent, before the push: `TrampleResult.bentDeep`), or
 * the planted nopush would pass it unseen. (openside has no such reading: `--controls` is its guard.)
 */
type CheckRun = TrampleRun & { covers?: 'push'[] };

/** How many legs of the routes one run walks. */
const LEGS_A_RUN = 12;
const edgeLeg = routeLegs('robot').findIndex(([a, b]) => a === 'edge' && b === 'firebox');
if (edgeLeg < 0) throw new Error("hero-trample-check: routes.ts has no robot leg edge > firebox (the 'robot edge' run starts there)");
const runsFor = (plant?: string): CheckRun[] =>
	(
		[
			{ name: 'nap', kind: 'nap', from: 6, seconds: quick ? 28 : 32, nap: 8, plant },
			{ name: 'meadow', kind: 'page', from: 3, seconds: quick ? 8 : 16, plant },
			{ name: 'robot', kind: 'page', from: 34, seconds: quick ? 9 : 12, plant },
			{ name: 'robot edge', kind: 'routes', who: 'robot', legs: [edgeLeg, edgeLeg + 6], from: 0, seconds: 50, plant, covers: ['push'] },
			...(['robot', 'fox'] as const).flatMap((who) => {
				const all = routeLegs(who).length;
				const n = Math.ceil(all / LEGS_A_RUN);
				return Array.from({ length: n }, (_, c): TrampleRun => ({ name: `${who} routes ${c + 1}/${n}`, kind: 'routes', who, legs: [c * LEGS_A_RUN, (c + 1) * LEGS_A_RUN], from: 0, seconds: 40 * LEGS_A_RUN, plant }));
			}),
		] as CheckRun[]
	)
		.filter((r) => (only ? only.includes(r.name) || (only.includes('routes') && r.kind === 'routes' && !r.covers) : r.kind !== 'routes' || !!r.covers))
		.map((r) => ({ ...r, why }));
// (--controls: each planted bug's own runs, named for it.)
const runs = controls ? Object.keys(TRAMPLE_PLANTS).flatMap((p) => runsFor(p).map((r) => ({ ...r, name: `${p} ${r.name}` }))) : runsFor(plant);
const caught = new Set<string>();

const entry = `import '${join(src, 'lib/hero/engine.ts')}';
import { trampleProbe } from '${join(src, 'lib/hero/trampleprobe.ts')}';
window.__run = (run) => trampleProbe(run, ${LIMITS.skin});`;

let bad = 0;
const all: Record<string, TrampleResult> = {};
/** In a routes run, the leg walked at `t`. */
const legAt = (r: TrampleResult | undefined, t: number) => {
	const leg = r?.legs?.filter(([s]) => s <= t).at(-1);
	return leg ? `, walking ${leg[1]}` : '';
};
const cm = (m: number) => `${(m * 100).toFixed(2)} cm`;
const at = (a: { t: number; root: number[]; fox: number[]; why?: object } | null, r?: TrampleResult) => (a ? ` (t ${a.t}${legAt(r, a.t)}, plant at ${a.root.slice(0, 3).join(',')} h ${a.root[3]}, fox at ${a.fox.join(',')}${a.why ? ` ${JSON.stringify(a.why)}` : ''})` : '');
await inChrome<CheckRun, TrampleResult>('hero-trample-check', entry, runs, (run, r) => {
	all[run.name] = r;
	const line = (fail: boolean, text: string) => {
		if (fail) bad++;
		if (fail && run.plant) caught.add(run.plant);
		console.log(`${fail ? 'FAIL' : 'ok  '} ${run.name.padEnd(16)} ${text}`);
	};
	const ms = Object.entries(r.ms).map(([k, v]) => `${k} ${(v / 1000).toFixed(1)}`).join(', ');
	console.log(`${run.name}: ${r.frames} frames, ${r.plants} plants within a body's reach, up to ${r.pressed} pressed at once (s: ${ms})`);
	line(r.deepest > LIMITS.skin, `in: the deepest any is drawn into a body is ${r.deepest > 0 ? cm(r.deepest) : `${cm(-r.deepest)} clear`}${at(r.deepestAt, r)}, ${r.framesIn} frames over ${cm(LIMITS.skin)} (at most ${cm(LIMITS.skin)})`);
	const tri = r.deepestAt?.tri;
	if (tri) {
		console.log(`     why: ${tri.plant}, bent ${tri.bend.angle} rad toward ${tri.bend.way.join(',')} (fold ${tri.bend.fold}), instance ${tri.inst.join(' ')}; the worst triangle's corners (cm):`);
		for (const v of tri.verts) console.log(`       card ${v.card.join(',')}: bent ${v.bent.join(',')} in ${v.inBent} > ${v.push} > drawn ${v.drawn.join(',')} in ${v.inDrawn}, ${v.over} over the ground; across ${v.side.join(',')}`);
	}
	line(r.slowest > LIMITS.backS, `back: ${r.letGo} let go, ${r.timed} timed: the slowest stood again in ${r.slowest.toFixed(2)} s${at(r.slowestAt, r)}, 95% in ${r.p95.toFixed(2)} s (at most ${LIMITS.backS} s)`);
	if (run.kind === 'nap') line(r.nests < LIMITS.nestMin || r.nestHeld < LIMITS.nestHeld, `nest: ${r.nests} plants held down ${'≥'} 3 s (the longest ${r.dwell.toFixed(1)} s${at(r.dwellAt, r)}); ${NEST(r)} (at least ${LIMITS.nestMin}, holding ${LIMITS.nestHeld})`);
	if (run.covers?.includes('push') && !run.plant) {
		const short = r.bentDeep <= LIMITS.skin;
		line(short, `covers: as bent, before the push, the deepest any is in a body is ${r.bentDeep > 0 ? cm(r.bentDeep) : `${cm(-r.bentDeep)} clear`} (more than ${cm(LIMITS.skin)}, or the push is not exercised here and --plant nopush passes unseen: pick another stretch)`);
	}
	line(r.popFree > LIMITS.pop, `pops: let go, the worst is ${r.popFree.toFixed(4)} rad/frame²${at(r.popFreeAt, r)} (at most ${LIMITS.pop}); held, ${r.popHeld.toFixed(3)} (where the body puts it: not limited)`);
});
function NEST(r: TrampleResult) {
	return r.nestHeld < 0 ? 'none seen 3 s on' : `3 s after the fox got up the least of them still had ${(r.nestHeld * 100).toFixed(0)}% of its bend`;
}
if (json) console.log(JSON.stringify(all));
if (controls) {
	const blind = Object.keys(TRAMPLE_PLANTS).filter((p) => !caught.has(p));
	console.log(`hero-trample-check --controls: ${blind.length ? `${blind.join(', ')} PASSED, so the runs no longer reach what ${blind.length > 1 ? 'they break' : 'it breaks'} (a control that cannot fail proves nothing: find a stretch that does)` : `all ${caught.size} planted bugs caught`} (${Math.round((performance.now() - t0) / 1000)} s)`);
	process.exit(blind.length ? 1 : 0);
}
console.log(`hero-trample-check${plant ? ` --plant ${plant}` : ''}: ${bad ? `${bad} over their limits` : 'the grass gives way to every body, is never drawn inside one, and comes back smoothly'} over ${runs.length} runs (${Math.round((performance.now() - t0) / 1000)} s)`);
process.exit(bad ? 1 : 0);

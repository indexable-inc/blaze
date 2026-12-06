/**
 * The proof that the birds (client/lib/hero/birds.ts) fly clear of what stands in "First fire" and sit on their
 * perches, not in them. Every sixtieth of a second over two of their 36 s rounds (each bird's daily trip out and its
 * landing back), and through every flush the Sim can ask for (a threat at each of 12 bearings, 1 and 2.5 m off, at
 * three seconds of the round) and a hop and a flutter on the perch, the body is a ball (radius `R` about its middle,
 * as it pitches and banks), and each wing's tip (birds.ts `WING_TIP` where its hand's bone puts it, a ball of
 * radius `TIP_R`), measured against:
 *
 *   solids   the air's solids (flow.ts `airSolids`: what stands on the ground at its height, the machine's masses, the
 *            trunks)
 *   machine  the machine's exact parts (world.ts `ivySolids`: the catwalk's beams, posts and rails, the boiler, the
 *            drum, the cabinets, the firebox, the pipes)
 *   ground   the ground (or the pad) under it
 *
 * and fails (exit 1) if anything is more than `LIMIT` into anything. It also measures each perch a bird can land on
 * (each home, birds.ts `SAFE`): the feet must be on a surface, between `LIMIT` in and `TOUCH` above it (the wire
 * and the lamp post's tip are placed from their own meshes; they are printed as such).
 *
 *   bun scripts/hero-bird-check.ts            (about a second)
 *   bun scripts/hero-bird-check.ts --plant    a planted trunk across the robin's way out: must FAIL
 *
 * The same probes hold on the ground and on a post's side as in the air: every pose of every round, sat, running, at
 * a worm, clinging. And there the feet must be on what they stand on: on the ground (or the pad) between `LIMIT` in
 * and `TOUCH` above it, or, clinging, as near the part they grip. Then the worms (worms.ts, birds.ts `wormsAt`):
 *
 *   wetness  the mean number up over 48 rounds, at five steady wetnesses, rises with the wet, and none is up dry
 *   eaten    a worm the robin came down for (worms.ts `fate`, `boutWorm`) is never up again after its round, at its
 *            burrow or within `NEAR` of it for a minute, under rain that comes and goes; and the robin eats some
 *   bouts    after rain the robin works the lawn a minute or two at a time (`BOUT_WET` s), stabbing at least
 *            `BOUT_STABS` times (grubs, worms); dry, only a short look (under `BOUT_DRY` s); a bout asked for (a
 *            `forage` move) keeps it down about as long as asked, wet or dry
 *
 * and a Sim in rain (behave.ts, `SIM_S` seconds, the fox about): every step, each bird's body and wing tips against
 * the fox's parts and the robot's (body.ts `foxParts`, `robotParts`), which it must keep out of. It flushes before
 * the fox reaches it (birds.ts `birdFid`). The planted bugs, each must FAIL:
 *
 *   --plant-stance   a 5 cm box on the ground where the robin takes its first worm
 *   --plant-worm     worms listed by how wet it is alone (`wormOut`), as if none were ever eaten
 *   --plant-wet      worms listed as if it were always wet
 *   --plant-bout     the bouts after rain looked for in dry weather
 *   --plant-perch    a bird on the robot stood 3 cm lower than the Sim puts it (into what it stands on)
 *
 * And the birds on the robot (behave.ts `Sim.stepTrust`), in quiet spells asked for (`TRUST_ASKS`, Sims in clear
 * weather): the robin on its aerial's tip, the grey tit at the crumb on its palm. The seeds are not named here: for each
 * ask, worker threads (`SEARCH_WORKERS`, started before the other sections so the search runs beside them) step Sims
 * of seeds 1, 2, 3, ... in order, each only till the bird comes onto the robot or the spell asked for is over without
 * it, and the first seeds that bring it are the runs. None in 1..`SEARCH_SEEDS` (or fewer than the ask's runs) FAILS
 * as "the visit no longer happens": a bird that never comes is the bug. The `seeds` row and each run's row name the
 * seed and the second the bird came, for strips (hero-shot `--scene palm@1` on that seed). Every step
 * while one stands on it, its feet are on the robot as drawn (the top of its meshes under the feet, hull.ts
 * `Hull.perch`), between `LIMIT` in and `TOUCH` over; every step of the run its body and wing tips keep out of the
 * robot's and the fox's meshes (`Hull.room`) and out of what stands; the crumb is gone from the palm once the tit has
 * it; and a spell called off (the robot moves) with the robin on it puts it up at once, off the robot within `OFF_S`
 * seconds.
 *
 * And the feeder the robot builds (projects.ts): natural runs of seeds `FEEDER_SEEDS` (their own weather, nothing
 * asked) on the same threads; on each it must stand ready (built, seed on it) by `FEEDER_READY` s from load, and both
 * birds come down to it by `FEEDER_BY`. The rows name when it
 * stood ready, when each bird first came, and the seconds after ready each was not down at it, by why (projects.ts
 * `FeedNo`: wet, night, fox, robot, squirrel, spell, gap, away, or its flight refused, birds.ts `VisitNo`).
 *
 * --render instead holds a flying bird to its own colours. Each bird's flight is drawn close, followed frame by frame
 * (hero-shot --burst --follow --track, `RENDER_S` seconds a sixtieth apart), once as it is and once with the birds
 * left out (--no-birds); the pixels round the middle that differ, with their four neighbours (a lone pixel of the
 * ground's or the air's can come out a step apart between two drawings), are the bird's, and each must be one of
 * shaders.wgsl.ts `BIRD_PALETTE` (a bird's pixels are quantised to those alone). Quantised to the whole palette, a
 * bird's dim browns came out olive and yellow one frame and plum and pink the next. It also asserts that the bird was
 * there to see (at least `MIN_BIRD` of its pixels a frame).
 *
 *   bun scripts/hero-bird-check.ts --render               (about a minute: four bursts)
 *   bun scripts/hero-bird-check.ts --render --src <dir>   the client of <dir> (a planted case: shaders.wgsl.ts as it
 *                                                          was before BIRD_PALETTE, must FAIL)
 */
// (engine.ts first: world.ts and shaders.wgsl.ts import each other through it.)
import '../client/lib/hero/engine';
import { BIRD_BONES, BIRD_KINDS, type BirdMove, SAFE, WING_TIP, birdBones, birdLegs, birdPose, wormsAt } from '../client/lib/hero/birds';
import { DT, Sim, askedScenes } from '../client/lib/hero/behave';
import { BIRD_PALETTE } from '../client/lib/hero/shaders.wgsl';
import { type Part, foxParts, robotParts, solidDist3 } from '../client/lib/hero/body';
import { airSolids } from '../client/lib/hero/flow';
import { feederStands } from '../client/lib/hero/projects';
import { colliderDist } from '../client/lib/hero/ivy';
import { type M4, type V3, chain, ident, rotY, translate, xform } from '../client/lib/hero/math';
import { layWorld } from '../client/lib/hero/scene';
import { WHO_HULL } from '../client/lib/hero/hull';
import { ABONE, foxBones, robotBones } from '../client/lib/hero/rig';
import { weatherAt } from '../client/lib/hero/sky';
import { REST } from '../client/lib/hero/story';
import { PLACES, type Solid, ivySolids, soilAt } from '../client/lib/hero/world';
import { ROUND, type WetAt, WORMS, boutWorm, wormOut, wormsNear } from '../client/lib/hero/worms';
import { heavyProcess } from './heavy';
import { Worker, isMainThread, parentPort } from 'node:worker_threads';

/**
 * The second bird `bird` comes onto the robot (a move `on` `robot`) in a Sim of `seed` with `scene` asked, in clear
 * weather, or null if it has not by `end` s or the spell is over without it (the robot runs stop there too), or the fox
 * puts it up again within `STAYS` s (`Sim.trustNo` `flushed`): too short a stay to measure its feet on.
 */
const STAYS = 3;
function visitAt(scene: string, bird: 0 | 1, end: number, seed: number): number | null {
	const ts = new Sim(seed);
	ts.asked = askedScenes(scene);
	let spellSeen = false;
	while (ts.time < end) {
		ts.step({ ...REST, weather: weatherAt(ts.time, { seed, origin: 0, force: 'clear' }) });
		const m = ts.birdMoves.find((x) => x.on === 'robot' && x.bird === bird);
		if (m) {
			while (ts.time < m.at + STAYS && ts.trustNo !== 'flushed') ts.step({ ...REST, weather: weatherAt(ts.time, { seed, origin: 0, force: 'clear' }) });
			return ts.trustNo === 'flushed' ? null : m.at;
		}
		spellSeen ||= !!ts.robotSpell;
		if (spellSeen && !ts.robotSpell) return null;
	}
	return null;
}
/**
 * The birds at the feeder (projects.ts `worksStep`) in a natural run of `seed` (its own weather, nothing asked): when
 * the feeder stood ready (built, seed on it), the second each bird first came down to it (null if not by `end`; the
 * run stops once both have), and the seconds from ready on that each was not down at it, by why (`Works.no`,
 * projects.ts `FeedNo`).
 */
type FeederRun = { seed: number; ready: number | null; came: (number | null)[]; why: Record<string, number>[]; to: number };
function feederVisits(seed: number, end: number): FeederRun {
	const ts = new Sim(seed);
	const out: FeederRun = { seed, ready: null, came: [null, null], why: [{}, {}], to: 0 };
	while (ts.time < end && out.came.some((c) => c === null)) {
		ts.step({ ...REST, weather: weatherAt(ts.time, { seed, origin: 0 }) });
		const w = ts.works;
		// (A bird sent down to it is down at it till `feeding`: the Sim's moves are trimmed as they age, so not counted by index.)
		w.feeding.forEach((f, i) => {
			if (f > ts.time && out.came[i] === null) out.came[i] = ts.time;
		});
		if (out.ready === null && w.fill >= 1 && feederStands(ts)) out.ready = ts.time;
		if (out.ready === null || ts.tick % 15 !== 7) continue;
		w.no.forEach((no, i) => {
			if (out.came[i] !== null) return;
			const k = w.feeding[i] > ts.time ? 'down' : (no ?? 'untried');
			out.why[i][k] = (out.why[i][k] ?? 0) + 15 * DT;
		});
	}
	out.to = ts.time;
	return out;
}
// A search worker (this file as a worker thread): one job at a time, a seed for `visitAt` or `feederVisits`; nothing else runs.
type Job = { kind: 'visit'; scene: string; bird: 0 | 1; end: number; seed: number } | { kind: 'feeder'; end: number; seed: number };
if (!isMainThread) {
	layWorld();
	parentPort?.on('message', (j: Job) => parentPort?.postMessage(j.kind === 'feeder' ? feederVisits(j.seed, j.end) : visitAt(j.scene, j.bird, j.end, j.seed)));
	await new Promise<never>(() => {});
}

// One of the Mac's heavy slots while this runs (none more when a run that holds one started it): scripts/heavy.ts.
await heavyProcess('hero-bird-check');

const LIMIT = 0.005;
const TOUCH = 0.02;
/** The body's ball: about its middle, as wide as the egg (actors.ts `bird`: 0.085 across, 0.1 up). */
const R = 0.075;
const MID: V3 = [0, 0.1, 0];
const TIP_R = 0.01;
const plant = process.argv.includes('--plant');
/** The other planted bugs (each must FAIL): a box under the robin's first worm, eaten worms back, worms deaf to the weather. */
const plantStance = process.argv.includes('--plant-stance');
const plantWorm = process.argv.includes('--plant-worm');
const plantWet = process.argv.includes('--plant-wet');
const plantBout = process.argv.includes('--plant-bout');
const plantPerch = process.argv.includes('--plant-perch');
const planted = plant || plantStance || plantWorm || plantWet || plantBout || plantPerch;

/** --render: each bird's flight, from these seconds (its daily trip out, in the air). */
const FLIGHTS: [string, number][] = [['robin', 21.0], ['tit', 2.0]];
const RENDER_S = 0.4;
/** The box round the middle of the picture (1440x810, the look six times closer) the bird keeps to as it is followed. */
const BOX = { x: 560, y: 290, w: 320, h: 240 };
const MIN_BIRD = 400;
if (process.argv.includes('--render')) {
	const { mkdtemp } = await import('node:fs/promises');
	const { tmpdir } = await import('node:os');
	const pathMod = await import('node:path');
	const si = process.argv.indexOf('--src');
	const src = si >= 0 ? ['--src', process.argv[si + 1]] : [];
	const tmp = await mkdtemp(pathMod.join(tmpdir(), 'hero-bird-render-'));
	const n = Math.round(RENDER_S * 60) + 1;
	const ours = new Set(BIRD_PALETTE.map((h) => parseInt(h.slice(1), 16)));
	const shot = async (out: string, from: number, bird: string, hide: boolean) => {
		const args = ['bun', pathMod.join(import.meta.dirname, 'hero-shot.ts'), ...src, '--burst', `${from},${RENDER_S},60`, '--zoom', '0,0,6', '--follow', bird, '--track', '--strip', String(n), '--size', '1440x810', '--out', out, ...(hide ? ['--no-birds'] : [])];
		const p = Bun.spawn(args, { stdout: 'pipe', stderr: 'pipe' });
		if ((await p.exited) !== 0) throw new Error(`hero-shot ${args.slice(2).join(' ')}: ${(await new Response(p.stderr).text()).slice(-600)}`);
	};
	const box = (png: string) => {
		const p = Bun.spawnSync(['magick', png, '-crop', `${BOX.w}x${BOX.h}+${BOX.x}+${BOX.y}`, '+repage', '-depth', '8', 'rgb:-']);
		if (p.exitCode !== 0) throw new Error(`magick ${png}: ${p.stderr.toString()}`);
		return p.stdout;
	};
	const t0 = performance.now();
	let bad = 0;
	for (const [bird, from] of FLIGHTS) {
		const on = pathMod.join(tmp, `${bird}-on.png`);
		const off = pathMod.join(tmp, `${bird}-off.png`);
		await Promise.all([shot(on, from, bird, false), shot(off, from, bird, true)]);
		let pixels = 0;
		let fewest = Infinity;
		const strays = new Map<number, number>();
		for (let k = 0; k < n; k++) {
			const name = (f: string) => `${f.slice(0, -4)}-strip-${String(k).padStart(2, '0')}.png`;
			const a = box(name(on));
			const b = box(name(off));
			const diff = new Uint8Array(BOX.w * BOX.h);
			for (let i = 0; i < diff.length; i++) diff[i] = a[i * 3] !== b[i * 3] || a[i * 3 + 1] !== b[i * 3 + 1] || a[i * 3 + 2] !== b[i * 3 + 2] ? 1 : 0;
			let here = 0;
			for (let y = 1; y < BOX.h - 1; y++) for (let x = 1; x < BOX.w - 1; x++) {
				const i = y * BOX.w + x;
				if (!(diff[i] && diff[i - 1] && diff[i + 1] && diff[i - BOX.w] && diff[i + BOX.w])) continue;
				here++;
				const j = i * 3;
				const c = (a[j] << 16) | (a[j + 1] << 8) | a[j + 2];
				if (!ours.has(c)) strays.set(c, (strays.get(c) ?? 0) + 1);
			}
			pixels += here;
			fewest = Math.min(fewest, here);
		}
		const stray = [...strays.values()].reduce((x, y) => x + y, 0);
		const ok = stray === 0 && fewest >= MIN_BIRD;
		if (!ok) bad++;
		const top = [...strays.entries()].sort((x, y) => y[1] - x[1]).slice(0, 6).map(([c, k]) => `#${c.toString(16).padStart(6, '0')} ${k}`).join(', ');
		console.log(`${ok ? 'ok  ' : 'FAIL'} ${bird.padEnd(5)} in flight from ${from} s, ${n} frames: ${pixels} of its pixels (fewest in a frame ${fewest}, at least ${MIN_BIRD}), ${stray} outside BIRD_PALETTE${top ? ` (${top})` : ''}`);
	}
	console.log(`hero-bird-check --render: ${bad ? `${bad} birds off their colours` : 'a flying bird keeps to its own colours'} (${Math.round(performance.now() - t0)} ms; frames in ${tmp})`);
	process.exit(bad ? 1 : 0);
}

// ---- the seeds for the birds on the robot, searched for beside the sections before them ----
/**
 * Quiet spells asked for, each run till `end` seconds: the robin to the aerial, the tit to the crumb on the palm (held
 * out only when the tit could come, behave.ts `Robot.palmMay`, so an asked palm may wait minutes). `runs`: one per
 * seed found, `true` for a run called off with the robin on it.
 */
const TRUST_ASKS: { scene: string; bird: 0 | 1; end: number; runs: boolean[] }[] = [
	{ scene: 'still@1', bird: 0, end: 160, runs: [false, false, false, false, false, true] },
	{ scene: 'palm@1', bird: 1, end: 600, runs: [false] },
];
const SEARCH_SEEDS = 60;
const SEARCH_WORKERS = 5;
type Found = { seed: number; at: number };
const searchT0 = performance.now();
let searched = 0;
let searchS = 0;
/**
 * The feeder (projects.ts): on natural runs of `FEEDER_SEEDS` (their own weather, nothing asked), it must stand ready by
 * `FEEDER_READY` seconds from load (two and a half minutes: its beats paced to the mornings) and both birds come down
 * to it by `FEEDER_BY`; each run stops once both birds have come (the same worker threads as the
 * search, its jobs ranked with its lowest seeds: the search's long palm run is the section's longest, and these fit
 * beside it).
 */
const FEEDER_SEEDS = [1, 2, 3, 4, 5];
const FEEDER_READY = 180;
const FEEDER_BY = 300;
let feederFound: Promise<FeederRun[]> = Promise.resolve([]);
const trustFound: Promise<Found[][]> = (() => {
	type Queued = { msg: Job; live: () => boolean; done: (out: never) => void };
	const queue: Queued[] = [];
	const workers = Array.from({ length: SEARCH_WORKERS }, () => new Worker(import.meta.path));
	const idle = [...workers];
	const pump = () => {
		while (idle.length && queue.length) {
			const job = queue.shift() as Queued;
			if (!job.live()) continue;
			const w = idle.pop() as Worker;
			w.once('message', (out: never) => {
				searched++;
				idle.push(w);
				job.done(out);
				pump();
			});
			w.postMessage(job.msg);
		}
	};
	// The first seeds in order that bring the bird, as many as the ask's runs: settled once every seed below the last
	// of them has answered (or all have).
	const search = (ask: (typeof TRUST_ASKS)[number]) =>
		new Promise<Found[]>((resolve) => {
			const got = new Map<number, number | null>();
			let settled = false;
			const settle = () => {
				const hits: Found[] = [];
				for (let s = 1; s <= SEARCH_SEEDS; s++) {
					if (!got.has(s)) return;
					const at = got.get(s) ?? null;
					if (at !== null) hits.push({ seed: s, at });
					if (hits.length === ask.runs.length) break;
				}
				settled = true;
				resolve(hits);
			};
			for (let seed = 1; seed <= SEARCH_SEEDS; seed++)
				queue.push({
					msg: { kind: 'visit', scene: ask.scene, bird: ask.bird, end: ask.end, seed },
					live: () => !settled,
					done: (at: number | null) => {
						got.set(seed, at);
						if (!settled) settle();
					},
				});
		});
	const all = TRUST_ASKS.map(search);
	feederFound = Promise.all(FEEDER_SEEDS.map((seed) => new Promise<FeederRun>((done) => queue.push({ msg: { kind: 'feeder', end: FEEDER_BY, seed }, live: () => true, done }))));
	// (Lowest seeds first across the asks and the feeder's runs, so each goes on at once.)
	queue.sort((a, b) => a.msg.seed - b.msg.seed);
	pump();
	return Promise.all([Promise.all(all), feederFound]).then(([found]) => {
		searchS = (performance.now() - searchT0) / 1000;
		for (const w of workers) w.terminate();
		return found;
	});
})();

const DRY: WetAt = () => 0;
const WET: WetAt = () => 1;
layWorld();
const solids: Solid[] = airSolids();
const machine = ivySolids();
if (plant) {
	// A trunk standing where the robin is 1.5 s into its way out (at 20 s).
	if (!birdLegs(0, 20, DRY).some((l) => l.t0 === 20 && l.kind === 'fly')) throw new Error('--plant: no robin leg out at 20 s');
	const at = birdPose(0, 21.5, DRY).at;
	solids.push({ name: 'planted', x: at[0], z: at[2], hx: 0.4, hz: 0.4, yaw: 0, r: 0.4, h: 12 });
}
/** The ground as drawn (world.ts `soilAt`: the slabs as the shader draws them, else the earth). */
const ground = soilAt;
if (plantStance) {
	const eat = birdLegs(0, 36 * 24, () => 1).find((l) => l.kind === 'eat');
	const first = [...Array(24).keys()].map((c) => birdLegs(0, c * ROUND + 9, () => 1).find((l) => l.kind === 'eat')).find((l) => l) ?? eat;
	if (!first) throw new Error('--plant-stance: the robin takes no worm in 24 rounds after rain');
	const at = first.from.at;
	solids.push({ name: 'planted box', x: at[0], z: at[2], hx: 0.08, hz: 0.08, yaw: 0, r: 0.08, h: ground(at[0], at[2]) + 0.05 });
}

type Hit = { depth: number; what: string; t: number; bird: number; case: string; at: V3 };
let worst: Hit | null = null;
let breaches = 0;
let samples = 0;
let closest = Infinity;
const note = (depth: number, what: string, t: number, bird: number, c: string, at: V3) => {
	if (depth > LIMIT) breaches++;
	if (!worst || depth > worst.depth) worst = { depth, what, t, bird, case: c, at };
};
const probe = (p: V3, r: number, t: number, bird: number, c: string) => {
	for (const s of solids) {
		const d = solidDist3(s, p) - r;
		closest = Math.min(closest, d);
		if (d < 0) note(-d, `solid ${s.name}`, t, bird, c, p);
	}
	for (const [k, m] of machine.entries()) {
		const d = colliderDist(m, p[0], p[1], p[2]) - r;
		closest = Math.min(closest, d);
		if (d < 0) note(-d, `machine #${k} ${m.k}`, t, bird, c, p);
	}
	const g = p[1] - r - ground(p[0], p[2]);
	if (g < 0) note(-g, 'ground', t, bird, c, p);
};
/** Dry ground (no worm is up: the robin keeps to its wire), and after rain (worms.ts: up wherever they come). */
/**
 * The feet: on the ground (or gripping it, crouched to go: `onGround` is the fox's word, and a bird about to fly is
 * not its quarry), between LIMIT in and TOUCH over it; clinging (gripping, well off the ground), as near the part held.
 */
let still = 0;
let feet = 0;
const feetRange = { ground: [Infinity, -Infinity], cling: [Infinity, -Infinity] };
/** The ground a bird's feet stand on at (x, z): the highest under its toes, which spread `TOES` (on a slab's lip, the slab). */
const TOES = 0.03;
const underToes = (x: number, z: number) => Math.max(ground(x, z), ...[[TOES, 0], [-TOES, 0], [0, TOES], [0, -TOES]].map(([dx, dz]) => ground(x + dx, z + dz)));
/** The most a hop where it stands lifts the feet (birds.ts `BirdPose.lift`), m. */
const HOP = 0.08;
const stance = (feetAt: V3, lift: number, onGround: boolean, grip: boolean, t: number, bird: number, c: string) => {
	let h: number;
	let on: string;
	let at = feetAt;
	if (lift < 0 || lift > HOP) {
		feet++;
		console.log(`FAIL feet lifted ${lift.toFixed(3)} m in a hop (0..${HOP}), bird ${bird} at t ${t.toFixed(3)} (${c})`);
	}
	if (onGround || (grip && at[1] - ground(at[0], at[2]) < 0.3)) {
		h = at[1] - lift - underToes(at[0], at[2]);
		on = 'ground';
		for (const s of solids) {
			const d = solidDist3(s, at);
			if (d < 0 && -d > LIMIT) [h, on] = [d, `solid ${s.name}`];
		}
	} else if (grip) {
		h = Infinity;
		on = 'cling';
		at = [at[0], at[1] - lift, at[2]];
		for (const [k, m] of machine.entries()) {
			const d = colliderDist(m, at[0], at[1], at[2]);
			if (d < h) [h, on] = [d, `machine #${k} ${m.k}`];
		}
		// (Or a trunk's bark.)
		for (const s of solids) {
			const d = solidDist3(s, at);
			if (d < h) [h, on] = [d, `solid ${s.name}`];
		}
	} else return;
	const r = feetRange[on === 'cling' || on.startsWith('machine') || (on.startsWith('solid') && h > 0) ? 'cling' : 'ground'];
	r[0] = Math.min(r[0], h);
	r[1] = Math.max(r[1], h);
	if (h < -LIMIT || h > TOUCH) {
		feet++;
		if (feet <= 3) console.log(`FAIL feet ${h < 0 ? `${(-h).toFixed(3)} m into` : `${h.toFixed(3)} m over`} ${on}, bird ${bird} at t ${t.toFixed(3)} (${c}) at (${at.map((v) => v.toFixed(3)).join(', ')})`);
	}
};
const bones: M4[] = Array.from({ length: 64 }, () => ident());
/** A fox standing at a threat's place, a ball round its trunk and head (rig.ts `FX`: 0.28 m round, its back 0.3 up). */
const FOX_BALL = { up: 0.3, r: 0.3 };
const run = (bird: number, from: number, to: number, moves: BirdMove[], c: string, wet: WetAt = DRY, fox: V3 | null = null) => {
	// The mesh is built at the home perch: a bone takes it from there.
	const { at, yaw } = PLACES.perches[bird];
	const built = chain(translate(at[0], at[1], at[2]), rotY(yaw));
	const B = BIRD_BONES[bird];
	for (let t = from; t < to; t += 1 / 60) {
		const p = birdPose(bird, t, wet, moves);
		if (p.flying) samples++;
		else {
			still++;
			stance(p.at, p.lift, p.onGround, p.grip !== null, t, bird, c);
		}
		const mid = xform(p.body, MID);
		probe(mid, R, t, bird, c);
		birdBones(bones, t, wet, moves);
		const tips = ([-1, 1] as const).map((s) => xform(bones[s < 0 ? B.handL : B.handR], xform(built, WING_TIP(s))));
		tips.forEach((q, k) => probe(q, TIP_R, t, bird, `${c}, ${k ? 'right' : 'left'} wing tip`));
		if (fox) {
			const f: V3 = [fox[0], ground(fox[0], fox[2]) + FOX_BALL.up, fox[2]];
			for (const [q, r, what] of [[mid, R, 'body'], [tips[0], TIP_R, 'left wing tip'], [tips[1], TIP_R, 'right wing tip']] as const) {
				const d = Math.hypot(q[0] - f[0], q[1] - f[1], q[2] - f[2]) - r - FOX_BALL.r;
				closest = Math.min(closest, d);
				if (d < 0) note(-d, `the fox (${what})`, t, bird, c, q);
			}
		}
	}
};

const t0 = performance.now();
for (const bird of [0, 1]) {
	run(bird, 0, 72, [], 'rounds');
	run(bird, 0, 36 * 24, [], 'rounds after rain', WET);
	const home = PLACES.perches[bird].at;
	for (const at of [4, 15, 33]) {
		for (let k = 0; k < 12; k++)
			for (const far of [1, 2.5]) {
				const a = (k / 12) * 2 * Math.PI;
				const from: V3 = [home[0] + far * Math.cos(a), ground(home[0] + far * Math.cos(a), home[2] + far * Math.sin(a)), home[2] + far * Math.sin(a)];
				run(bird, at, at + 24, [{ bird, at, kind: 'flush', from }], `flush at ${at} from bearing ${k * 30}° ${far} m`);
			}
		run(bird, at, at + 3, [{ bird, at, kind: 'flutter' }], `flutter at ${at}`);
		run(bird, at, at + 2, [{ bird, at, kind: 'hop' }], `hop at ${at}`);
	}
}
// The fox stalking the robin at a worm: a flush from each of 12 bearings, 1 m off (inside its flight distance), as it
// cocks its head, as it stabs, as it tugs, in its first three bouts after rain; the fox stands where the threat is.
let stalks = 0;
for (let c = 0; c < 12 && stalks < 3; c++) {
	const eat = birdLegs(0, c * ROUND + 9, WET).find((l) => l.kind === 'eat' && l.t0 <= c * ROUND + 9);
	if (!eat) continue;
	stalks++;
	const at0 = eat.from.at;
	for (const into of [0.3, 0.6, 1.4])
		for (let k = 0; k < 12; k++) {
			const a = (k / 12) * 2 * Math.PI;
			const from: V3 = [at0[0] + Math.cos(a), 0, at0[2] + Math.sin(a)];
			from[1] = ground(from[0], from[2]);
			const at = eat.t0 + into;
			run(0, at, at + 12, [{ bird: 0, at, kind: 'flush', from }], `flushed off a worm ${into} s in, from bearing ${k * 30}° 1 m`, WET, from);
		}
}
if (stalks < 3) throw new Error(`hero-bird-check: the robin came down for a worm in only ${stalks} of 12 rounds after rain`);
// A bout asked for (a `forage` move), from home and from the lawn, wet and dry; and a flush as it comes down to it.
const FORAGE_S = 60;
for (const [at, wet, w] of [[4, DRY, 'dry'], [100, DRY, 'dry'], [40, WET, 'wet'], [250, WET, 'wet']] as const) {
	run(0, at, at + FORAGE_S + 30, [{ bird: 0, at, kind: 'forage', stay: FORAGE_S }], `a bout asked for at ${at} (${w})`, wet);
	const down = birdLegs(0, at + 5, wet, [{ bird: 0, at, kind: 'forage', stay: FORAGE_S }]).find((l) => l.kind === 'fly' && l.to.ground && l.t0 >= at);
	if (down) {
		const at2 = down.t0 + down.dur - 0.5;
		run(0, at2, at2 + 24, [{ bird: 0, at, kind: 'forage', stay: FORAGE_S }, { bird: 0, at: at2, kind: 'flush', from: down.to.at }], `flushed coming down to a bout at ${at} (${w})`, wet);
	}
}

// The perches: the feet's height over the surface under them.
const f = (x: number) => x.toFixed(3);
const perches: [string, V3][] = [...PLACES.perches.map((p, i): [string, V3] => [`home ${i}`, p.at]), ...SAFE.map((s, i): [string, V3] => [`SAFE[${i}]`, s.at])];
let badPerch = 0;
for (const [name, at] of perches) {
	let near = Infinity;
	let by = '';
	for (const [k, m] of machine.entries()) {
		const d = colliderDist(m, at[0], at[1], at[2]);
		if (d < near) [near, by] = [d, `machine #${k} ${m.k}`];
	}
	const onWire = Math.abs(at[0] - PLACES.perches[0].at[0]) < 1e-3 && Math.abs(at[2] - PLACES.perches[0].at[2]) < 1e-3;
	const onPost = Math.abs(at[0] - (-5.2 + 3.4 * Math.sin(0.11))) < 1e-3 && Math.abs(at[1] - (0.1 + 3.4 * Math.cos(0.11))) < 1e-3;
	const ok = onWire || onPost || (near > -LIMIT && near < TOUCH);
	if (!ok) badPerch++;
	console.log(`${ok ? 'ok  ' : 'FAIL'} perch ${name.padEnd(8)} (${at.map(f).join(', ')}): ${onWire ? 'on the wire (placed on its mesh, world.ts props)' : onPost ? "on the lamp post's tip (placed on its mesh)" : `feet ${f(near)} m over ${by}`}`);
}

// ---- the worms ----
type WormList = (t: number, wet: WetAt) => { P: V3; k: number }[];
const listOf: WormList = plantWorm
	? (t, wet) => wormsNear(t).filter((w) => wormOut(w, t, wet) > 0.02).map((w) => ({ P: w.at, k: w.k }))
	: plantWet
		? (t) => wormsAt(t, WET)
		: (t, wet) => wormsAt(t, wet);
let wormBad = 0;
const levels = [0, 0.25, 0.5, 0.75, 1];
const means = levels.map((v) => {
	const wet: WetAt = () => v;
	let n = 0;
	let k = 0;
	for (let t = 0; t < ROUND * 48; t += 3, k++) n += listOf(t, wet).length;
	return n / k;
});
const rising = means.every((m, i) => i === 0 || m >= means[i - 1]) && means[0] === 0 && means[4] > means[2] && means[4] >= 3;
if (!rising) wormBad++;
console.log(`${rising ? 'ok  ' : 'FAIL'} worms by wetness: mean up ${means.map((m, i) => `${m.toFixed(2)} at ${levels[i]}`).join(', ')} (of ${WORMS} places; none dry, more the wetter)`);
// Rain that comes and goes (a wet spell every 400 s): each worm the robin came for is never up again near its burrow.
const NEAR = 0.25;
const spells: WetAt = (t) => 0.5 + 0.5 * Math.sin((2 * Math.PI * t) / 400);
let came = 0;
let eaten = 0;
let back = 0;
for (let c = 0; c < 48; c++) {
	const w = boutWorm(c, spells);
	if (!w) continue;
	came++;
	if (birdLegs(0, c * ROUND + 9, spells).some((l) => l.kind === 'eat' && l.worm === w)) eaten++;
	for (let t = (c + 1) * ROUND; t < (c + 1) * ROUND + 60; t += 0.5)
		for (const o of listOf(t, spells))
			if (Math.hypot(o.P[0] - w.at[0], o.P[2] - w.at[2]) < NEAR) {
				back++;
				if (back <= 3) console.log(`FAIL worm back: slot ${w.k}'s worm the robin came for in round ${c} (burrow ${w.at.map((v) => v.toFixed(2)).join(', ')}), a worm up ${Math.hypot(o.P[0] - w.at[0], o.P[2] - w.at[2]).toFixed(2)} m from it at t ${t.toFixed(1)}`);
				t = Infinity;
				break;
			}
}
if (back || eaten < 3) wormBad++;
console.log(`${back || eaten < 3 ? 'FAIL' : 'ok  '} worms eaten: the robin came down for ${came} in 48 rounds of passing rain, ate ${eaten} (at least 3); ${back} up again within ${NEAR} m of one in the minute after its round`);

// ---- the robin's bouts on the ground ----
/** How long a bout after rain lasts, s; the most a dry one does; the fewest stabs in one after rain. */
const BOUT_WET = [30, 150] as const;
const BOUT_DRY = 25;
const BOUT_STABS = 3;
/** The robin's bouts from 0 to `to`: from a flight down to the ground off a perch to one up off the ground. */
const boutsOf = (wet: WetAt, moves: BirdMove[], to: number) => {
	const legs = new Map<string, ReturnType<typeof birdLegs>[number]>();
	for (let s = 0; s <= to + 40; s += 12) for (const l of birdLegs(0, s, wet, moves)) legs.set(`${l.kind}:${l.t0.toFixed(4)}`, l);
	const out: { down: number; up: number; stabs: number }[] = [];
	let cur: { down: number; up: number; stabs: number } | null = null;
	for (const l of [...legs.values()].sort((a, b) => a.t0 - b.t0)) {
		if (l.t0 > to) break;
		if (l.kind === 'fly' && l.to.ground && !l.from.ground) cur = { down: l.t0 + l.dur, up: 0, stabs: 0 };
		else if (cur && l.kind === 'eat') cur.stabs++;
		else if (cur && l.kind === 'fly' && l.from.ground && !l.to.ground) {
			cur.up = l.t0;
			out.push(cur);
			cur = null;
		}
	}
	return out;
};
let boutBad = 0;
{
	const wetBouts = boutsOf(plantBout ? DRY : WET, [], 36 * 40);
	const lens = wetBouts.map((b) => b.up - b.down);
	const short = wetBouts.filter((b) => b.up - b.down < BOUT_WET[0] || b.up - b.down > BOUT_WET[1] || b.stabs < BOUT_STABS).length;
	const okWet = wetBouts.length >= 4 && short === 0;
	const dryBouts = boutsOf(DRY, [], 36 * 40);
	const longDry = dryBouts.filter((b) => b.up - b.down > BOUT_DRY).length;
	const asked = [[300, DRY], [300, WET]].map(([at, wet]) => {
		const b = boutsOf(wet as WetAt, [{ bird: 0, at: at as number, kind: 'forage', stay: FORAGE_S }], (at as number) + FORAGE_S + 40).find((x) => x.down >= (at as number) && x.down < (at as number) + 8);
		return b ? b.up - b.down : 0;
	});
	const okAsked = asked.every((s) => s > FORAGE_S - 8 && s < FORAGE_S + 25);
	if (!okWet) boutBad++;
	if (longDry) boutBad++;
	if (!okAsked) boutBad++;
	console.log(`${okWet ? 'ok  ' : 'FAIL'} bouts after rain: ${wetBouts.length} in 40 rounds, ${lens.map((s) => Math.round(s)).join('/')} s (${BOUT_WET[0]}..${BOUT_WET[1]}), stabs ${wetBouts.map((b) => b.stabs).join('/')} (at least ${BOUT_STABS}); ${short} out of bounds`);
	console.log(`${longDry ? 'FAIL' : 'ok  '} bouts dry: ${dryBouts.length} in 40 rounds, ${dryBouts.map((b) => Math.round(b.up - b.down)).join('/')} s (at most ${BOUT_DRY})`);
	console.log(`${okAsked ? 'ok  ' : 'FAIL'} a bout asked for (${FORAGE_S} s): down ${asked.map((s) => s.toFixed(0)).join(' s dry, ')} s wet`);
}

// ---- the Sim: the birds kept out of the fox and the robot ----
const SIM_S = 240;
const sim = new Sim(1);
const simBones: M4[] = Array.from({ length: 64 }, () => ident());
let bodyBad = 0;
let nearBody = Infinity;
let simFlush = 0;
let worstBody = '';
const wetSim = weatherAt(0, { seed: 1, origin: 0, force: 'rain' });
while (sim.time < SIM_S) {
	sim.step({ ...REST, weather: weatherAt(sim.time, { seed: 1, origin: 0, force: 'rain' }) });
	const parts: Part[] = [...foxParts(simBones, foxBones(sim.fox.pose, simBones)), ...robotParts(simBones, robotBones(sim.robot.pose, simBones)).map((q) => ({ ...q, name: `robot ${q.name}` }))];
	for (const bird of [0, 1]) {
		const p = birdPose(bird, sim.time, wetSim.wetAt, sim.birdMoves);
		const { at, yaw } = PLACES.perches[bird];
		const built = chain(translate(at[0], at[1], at[2]), rotY(yaw));
		birdBones(bones, sim.time, wetSim.wetAt, sim.birdMoves);
		const B = BIRD_BONES[bird];
		const balls: [V3, number, string][] = [[xform(p.body, MID), R, 'body'], ...([-1, 1] as const).map((s): [V3, number, string] => [xform(bones[s < 0 ? B.handL : B.handR], xform(built, WING_TIP(s))), TIP_R, `${s < 0 ? 'left' : 'right'} wing tip`])];
		for (const [q, r, what] of balls)
			for (const part of parts) {
				const d = Math.hypot(q[0] - part.p[0], q[1] - part.p[1], q[2] - part.p[2]) - r - part.r;
				if (d < nearBody) [nearBody, worstBody] = [d, `bird ${bird}'s ${what} and the ${part.name} at t ${sim.time.toFixed(2)}`];
				if (d < -LIMIT) bodyBad++;
			}
	}
}
simFlush = sim.birdMoves.filter((m) => m.kind === 'flush').length;
console.log(`${bodyBad ? 'FAIL' : 'ok  '} fox and robot: ${Math.round(SIM_S / DT)} steps of a Sim in rain, ${bodyBad} bird parts more than ${LIMIT} m into the fox or the robot; nearest ${nearBody.toFixed(3)} m (${worstBody}); ${simFlush} flushes kept`);
// ---- the birds on the robot ----
/** How soon a bird put up off the robot must be off it (its crouch and first beat), s. */
const OFF_S = 0.6;
const ROBOT_BONES = [ABONE.robotBody, ABONE.robotHead, ABONE.robotArmL, ABONE.robotArmR, ABONE.robotKey, ABONE.robotFootL, ABONE.robotFootR, ABONE.robotForeL, ABONE.robotForeR, ABONE.robotAerial, ABONE.robotEyes];
let trustBad = 0;
const trustRows: string[] = [];
// (`TRUST_ASKS`, its seeds searched for since before the other sections: `trustFound`.)
// (How long the sections before took beside it: the search and the feeder's runs are the longer when it is more.)
const mainS = (performance.now() - searchT0) / 1000;
const found = await trustFound;
const TRUST_RUNS: { scene: string; seed: number; bird: 0 | 1; off: boolean; end: number; came: number }[] = [];
TRUST_ASKS.forEach((a, i) => {
	const name = a.bird ? 'tit' : 'robin';
	const hits = found[i];
	a.runs.forEach((off, k) => {
		if (hits[k]) TRUST_RUNS.push({ scene: a.scene, seed: hits[k].seed, bird: a.bird, off, end: a.end, came: hits[k].at });
	});
	if (hits.length < a.runs.length) {
		trustBad++;
		const which = hits.length ? `only seeds ${hits.map((h) => h.seed).join(', ')}` : 'no seed';
		trustRows.push(`FAIL on the robot (${a.scene}, ${name}): the visit no longer happens: ${which} of 1..${SEARCH_SEEDS} brought the ${name} onto the robot within ${a.end} s (${a.runs.length} wanted)`);
	}
});
const seedsRow = TRUST_ASKS.map((a, i) => `${a.scene} ${a.bird ? 'tit' : 'robin'} ${found[i].map((h) => `${h.seed}@${h.at.toFixed(1)}`).join(' ') || 'none'}`).join('; ');
trustRows.push(`ok   seeds: ${seedsRow} (seed@second the bird came; ${searched} Sims searched and the feeder's runs in ${searchS.toFixed(1)} s on ${SEARCH_WORKERS} threads, the other sections ${mainS.toFixed(1)} s)`);
for (const run of TRUST_RUNS) {
	const ts = new Sim(run.seed);
	ts.asked = askedScenes(run.scene);
	const sky = (s: number) => weatherAt(s, { seed: run.seed, origin: 0, force: 'clear' });
	let on = 0;
	let lo = Infinity;
	let hi = -Infinity;
	let into = 0;
	let near = Infinity;
	let nearWhat = '';
	let crumbAfter = 0;
	let tookAt = -1;
	let calledOff = -1;
	let offAfter = -1;
	let spellSeen = false;
	let issue = '';
	while (ts.time < run.end) {
		ts.step({ ...REST, weather: sky(ts.time) });
		const spell = ts.robotSpell;
		spellSeen ||= !!spell;
		if (spellSeen && !spell && !ts.birdMoves.some((m) => m.on === 'robot' && m.at > ts.time - 8)) break;
		const m = [...ts.birdMoves].reverse().find((x) => x.on === 'robot' && x.bird === run.bird);
		if (plantPerch && m?.to) m.to = [m.to[0], m.to[1] - 0.03, m.to[2]];
		if (!m?.to) continue;
		const wet = ts.wx.wetAt;
		const bp = birdPose(run.bird, ts.time, wet, ts.birdMoves);
		const standing = bp.onGround && Math.hypot(...([0, 1, 2] as const).map((k) => bp.at[k] - (m.to as V3)[k])) < 0.01;
		if (standing) {
			on++;
			// (The top of the robot's meshes under its feet, as drawn: what it stands on.)
			let top = -Infinity;
			for (const b of ROBOT_BONES) top = Math.max(top, ts.hull.perch(b, bp.at[0], bp.at[2], 0.015)?.at[1] ?? -Infinity);
			const h = bp.at[1] - bp.lift - top;
			lo = Math.min(lo, h);
			hi = Math.max(hi, h);
			if (h < -LIMIT || h > TOUCH) {
				trustBad++;
				if (!issue) issue = `feet ${h < 0 ? `${(-h).toFixed(3)} m into` : `${h.toFixed(3)} m over`} the robot at t ${ts.time.toFixed(2)}`;
			}
			if (run.off && calledOff < 0 && on > 90) {
				calledOff = ts.time;
				ts.robot.interrupt();
			}
		}
		if (calledOff >= 0 && offAfter < 0 && !standing) offAfter = ts.time - calledOff;
		// (The crumb goes from the palm the step after the tit has it: the robot places it before the birds move.)
		if (ts.crumbTaken && tookAt < 0) tookAt = ts.time;
		if (tookAt >= 0 && ts.time > tookAt + DT * 1.5 && ts.robot.crumb) crumbAfter++;
		const { at: hAt, yaw: hYaw } = PLACES.perches[run.bird];
		const built = chain(translate(hAt[0], hAt[1], hAt[2]), rotY(hYaw));
		birdBones(bones, ts.time, wet, ts.birdMoves);
		const B = BIRD_BONES[run.bird];
		const balls: [V3, number, string][] = [[xform(bp.body, MID), R, 'body'], ...([-1, 1] as const).map((s): [V3, number, string] => [xform(bones[s < 0 ? B.handL : B.handR], xform(built, WING_TIP(s))), TIP_R, `${s < 0 ? 'left' : 'right'} wing tip`])];
		for (const [q, r, what] of balls) {
			// (Against the robot's and the fox's meshes as posed this step, hull.ts `Hull.room`: a bird on the robot is
			// closer to it than the coarse balls of the section before allow.)
			for (const [who, name] of [[WHO_HULL.robot, 'robot'], [WHO_HULL.fox, 'fox']] as const) {
				const d = ts.hull.room(who, q[0], q[1], q[2], r);
				if (d < near) [near, nearWhat] = [d, `${what} and the ${name} at t ${ts.time.toFixed(2)}`];
				if (d < -LIMIT) into++;
			}
			probe(q, r, ts.time, run.bird, `on the robot, ${run.scene} seed ${run.seed}`);
		}
	}
	const okOn = on > 60 && lo >= -LIMIT && hi <= TOUCH;
	const okOff = !run.off || (calledOff >= 0 && offAfter >= 0 && offAfter <= OFF_S);
	const okCrumb = run.bird === 0 || (ts.crumbTaken !== null && crumbAfter === 0);
	if (!okOn && !issue) issue = on <= 60 ? `it stood on the robot only ${on} steps` : 'feet off the robot';
	if (!okOff) issue ||= calledOff < 0 ? 'never called off' : `still on the robot ${offAfter < 0 ? 'to the end' : `${offAfter.toFixed(2)} s`} after the robot moved`;
	if (!okCrumb) issue ||= ts.crumbTaken === null ? 'the crumb never taken' : `the crumb still drawn ${crumbAfter} steps after it was taken`;
	if (into) issue ||= `${into} bird parts more than ${LIMIT} m into the robot or the fox`;
	if (!okOn || !okOff || !okCrumb) trustBad++;
	trustBad += into;
	trustRows.push(`${issue ? 'FAIL' : 'ok  '} on the robot (${run.scene} seed ${run.seed}, ${run.bird ? 'tit' : 'robin'} there at ${run.came.toFixed(1)} s${run.off ? ', called off' : ''}): ${on} steps stood on it, feet ${lo.toFixed(3)}..${hi.toFixed(3)} m over it; nearest ${near.toFixed(3)} m (${nearWhat})${run.off ? `; off it ${offAfter.toFixed(2)} s after it moved` : ''}${run.bird ? `; crumb ${ts.crumbTaken ? 'taken' : 'not taken'}` : ''}${issue ? `: ${issue}` : ''}`);
}
for (const row of trustRows) console.log(row);
// ---- the birds at the feeder ----
let feederBad = 0;
for (const run of await feederFound) {
	const late = run.ready === null || run.ready > FEEDER_READY;
	const away = run.came.flatMap((c, i) => (c === null || c > FEEDER_BY ? [i ? 'tit' : 'robin'] : []));
	const ok = !late && !away.length;
	if (!ok) feederBad++;
	const s = (x: number | null) => (x === null ? `none by ${Math.round(run.to)}` : `${x.toFixed(1)} s`);
	const birds = ['robin', 'tit'].map((name, i) => {
		const why = Object.entries(run.why[i]).sort((a, b) => b[1] - a[1]).map(([k, v]) => `${k} ${Math.round(v)}`).join(', ');
		return `${name} ${s(run.came[i])}${why ? ` (not down: ${why} s)` : ''}`;
	});
	console.log(`${ok ? 'ok  ' : 'FAIL'} feeder seed ${run.seed}: ready ${s(run.ready)}; ${birds.join('; ')}${late ? `: not ready by ${FEEDER_READY} s` : ''}${away.length ? `: no ${away.join(' or ')} down at it by ${FEEDER_BY} s` : ''}`);
}
console.log(`${feet ? 'FAIL' : 'ok  '} feet: ${still} poses not flying; on the ground ${feetRange.ground.map((v) => v.toFixed(3)).join('..')} m over it, clinging ${feetRange.cling.map((v) => v.toFixed(3)).join('..')} m off the part; ${feet} outside -${LIMIT}..${TOUCH}`);

const w = worst as Hit | null;
console.log(`${breaches ? 'FAIL' : 'ok  '} bodies: ${samples} poses in the air and ${still} not, body and wing tips (bird kinds ${BIRD_KINDS.length}), ${breaches} more than ${LIMIT} m into anything; nearest a surface ${f(closest)} m`);
if (w) console.log(`       deepest: ${f(w.depth)} m into ${w.what}, bird ${w.bird} at t ${f(w.t)} (${w.case}) at (${w.at.map(f).join(', ')})`);
const bad = breaches + badPerch + feet + wormBad + boutBad + bodyBad + trustBad + feederBad;
console.log(`hero-bird-check${planted ? ' (planted)' : ''}: ${bad ? `${bad} breaches` : 'the birds fly clear, stand on what they stand on, keep out of the fox, the worms come with the wet and stay eaten, the robin works the lawn after rain, they stand on the robot, not in it, and come to the feeder'} (${Math.round(performance.now() - t0)} ms)`);
process.exit(bad ? 1 : 0);

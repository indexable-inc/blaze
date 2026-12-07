/**
 * The proof that the robot's hands get to where its acts put them: every act of the rehearsal (hero-rehearsal.ts:
 * each of its acts at its place, its palm held out to the tit, the scenes it uses its hands in, what it builds) played
 * headless from its own fresh start, and every step of an act each hand as drawn (behave.ts `Robot.limbs`) against
 * the hand as the act asked for it (`Robot.asked`, before anything gave way). Each act's hand (`part | act | hand`)
 * is told by its miss over the act: p50, p95 and the longest run of steps more than `MISS` off.
 *
 * A miss is the arm solver (behave.ts `giveWay`, body.ts `armClear`) holding the hand off a target in a solid, in the
 * fox or in the robot's own barrel, or one it never gets back to: the target in the wrong place, or the solver stuck
 * (the thorn's holding hand hung 0.2 m under its target from the bow on). Hands carried up past a desk's edge
 * (`carry`) and taps are as asked: they are in what is asked for.
 *
 * As a ratchet (`--ratchet`, check:hero) it is held to scripts/hero-reach-baseline.json: it fails on an act's hand
 * whose p95 is more than `SLACK` worse than its entry, or one not in it whose p95 is over `MISS`. An entry better than
 * it was, or gone, is reported ("--ratchet --shrink" writes the file so, never looser). The parts run in `JOBS`
 * processes at once.
 *
 *   bun scripts/hero-reach-check.ts --ratchet            against the baseline (check:hero)
 *   bun scripts/hero-reach-check.ts --ratchet --shrink   and the baseline written with what got better
 *   bun scripts/hero-reach-check.ts --ratchet --plant reach
 *                                                        the right hand asked for 10 cm in toward the barrel's middle
 *                                                        (behave.ts \`Sim.fault('reach')\`): must FAIL
 *   bun scripts/hero-reach-check.ts --ratchet --only 'scene pet'
 *                                                        a quick partial ratchet: only those parts (see ONLY)
 *   bun scripts/hero-reach-check.ts --ratchet --only changed
 *                                                        only the parts the change since the map reaches (scripts/part-map.ts:
 *                                                        a whole ratchet that passes writes scripts/hero-reach-map.json)
 *   bun scripts/hero-reach-check.ts                      every act's hand, worst p95 first
 *   bun scripts/hero-reach-check.ts --at thornPull [--part 'scene thorn'] [--every 0.25] [--seed 2]
 *                                                        that act step by step: each hand asked for and as drawn, its
 *                                                        elbow, how far off, and what is pushing it (the nearest solid,
 *                                                        the fox, its own barrel and head) for both arms
 */
// (engine.ts first: world.ts and shaders.wgsl.ts import each other through it.)
import '../client/lib/hero/engine';
import { DT, type Robot, Sim, type SimInput, armGivesTo } from '../client/lib/hero/behave';
import { ARM_RS, armRoom, solidDist3, toLocal } from '../client/lib/hero/body';
import { type V3, translate } from '../client/lib/hero/math';
import { robotBody, robotHead } from '../client/lib/hero/rig';
import { layWorld } from '../client/lib/hero/scene';
import { SOLIDS } from '../client/lib/hero/world';
import { heavyProcess } from './heavy';
import { CONTROLS, changedParts, light, readMap, recorder, runPart } from './part-map';
import { type Part, robotActParts, sceneParts, spellPart, worksParts } from './hero-rehearsal';

const arg = (name: string): string | undefined => {
	const i = process.argv.indexOf(`--${name}`);
	return i < 0 ? undefined : (process.argv[i + 1] ?? '');
};
const has = (name: string) => process.argv.includes(`--${name}`);
/** A hand this far off what its act asked for is a miss (metres): a hand off a paw, a key, a cup by that is seen to be. */
const MISS = 0.05;
/** How much worse an entry's p95 may come out before the ratchet fails (metres): an act's draws moved by a change elsewhere. */
const SLACK = 0.01;
/** How many processes run the parts at once. */
const JOBS = 6;
const BASELINE = new URL('./hero-reach-baseline.json', import.meta.url).pathname;
const PLANT = arg('plant');
if (PLANT && PLANT !== 'reach') throw new Error(`--plant: reach (got ${PLANT})`);
const SEED = Number(arg('seed') ?? 1);
const HANDS = ['L', 'R'] as const;

/** The parts whose acts use the hands: every act of its own, the palm spell, the scenes with hands in them, the works. */
const PARTS: Part[] = [...robotActParts(), spellPart('palm'), ...sceneParts(['pet', 'comfort', 'greet', 'thorn']), ...worksParts()];
/** One act's hand over a part: its miss at the middle and at p95, its longest run over `MISS` (seconds), its steps. */
/** An act hand as measured (`note`: in the baseline, why an entry was raised by hand). */
type Entry = { key: string; p50: number; p95: number; over: number; steps: number; worstAt: string; note?: string };
type Baseline = { entries: Entry[] };

layWorld();

/** Part `p` from its fresh start, each step handed to `each` while the robot is in an act. */
function play(p: Part, each: (sim: Sim, r: Robot, t: number) => void) {
	const sim = new Sim(SEED, SOLIDS, p.at);
	if (PLANT) sim.fault('reach');
	const done = p.start(sim);
	const input: SimInput = { pointer: [0, -50, 0], push: 0, pressed: -1e9, poked: [-1e9, -1e9] };
	const steps = Math.round(p.secs / DT);
	for (let k = 0; k < steps && !done(); k++) {
		sim.step(input);
		const r = sim.robot;
		if (r.act && r.asked.length === 2 && r.limbs.length === 6) each(sim, r, sim.time);
	}
}
const off = (r: Robot, i: number) => {
	const g = r.limbs[i * 3 + 2].p;
	const w = r.asked[i].hand;
	return Math.hypot(g[0] - w[0], g[1] - w[1], g[2] - w[2]);
};
const pct = (xs: number[], q: number) => xs[Math.min(xs.length - 1, Math.floor(q * xs.length))];

/** Part `p`'s entries. */
function measure(p: Part): Entry[] {
	const misses = new Map<string, { d: number[]; run: number; over: number; worst: number; worstAt: string; act: string }>();
	play(p, (_sim, r, t) => {
		for (let i = 0; i < 2; i++) {
			const key = `${p.name} | ${r.act} | ${HANDS[i]}`;
			let m = misses.get(key);
			if (!m) misses.set(key, (m = { d: [], run: 0, over: 0, worst: -1, worstAt: '', act: r.act }));
			const d = off(r, i);
			m.d.push(d);
			m.run = d > MISS ? m.run + DT : 0;
			m.over = Math.max(m.over, m.run);
			if (d > m.worst) [m.worst, m.worstAt] = [d, `${t.toFixed(2)} s`];
		}
		// (A run over `MISS` ends with its act.)
		for (const m of misses.values()) if (m.act !== r.act) m.run = 0;
	});
	return [...misses].map(([key, m]) => {
		const d = m.d.slice().sort((a, b) => a - b);
		return { key, p50: pct(d, 0.5), p95: pct(d, 0.95), over: m.over, steps: d.length, worstAt: `${(m.worst * 100).toFixed(1)} cm at ${m.worstAt}` };
	});
}

const cm = (x: number) => `${(x * 100).toFixed(1).padStart(5)} cm`;
const show = (e: Entry) => `${e.key}: p50 ${cm(e.p50)}, p95 ${cm(e.p95)}, ${e.over.toFixed(2)} s over ${MISS * 100} cm at most (${e.steps} steps; worst ${e.worstAt})`;

/**
 * `--only <name>[,<name>...]`: those parts of the rehearsal alone (a part's whole name or its first words: `scene pet`,
 * `works feeder`, `robot`). With `--ratchet` it is a quick partial ratchet for a change to those parts: new and worse
 * entries are held as ever, gone ones are not told (the other parts did not run), `--shrink` is refused, and (collide)
 * the seeded minutes are skipped. check:hero always runs the whole. `--only changed`: the parts the change since the map
 * reaches (`CHANGED`).
 */
const ONLY = arg('only')?.split(',').map((s) => s.trim());
if (ONLY && has('shrink')) throw new Error('--only with --shrink: the baseline only gets tighter from a whole run');
/** Which parts ran which lines (scripts/part-map.ts): written by a whole ratchet that passes, read by `--only changed`. */
const MAP = new URL('./hero-reach-map.json', import.meta.url).pathname;
/** `--only changed`: the parts the change since the map reaches, or every part (`run` null, a whole run) when it cannot tell. */
const CHANGED = ONLY?.join(',') === 'changed' ? changedParts(readMap(MAP), MAP, import.meta.path, PARTS.map((p) => p.name), `seed ${SEED}`) : undefined;
if (CHANGED) for (const l of CHANGED.told) console.log(l);
if (CHANGED?.run?.size === 0) {
	console.log('PASS: the change reaches no part');
	process.exit(0);
}
/** A partial run of a few parts, and each of its parts' processes, takes no heavy slot (part-map.ts `light`). */
const LIGHT = light(CHANGED);
// One of the Mac's heavy slots while this runs (none more when a run that holds one started it): scripts/heavy.ts.
if (!LIGHT) await heavyProcess('hero-reach-check');

// One part, as one of the processes that run them: its entries as JSON on the last line.
const ONE = arg('one');
if (ONE !== undefined) {
	console.log(JSON.stringify(measure(PARTS[Number(ONE)])));
	process.exit(0);
}

// One act step by step (`--at`).
const AT = arg('at');
if (AT !== undefined) {
	const name = arg('part') ?? (PARTS.some((p) => p.name === `robot ${AT}`) ? `robot ${AT}` : undefined);
	const p = PARTS.find((q) => q.name === name);
	if (!p) throw new Error(`--at ${AT}: name its part with --part (${PARTS.map((q) => q.name).join(', ')})`);
	const every = Number(arg('every') ?? 0.25);
	const f3 = (v: readonly number[]) => `(${v.map((x) => x.toFixed(3)).join(', ')})`;
	let next = -1;
	let seen = 0;
	play(p, (sim, r, t) => {
		if (r.act !== AT || t < next - DT / 2) return;
		next = t + every;
		seen++;
		const pose = r.pose;
		const body = robotBody(pose);
		const head = robotHead(pose, translate(0, 0, 0));
		const solids = sim.bodySolids.filter(armGivesTo);
		console.log(`${t.toFixed(2)} s ${r.act}: robot at (${r.mover.x.toFixed(2)}, ${r.mover.z.toFixed(2)}) h ${r.mover.h.toFixed(2)}, lean ${pose.lean.toFixed(2)}, squat ${pose.squat.toFixed(2)}, twist ${pose.twist.toFixed(2)}, leading hand ${r.leadR ? 'R' : 'L'}`);
		for (let i = 0; i < 2; i++) {
			const side = i ? 1 : -1;
			const a = r.asked[i];
			// (Its own room: the arm as asked for, in its body's frame, the left mirrored to the right's.)
			const local = (q: V3): V3 => {
				const l = toLocal(body, q);
				return [l[0], l[1], side * l[2]];
			};
			const room = armRoom(1, { hand: local(a.hand), elbow: local(a.elbow) }, head, []);
			// (Where its solver was sent: the asked arm put clear of its own barrel and head, `armClear`.)
			const posed = r.armGives[i].posedPts()?.[2];
			console.log(`   hand ${HANDS[i]} off ${cm(off(r, i))}: asked ${f3(a.hand)} posed ${posed ? f3(posed) : '-'} drawn ${f3(r.limbs[i * 3 + 2].p)}; elbow asked ${f3(a.elbow)} drawn ${f3(r.limbs[i * 3].p)}; asked arm's room from its barrel and head ${cm(room)}`);
			// (Each ball of the arm as drawn, and as asked for: what the asked one is in is what holds the drawn one off.)
			const mid = (u: V3, v: V3): V3 => [(u[0] + v[0]) / 2, (u[1] + v[1]) / 2, (u[2] + v[2]) / 2];
			const gaps = (n: string, j: number, q: V3) => {
				let solid = '';
				let gap = Infinity;
				for (const s of solids) {
					const g = solidDist3(s, q) - ARM_RS[j];
					if (g < gap) [gap, solid] = [g, s.name];
				}
				let fox = Infinity;
				for (const b of sim.fox.balls) fox = Math.min(fox, Math.hypot(b.p[0] - q[0], b.p[1] - q[1], b.p[2] - q[2]) - b.r - ARM_RS[j]);
				return `${n}: ${solid ? `${solid} ${cm(gap)}` : 'no solid'}, fox ${cm(fox)}`;
			};
			const parts = ['elbow', 'forearm', 'hand'];
			console.log(`      drawn ${parts.map((n, j) => gaps(n, j, r.limbs[i * 3 + j].p)).join('; ')}`);
			console.log(`      asked ${parts.map((n, j) => gaps(n, j, [a.elbow, mid(a.elbow, a.hand), a.hand][j])).join('; ')}`);
		}
	});
	if (!seen) throw new Error(`--at ${AT}: part "${p.name}" never played it`);
	process.exit(0);
}

/** Only some of the parts run: a partial ratchet. */
const PARTIAL = ONLY !== undefined && CHANGED?.run !== null;
const chosen = (name: string) => (CHANGED ? CHANGED.run === null || CHANGED.run.has(name) : !ONLY || ONLY.some((o) => name === o || name.startsWith(`${o} `)));
const todo = PARTS.map((p, i) => [p, i] as const).filter(([p]) => chosen(p.name)).map(([, i]) => i);
if (!todo.length) throw new Error(`--only ${ONLY}: no part (${PARTS.map((p) => p.name).join(', ')})`);
const t0 = performance.now();
const base: Baseline | null = has('ratchet') ? await Bun.file(BASELINE).json() : null;
/** A whole ratchet that passes records the map (scripts/part-map.ts): every part run probed. */
const RECORD = base && !PARTIAL && !PLANT ? recorder(MAP, import.meta.path, PARTS.map((p) => p.name), `seed ${SEED}`) : null;
const runs: Entry[][] = [];
let next = 0;
const worker = async () => {
	while (next < todo.length) {
		const i = todo[next++];
		const out = await runPart(import.meta.path, ['--one', String(i), '--seed', String(SEED), ...(PLANT ? ['--plant', PLANT] : []), ...(LIGHT ? ['--light'] : [])], RECORD?.probe((PARTS[i] as Part).name));
		if (out === null) throw new Error(`hero-reach-check: part "${PARTS[i].name}" failed`);
		runs[i] = JSON.parse(out.trim().split('\n').at(-1) as string) as Entry[];
	}
};
await Promise.all(Array.from({ length: JOBS }, worker));
const now = runs.flat();
const byKey = new Map(now.map((e) => [e.key, e]));
console.log(`hero-reach-check: ${todo.length} parts, ${now.length} act hands, ${now.reduce((a, e) => a + e.steps, 0)} steps measured in ${((performance.now() - t0) / 1000).toFixed(1)} s (seed ${SEED}${PLANT ? `, planted ${PLANT}` : ''})`);
let failed = false;
if (!base) {
	for (const e of now.slice().sort((a, b) => b.p95 - a.p95)) if (e.p95 > MISS || has('all')) console.log(`  ${e.p95 > MISS ? 'MISS' : '    '} ${show(e)}`);
	if (has('write-baseline')) {
		if (await Bun.file(BASELINE).exists()) throw new Error(`${BASELINE} exists: it only gets tighter (--ratchet --shrink)`);
		await Bun.write(BASELINE, `${JSON.stringify({ entries: now }, null, '\t')}\n`);
		console.log(`baseline: ${now.length} act hands written to ${BASELINE}`);
	}
} else {
	const known = new Map(base.entries.map((e) => [e.key, e]));
	const fresh = now.filter((e) => !known.has(e.key) && e.p95 > MISS);
	const worse = now.filter((e) => known.has(e.key) && e.p95 > (known.get(e.key) as Entry).p95 + SLACK);
	const better = now.filter((e) => known.has(e.key) && e.p95 < (known.get(e.key) as Entry).p95 - SLACK);
	const gone = PARTIAL ? [] : base.entries.filter((e) => !byKey.has(e.key));
	for (const e of fresh) console.log(`  NEW    ${show(e)}`);
	for (const e of worse) console.log(`  WORSE  ${show(e)}; the baseline's p95 ${cm((known.get(e.key) as Entry).p95)}`);
	for (const e of better) console.log(`  BETTER ${show(e)}; the baseline's p95 ${cm((known.get(e.key) as Entry).p95)}`);
	for (const e of gone) console.log(`  GONE   ${e.key}: no longer played`);
	console.log(`ratchet: ${now.length} act hands against ${known.size} in the baseline: ${fresh.length} new misses, ${worse.length} worse, ${better.length} better, ${gone.length} gone${better.length + gone.length && !has('shrink') && !PARTIAL ? ' (run --ratchet --shrink to take them in)' : ''}${PARTIAL ? ` (partial: --only ${ONLY?.join(',')})` : ''}`);
	failed = fresh.length + worse.length > 0;
	if (has('shrink') && !failed) {
		// (Each as measured now, but no looser than it was; one new to it taken in as it is.)
		const kept = now.map((e) => {
			const b = known.get(e.key);
			return b && b.p95 < e.p95 ? b : e;
		});
		await Bun.write(BASELINE, `${JSON.stringify({ entries: kept }, null, '\t')}\n`);
		console.log(`baseline: ${kept.length} act hands in ${BASELINE}`);
	}
}
if (RECORD && !failed) {
	const m = RECORD.write(CONTROLS.reach);
	for (const l of m.told) console.log(l);
	failed = !m.ok;
} else RECORD?.drop();
console.log(`${failed ? 'FAIL' : 'PASS'} in ${((performance.now() - t0) / 1000).toFixed(1)} s${PLANT ? ` (planted ${PLANT}: a FAIL is the right answer)` : ''}`);
process.exit(failed ? 1 : 0);

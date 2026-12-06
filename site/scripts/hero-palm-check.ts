/**
 * When the robot first holds a crumb out (`Robot.palmAt`, a natural run with the sky's own weather), whether the tit
 * takes it, and why no palm came earlier. Seeds in parallel (worker threads), one heavy slot.
 *
 *   bun scripts/hero-palm-check.ts [seeds=1-5] [to=1800]
 *   bun scripts/hero-palm-check.ts --why <seed> [to=1800]
 *
 * Each seed prints its first palm and the crumb taken, then the seconds from `CRUMB.first` to that palm by the reason
 * the robot gives (`Robot.palmNo`, behave.ts `PalmNo`: busy, night, rain, fox, late, gap, tit, way), or `walk` (a
 * walk to a palm cut short, and the `CRUMB.retry` after it), or `held` (it would, and `Sim.direct` did not ask: a
 * beat of the works, say). Then when the crumb was taken, and on which palm: one the tit did not come to (the fox
 * near, the tit off on its way) is held out again at the next chance (`Robot.spellOver`), and why it waited while
 * each was out. Fails if a seed has no palm by `to`, or none before `soon` seconds on all but one, or the crumb
 * was not taken by `to` on any seed (the tit comes to every crumb it may: `Sim.palmTitBy`).
 *
 * `--why <seed>`: that seed's first palm, the plan (`RobotSpell.plan`: where `Robot.palmAt` planned the crumb and when
 * the tit could come) beside what the tit's check sees every half second while it is out (`Sim.trustNo`, the palm as it
 * is, `Sim.palmVisit`, how far from the plan, the tit about, its way down there, `robotVisitFlight`, and the spell's end).
 */
// (engine.ts first: world.ts and shaders.wgsl.ts import each other through it.)
import '../client/lib/hero/engine';
import { CRUMB, type PalmNo, Sim, type TrustNo } from '../client/lib/hero/behave';
import { birdAbout, robotVisitFlight } from '../client/lib/hero/birds';
import { layWorld } from '../client/lib/hero/scene';
import { weatherAt } from '../client/lib/hero/sky';
import { REST } from '../client/lib/hero/story';
import { heavyProcess } from './heavy';
import { Worker, isMainThread, parentPort } from 'node:worker_threads';

type Why = PalmNo | 'walk' | 'held';
/** The first palm wanted by this many seconds in, on all seeds but one. */
const SOON = 600;
/** Why the tit had not taken the crumb, each half second it was out (`Sim.trustNo`; `none`: not refused, not yet asked or on its way). */
type Wait = TrustNo | 'none';
type Row = { seed: number; palm: number | null; taken: number | null; tries: number; why: Partial<Record<Why, number>>; wait: Partial<Record<Wait, number>>; cut: number };

function firstPalm(seed: number, to: number): Row {
	layWorld();
	const sim = new Sim(seed);
	const r = sim.robot;
	const row: Row = { seed, palm: null, taken: null, tries: 0, why: {}, wait: {}, cut: 0 };
	let last: unknown = null;
	let walkFrom = -1;
	let cutAt = Number.NEGATIVE_INFINITY;
	let next = CRUMB.first;
	const why = (): Why => (sim.time - cutAt < CRUMB.retry ? 'walk' : (r.palmNo() ?? 'held'));
	while (sim.time < to) {
		sim.step({ ...REST, weather: weatherAt(sim.time, { seed, origin: 0 }) });
		const s = sim.robotSpell;
		if (s?.kind === 'palm' && s !== last) {
			last = s;
			row.tries++;
		}
		if (row.palm === null) {
			if (s?.kind === 'palm') row.palm = +sim.time.toFixed(1);
			else if (r.spellComing && walkFrom < 0) walkFrom = sim.time;
			else if (!r.spellComing && walkFrom >= 0) {
				// (Its walk to a spell over and no spell begun: cut short.)
				if (!s) {
					row.cut++;
					cutAt = sim.time;
				}
				walkFrom = -1;
			}
			if (row.palm === null && sim.time >= next) {
				const w = why();
				row.why[w] = (row.why[w] ?? 0) + 1;
				next += 1;
			}
		} else if (sim.crumbTaken && row.taken === null) row.taken = +sim.time.toFixed(1);
		else if (row.taken === null && s?.kind === 'palm' && sim.tick % 30 === 0) {
			const w: Wait = sim.trustNo ?? 'none';
			row.wait[w] = (row.wait[w] ?? 0) + 0.5;
		}
		if (row.taken !== null) break;
	}
	return row;
}

/** `--why`: the first palm on `seed`, its plan, then what the tit's check sees each half second till it is taken or put away. */
function whyPalm(seed: number, to: number) {
	layWorld();
	const sim = new Sim(seed);
	const f = (v: readonly number[]) => `(${v.map((x) => x.toFixed(2)).join(', ')})`;
	let next = 0;
	let begun = false;
	while (sim.time < to) {
		sim.step({ ...REST, weather: weatherAt(sim.time, { seed, origin: 0 }) });
		const s = sim.robotSpell;
		if (s?.kind !== 'palm') {
			if (begun) break;
			continue;
		}
		const t = sim.time;
		if (!begun) {
			begun = true;
			const m = sim.robot.mover;
			console.log(`seed ${seed}: palm at ${t.toFixed(1)} s, the robot at ${f([m.x, m.z])}; out ${s.from.toFixed(1)} to ${s.to.toFixed(1)} s`);
			console.log(s.plan ? `  plan: the crumb at ${f(s.plan.at)}, the tit could come at ${s.plan.tit.toFixed(1)} s` : '  plan: none (asked for)');
		}
		if (t < next) continue;
		next = t + 0.5;
		const v = sim.palmVisit();
		const way = v ? robotVisitFlight(1, t, sim.wx.wetAt, sim.birdMoves, v.at, v.yaw, (p, room) => sim.visitRoom(p, room, true)) : null;
		const off = v && s.plan ? Math.hypot(v.at[0] - s.plan.at[0], v.at[1] - s.plan.at[1], v.at[2] - s.plan.at[2]).toFixed(2) + ' m off plan' : '';
		const said = sim.crumbTaken === s ? 'taken' : sim.trust ? 'coming' : (sim.trustNo ?? '-');
		console.log(`  ${t.toFixed(1)}  tit: ${said.padEnd(7)} palm ${v ? f(v.at) + ' ' + off : 'not out'}  about ${birdAbout(1, t, 0, sim.wx.wetAt, sim.birdMoves) ? 'yes' : 'no '}  way down ${way === null ? 'none' : way.toFixed(2) + ' s'}  out to ${s.to.toFixed(1)}`);
		if (sim.crumbTaken === s) break;
	}
	if (!begun) console.log(`seed ${seed}: no palm by ${to} s`);
}

const whyAt = process.argv.indexOf('--why');
if (isMainThread && whyAt >= 0) {
	await heavyProcess('hero-palm-check');
	whyPalm(Number(process.argv[whyAt + 1] ?? 1), Number(process.argv[whyAt + 2] ?? 1800));
	process.exit(0);
}

if (!isMainThread) {
	parentPort?.on('message', (j: { seed: number; to: number }) => parentPort?.postMessage(firstPalm(j.seed, j.to)));
	await new Promise<never>(() => {});
}

await heavyProcess('hero-palm-check');
const [a, b] = (process.argv[2] ?? '1-5').split('-').map(Number);
const to = Number(process.argv[3] ?? 1800);
const seeds = Array.from({ length: (b ?? a) - a + 1 }, (_, i) => a + i);
const rows = await Promise.all(
	seeds.map(
		(seed) =>
			new Promise<Row>((res) => {
				const w = new Worker(new URL(import.meta.url));
				w.once('message', (row: Row) => (w.terminate(), res(row)));
				w.postMessage({ seed, to });
			}),
	),
);
for (const o of rows) {
	const why = Object.entries(o.why).sort((x, y) => y[1] - x[1]).map(([k, n]) => `${k} ${n}s`).join(', ');
	const wait = Object.entries(o.wait).sort((x, y) => y[1] - x[1]).map(([k, n]) => `${k} ${n}s`).join(', ');
	const on = `${o.tries} palm${o.tries === 1 ? '' : 's'}${wait ? `, the tit waited: ${wait}` : ''}`;
	console.log(`seed ${o.seed}: palm ${o.palm ?? 'none'}${o.palm === null ? '' : o.taken === null ? `, crumb not taken by ${to} s (${on})` : `, taken ${o.taken} (${on})`}; before it from ${CRUMB.first} s: ${why || '-'}${o.cut ? `; walks cut ${o.cut}` : ''}`);
}
const none = rows.filter((o) => o.palm === null).length;
const soon = rows.filter((o) => o.palm !== null && o.palm < SOON).length;
const taken = rows.filter((o) => o.taken !== null).length;
const fail = none > 0 || soon < rows.length - 1 || taken < rows.length;
console.log(`${fail ? 'FAIL' : 'ok'}: first palms ${rows.length - none}/${rows.length} by ${to} s, ${soon} before ${SOON} s, crumb taken in ${taken} (all but one wanted before ${SOON} s, all taken)`);
process.exit(fail ? 1 : 0);

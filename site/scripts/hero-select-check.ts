/**
 * The proof that the line drawn round the thing under the pointer goes round that thing and nothing else, and that
 * the pointer picks what is outlined. Each thing that can be pointed at (mesh.ts WHO: the robot, the fox, the
 * terminal, the firebox's door, the day dial) is drawn close up with the pointer over it and without, in headless
 * Chrome, and read back from the engine's own targets (client/lib/hero/select-probe.ts). Fails (exit 1) if any of:
 *   uncovered   a pixel where the thing is seen is not in its selection
 *   on thing    the pointer changed a pixel where the thing is seen (ink on the thing itself)
 *   off line    it changed a pixel neither in the selection nor beside it
 *   gaps        a pixel just outside where the thing is seen is not inked (the line is not closed)
 *   dotted      where it is hidden, fewer than a third of the pixels round it are inked
 *   pick        a pick (Engine.pick) at the middle of what is seen of it names something else
 *
 *   bun scripts/hero-select-check.ts           the five, at two seconds (the walkers in different poses)
 *   bun scripts/hero-select-check.ts --quick   at one second
 *   bun scripts/hero-select-check.ts --plant   the line read two art pixels off the thing: must FAIL
 *
 * Needs Google Chrome with WebGPU (the Mac).
 */
import { join } from 'node:path';
import type { SelectResult, SelectRun } from '../client/lib/hero/select-probe';
import { inChrome } from './hero-chrome';

const site = join(import.meta.dir, '..');
const plant = process.argv.includes('--plant');
const quick = process.argv.includes('--quick');
const t0 = performance.now();
// (The firebox and the dial at seconds when the fire is out: while it burns, the heat above it wobbles the picture,
// the line with it, a pixel or two sideways, and what is read back unwobbled would not line up.)
const things: (Omit<SelectRun, 'time' | 'plant'> & { times: number[] })[] = [
	{ who: 'robot', follow: 'robot', zoom: [0, 0, 4], times: [12, 45] },
	{ who: 'fox', follow: 'fox', zoom: [0, 0, 5], times: [12, 45] },
	{ who: 'terminal', at: [0.42, 1.3, 0.64], zoom: [0, 0, 4], times: [12, 45] },
	{ who: 'firebox', at: [-3.55, 1.6, -1.6], zoom: [0, 0, 3], times: [12, 30] },
	{ who: 'dial', at: [-4.25, 2.55, -1.64], zoom: [0, 0, 7], times: [12, 30] },
];
const runs: SelectRun[] = things.flatMap(({ times, ...t }) => (quick ? times.slice(0, 1) : times).map((time) => ({ ...t, time, plant })));
const entry = `import { selectProbe } from '${join(site, 'client/lib/hero/select-probe.ts')}';
window.__run = (run) => selectProbe(run);`;

let bad = 0;
await inChrome<SelectRun, SelectResult>('hero-select-check', entry, runs, (run, r) => {
	const fails: string[] = [];
	if (r.seen < 20) fails.push(`only ${r.seen} pixels of it seen`);
	if (r.uncovered) fails.push(`${r.uncovered} uncovered`);
	if (r.onThing) fails.push(`${r.onThing} on thing`);
	if (r.offLine) fails.push(`${r.offLine} off line`);
	if (r.gaps) fails.push(`${r.gaps} gaps`);
	if (r.dotted > 20 && r.dottedInked < r.dotted / 3) fails.push(`dotted ${r.dottedInked}/${r.dotted}`);
	if (r.picked !== r.want) fails.push(`pick at ${r.pickAt.join(',')} gave ${r.picked}, not ${r.want}`);
	bad += fails.length ? 1 : 0;
	console.log(
		`${fails.length ? 'FAIL' : 'ok  '} ${run.who.padEnd(8)} t ${String(run.time).padEnd(3)} seen ${r.seen}, selected ${r.selected}, line ${r.ring} (+ dotted ${r.dottedInked}/${r.dotted}), changed ${r.changed}, pick ${r.picked}${fails.length ? `: ${fails.join('; ')}` : ''}`,
	);
	if (fails.length && r.faults.length) console.log(`       first: ${r.faults.join('; ')}`);
});
console.log(`hero-select-check${plant ? ' --plant' : ''}: ${bad ? `${bad} of ${runs.length} wrong` : `every line goes round its thing, closed, and the pick names it`} (${Math.round((performance.now() - t0) / 1000)} s)`);
process.exit(bad ? 1 : 0);

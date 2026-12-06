/**
 * The proof that nothing the wind carries goes into the things standing in the home page's picture: the shader's
 * own cards (COMMON `carried`, through `Engine.probe` and client/lib/hero/probe.ts `airProbe`), every fire lit, at 15
 * frames a second over a whole day (72 s), in fair weather and in a storm: motes, sparks and fireflies, steam and
 * smoke, embers, butterflies, torn leaves and seeds, petals, dust, the leaves falling from the great tree, and each
 * drawn point of each wind line (cardF leaves out what of a line is inside a solid). Each is tested against the air's
 * solids exactly (client/lib/hero/flow.ts `airSolids`: the walkers' solids, tops measured from y 0, with the
 * machine's true masses), and fails (exit 1) if any is more than 5 mm inside one. It fails too if anything of the
 * fire (a card on the fire's light: the embers out of the grate and the stack, the stack's smoke) is drawn over the
 * firebox door's glass, in front of it: the fire is behind that glass, and its sparks leave only by the stack and
 * the grate.
 *
 *   bun scripts/hero-air-check.ts            fair and storm, a day each (about a minute)
 *   bun scripts/hero-air-check.ts --quick    a third of a day each
 *   bun scripts/hero-air-check.ts --plant    the wind blind to the world, as it was (straight downwind, through
 *                                            whatever stands there): must FAIL
 *   bun scripts/hero-air-check.ts --plant-door  the sparks the firebox once threw out through its door's top, where
 *                                            there is no opening (they rose over the glass): must FAIL
 *
 * Needs Google Chrome with WebGPU (the Mac).
 */
import { join } from 'node:path';
import type { AirResult, AirRun } from '../client/lib/hero/probe';
import { DAY } from '../client/lib/hero/sky';
import { inChrome } from './hero-chrome';

const site = join(import.meta.dir, '..');
const plant = process.argv.includes('--plant');
const plantDoor = process.argv.includes('--plant-door');
const quick = process.argv.includes('--quick');
const t0 = performance.now();
const seconds = quick ? DAY / 3 : DAY;
const runs: AirRun[] = [
	{ name: 'fair', sky: { seed: 1, held: [[0, 'clear']] }, from: 300, seconds, fps: 15, plant, plantDoor },
	{ name: 'storm', sky: { seed: 1, held: [[0, 'storm']] }, from: 300, seconds, fps: 15, plant, plantDoor },
];
const entry = `import '${join(site, 'client/lib/hero/engine.ts')}';
import { airProbe } from '${join(site, 'client/lib/hero/probe.ts')}';
window.__run = (run) => airProbe(run);`;

let bad = 0;
const f = (x: number) => x.toFixed(3);
await inChrome<AirRun, AirResult>('hero-air-check', entry, runs, (run, r) => {
	bad += r.inside + r.overDoor;
	const seen = Object.entries(r.tested)
		.map(([k, v]) => `${k} ${v}`)
		.join(', ');
	console.log(`${r.inside ? 'FAIL' : 'ok  '} ${String(run.name).padEnd(6)} ${r.frames} frames: ${r.inside} inside a solid; tested ${seen}; nearest a surface ${f(r.closest)} m`);
	if (r.inside) console.log(`       by what: ${JSON.stringify(r.byWhat)}`);
	console.log(`${r.overDoor ? 'FAIL' : 'ok  '} ${String(run.name).padEnd(6)} the fire's cards over the door's glass: ${r.overDoor} of ${r.fireTested}`);
	const o = r.firstOverDoor;
	if (o) console.log(`       first: t ${f(o.t)} ${o.what} #${o.index} at (${o.at.map(f).join(', ')}) ${f(o.depth)} m before the glass`);
	for (const [label, h] of [['first', r.first], ['worst', r.worst]] as const)
		if (h) console.log(`       ${label}: t ${f(h.t)} ${h.what} #${h.index} at (${h.at.map(f).join(', ')}) ${f(h.depth)} m inside ${h.solid}`);
});
console.log(`hero-air-check${plant ? ' --plant' : ''}${plantDoor ? ' --plant-door' : ''}: ${bad ? `${bad} inside a solid or over the door's glass` : 'nothing the wind carries went into anything, nothing of the fire over the door\'s glass'} over ${runs.length} runs (${Math.round((performance.now() - t0) / 1000)} s)`);
process.exit(bad ? 1 : 0);

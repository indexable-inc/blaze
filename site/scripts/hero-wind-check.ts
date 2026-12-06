/**
 * The proof that what the wind moves in the home page's picture moves smoothly: no shaking, no pops. Asks the
 * page's own shader (client/lib/hero/probe.ts `windProbe`, through `Engine.probe`) where each thing the wind moves is
 * at every frame (grass, flower stems and heads, ferns, the trees' leaves and the ivy's, falling leaves, every kind
 * of card the air carries, the hung wire), on the page's own picture (the wide frame, 3 device pixels to the art
 * pixel), and measures per thing, in art pixels:
 *   shake  the RMS of what is left once a 0.25 s moving mean is taken away: motion faster than about 4 a second;
 *   turns  how often a second it goes back by more than half an art pixel (a sway at 0.3 Hz turns 1.2 times, x and y);
 *   pops   frames whose second difference is more than 0.75 art pixel: a jump, or a start or stop with no easing.
 * It fails (exit 1) if a class's limit (LIMITS below) is passed, and if the same seconds drawn at 30, 60 and 120
 * frames a second put anything in different places (more than 0.05 art pixel).
 *
 *   bun scripts/hero-wind-check.ts             fair, a breezy visit, a storm: 20 s each at 60 fps (about a minute)
 *   bun scripts/hero-wind-check.ts --quick     8 s each
 *   bun scripts/hero-wind-check.ts --plant rate   puts one cause of shaking back (probe.ts WIND_PLANTS): must FAIL
 *   bun scripts/hero-wind-check.ts --src <dir> measures <dir>/client instead (a pinned copy: the before of a change)
 *   bun scripts/hero-wind-check.ts --json      the stats as JSON too (--out <file>: into a file, with --trace <class>
 *                                                the frames of a few of that class that popped)
 *   --runs fair,storm  --classes fern,grass  --seconds 20  --from 300   which runs, classes and stretch
 *   --try 'find=>replace'                        an edit to the probe's copy of the shader (repeatable): take a
 *                                                suspected cause out and watch the numbers move
 *
 * Needs Google Chrome with WebGPU (the Mac).
 */
import { join } from 'node:path';
import type { WindClass, WindResult, WindRun } from '../client/lib/hero/probe';
import { inChrome } from './hero-chrome';

const arg = (name: string) => {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
};
const site = join(import.meta.dir, '..');
const src = arg('src') ? join(arg('src')!, 'client') : join(site, 'client');
const plant = arg('plant');
const quick = process.argv.includes('--quick');
const json = process.argv.includes('--json');
// --brief: a line a run, each class as worst shake / 95th percentile turns a second / pops a second.
const brief = process.argv.includes('--brief');
const seconds = Number(arg('seconds') ?? (quick ? 8 : 20));
const from = Number(arg('from') ?? 300);
const t0 = performance.now();
// --try 'find=>replace' (repeatable): an edit to the probe's copy of the shader, to take a suspected cause out.
const tries = process.argv.flatMap((a, i) => (a === '--try' ? [process.argv[i + 1].split('=>') as [string, string]] : []));
const only = arg('runs')?.split(',');
const classes = arg('classes')?.split(',') as WindClass[] | undefined;

/** Per class: the most shake (art px, worst thing), turns a second (95th percentile thing) and pops (all things) allowed. */
const LIMITS: Partial<Record<WindClass, { shake: number; turns: number; pops: number }>> = {};

const runs: WindRun[] = ([
	{ name: 'fair', sky: { seed: 1, held: [[0, 'clear']] }, from, seconds, fps: 60, plant },
	{ name: 'breezy', sky: { seed: 3 }, from: from + 40, seconds, fps: 60, plant },
	{ name: 'storm', sky: { seed: 1, held: [[0, 'storm']] }, from, seconds, fps: 60, plant },
] as WindRun[]).filter((r) => !only || only.includes(r.name ?? '')).map((r) => ({ ...r, tries, ...(classes ? { classes } : {}), ...(arg('trace') ? { trace: arg('trace') as WindClass } : {}) }));
const entry = `import '${join(src, 'lib/hero/engine.ts')}';
import { windProbe } from '${join(src, 'lib/hero/probe.ts')}';
window.__run = (run) => windProbe(run);`;

let bad = 0;
const all: Record<string, WindResult> = {};
const pad = (s: string | number, n: number) => String(s).padStart(n);
await inChrome<WindRun, WindResult>('hero-wind-check', entry, runs, (run, r) => {
	all[run.name ?? ''] = r;
	if (brief) {
		console.log(`${run.name}: ${Object.entries(r.stats).map(([c, s]) => `${c} ${s.shake[2].toFixed(2)}/${s.turns[1].toFixed(1)}/${s.popRate.toFixed(2)}`).join('  ')}`);
		for (const [c, s] of Object.entries(r.stats)) {
			const lim = LIMITS[c as WindClass];
			if (lim && (s.shake[2] > lim.shake || s.turns[1] > lim.turns || s.pops > lim.pops)) bad++;
		}
		return;
	}
	console.log(`${run.name} (${r.frames} frames at ${r.fps} fps)      things  seen s  speed   shake p50/p95/max    turns/s p50/p95/max   pops (per s)`);
	for (const [c, s] of Object.entries(r.stats)) {
		const lim = LIMITS[c as WindClass];
		const over = lim && (s.shake[2] > lim.shake || s.turns[1] > lim.turns || s.pops > lim.pops);
		if (over) bad++;
		console.log(`${over ? 'FAIL' : 'ok  '} ${c.padEnd(12)} ${pad(s.things, 6)} ${pad(s.seen, 7)} ${pad(s.speed.toFixed(1), 6)}   ${s.shake.map((v) => v.toFixed(3)).join(' / ').padStart(20)}   ${s.turns.map((v) => v.toFixed(2)).join(' / ').padStart(18)}   ${s.pops} (${s.popRate})${s.firstPop ? `  first t ${s.firstPop.t.toFixed(3)} #${s.firstPop.index} d2 ${s.firstPop.d2} at ${s.firstPop.at.join(',')}` : ''}`);
	}
});
if (json) console.log(JSON.stringify(all));
if (arg("out")) await Bun.write(arg("out")!, JSON.stringify(all));
console.log(`hero-wind-check${plant ? ` --plant ${plant}` : ''}: ${bad ? `${bad} classes over their limits` : 'everything the wind moves moved smoothly'} over ${runs.length} runs (${Math.round((performance.now() - t0) / 1000)} s)`);
process.exit(bad ? 1 : 0);

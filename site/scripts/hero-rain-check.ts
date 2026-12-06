/**
 * The proof that the rain of the home page's picture never goes up: the shader's own drops (COMMON `dropsOf`,
 * `fallAt`, `dropFalls`, through `Engine.probe` and client/lib/hero/probe.ts) followed frame by frame, at 30, 60 and
 * 120 frames a second, through every change of weather: a visit's showers coming on and easing (drizzle first, then
 * the shower, then the clearing), a storm's, a late shower at a large clock, and hard switches between held weathers
 * (drizzle, rain, storm, clearing). For each drop that falls it asserts:
 *
 *   up        its head is never higher than a frame before (2 mm of float slack)
 *   aliased   it never moves more than half its column's spacing in a frame (the eye would pair it with the drop
 *             above and see the rain rise)
 *   back      what it does where it lands (landing: the splash, the rings) never runs backward
 *   lost      it never vanishes mid-air from one frame to the next (the whole rain jumping when the weather changes)
 *
 * and fails (exit 1) on any, printing the first and the worst.
 *
 *   bun scripts/hero-rain-check.ts            every run (about a minute)
 *   bun scripts/hero-rain-check.ts --quick    60 frames a second only
 *   bun scripts/hero-rain-check.ts --plant    the drops' size, speed and spacing following how hard it rains, as
 *                                             they once did: must FAIL (the rain rises as a shower comes on)
 *
 * Needs Google Chrome with WebGPU (the Mac).
 */
import { join } from 'node:path';
import type { RainResult, RainRun, Sky } from '../client/lib/hero/probe';
import { SPELL, weatherAt } from '../client/lib/hero/sky';
import { inChrome } from './hero-chrome';

const site = join(import.meta.dir, '..');
const plant = process.argv.includes('--plant');
const quick = process.argv.includes('--quick');
const t0 = performance.now();

// The windows: a shower's onset (its first drops to the full shower) and its end (the shower easing to the clearing).
const ONSET: [number, number] = [0.22, 0.46];
const END: [number, number] = [0.54, 0.74];
const windows: { name: string; sky: Sky; from: number; seconds: number }[] = [];
const shower = (name: string, seed: number, i: number) => {
	for (const [what, [a, b]] of [['onset', ONSET], ['end', END]] as const) windows.push({ name: `${name} ${what}`, sky: { seed }, from: (i + a) * SPELL, seconds: (b - a) * SPELL });
};
const rains = (seed: number, i: number) => weatherAt((i + 0.5) * SPELL, { seed, origin: 0 }).rain > 0.02;
const stormy = (seed: number, i: number) => weatherAt((i + 0.5) * SPELL, { seed, origin: 0 }).gloom > 0.95;
shower('visit 1, first shower', 1, 0);
// A shower far into a visit: the clock is large, so anything tied to it shows.
const late = [...Array(12).keys()].find((i) => i >= 4 && rains(1, i));
if (late !== undefined) shower(`visit 1, shower ${late + 1}`, 1, late);
// A storm (a shower hard enough to flash): the first seed that has one.
let storm: [number, number] | undefined;
for (let s = 2; s < 400 && !storm; s++) for (let i = 0; i < 4 && !storm; i++) if (stormy(s, i)) storm = [s, i];
if (storm) shower(`visit ${storm[0]}, storm`, storm[0], storm[1]);
// Hard switches between held weathers, at a large clock.
const H = 900;
windows.push({ name: 'held switches', sky: { seed: 1, held: [[H, 'clear'], [H + 1.5, 'drizzle'], [H + 3, 'rain'], [H + 4.5, 'storm'], [H + 6, 'clearing'], [H + 7.5, 'drizzle'], [H + 9, 'storm'], [H + 10.5, 'clear']] }, from: H, seconds: 12 });

const runs: (RainRun & { name: string })[] = [];
for (const w of windows) for (const fps of quick ? [60] : [30, 60, 120]) runs.push({ ...w, fps, plant });

const entry = `import '${join(site, 'client/lib/hero/engine.ts')}';
import { rainProbe } from '${join(site, 'client/lib/hero/probe.ts')}';
window.__run = (run) => rainProbe(run);`;

let bad = 0;
const f = (x: number) => x.toFixed(4);
await inChrome<RainRun & { name: string }, RainResult>('hero-rain-check', entry, runs, (run, r) => {
	const breach = r.up + r.aliased + r.back + r.lost;
	bad += breach;
	console.log(`${breach ? 'FAIL' : 'ok  '} ${run.name.padEnd(26)} ${String(run.fps).padStart(3)} fps  ${String(r.frames).padStart(5)} frames  ${String(r.compared).padStart(8)} steps  up ${r.up}  aliased ${r.aliased}  back ${r.back}  lost ${r.lost}  (largest step ${f(r.maxStep)} m, smallest gap ${f(r.minGap)} m)`);
	if (r.firstUp) console.log(`       first up: t ${f(r.firstUp.t)} slab ${r.firstUp.slab} column ${r.firstUp.column} drop ${r.firstUp.drop}: +${f(r.firstUp.dy)} m; worst +${f(r.worstUp!.dy)} m at t ${f(r.worstUp!.t)}`);
	if (r.firstAliased) console.log(`       first aliased: t ${f(r.firstAliased.t)}: step ${f(r.firstAliased.dy)} m in a gap of ${f(r.firstAliased.gap)} m`);
	if (r.firstLost) console.log(`       first lost: t ${f(r.firstLost.t)} slab ${r.firstLost.slab} column ${r.firstLost.column} drop ${r.firstLost.drop}`);
	if (r.firstBack) console.log(`       first back: t ${f(r.firstBack.t)}: since landing ${f(r.firstBack.da)} s`);
});
console.log(`hero-rain-check${plant ? ' --plant' : ''}: ${bad ? `${bad} breach(es)` : 'no drop ever went up'} over ${runs.length} runs (${Math.round((performance.now() - t0) / 1000)} s)`);
process.exit(bad ? 1 : 0);

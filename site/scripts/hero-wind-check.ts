/**
 * The proof that what the wind moves in the home page's picture moves smoothly: no shaking, no pops. Asks the
 * page's own shader (client/lib/hero/probe.ts `windProbe`, through `Engine.probe`) where each thing the wind moves is
 * at every frame (grass, flower stems and heads, ferns, the trees' leaves and the ivy's, falling leaves, every kind
 * of card the air carries, the hung wire), on the page's own picture (the wide frame, 3 device pixels to the art
 * pixel), and measures per thing, in art pixels:
 *   shake  the RMS of what is left once a 0.25 s moving mean is taken away: motion faster than about 4 a second;
 *   turns  how often a second it goes back by more than half an art pixel (a sway at 0.3 Hz turns 1.2 times, x and y);
 *   pops   frames whose second difference is more than 0.75 art pixel: a jump, or a start or stop with no easing.
 * It fails (exit 1) if a class's limit (LIMITS below) is passed; if a fallen leaf lying is more than HOVER over the
 * ground under it (flow.ts `groundHeight`, the true ground: a leaf lies among the grass's roots, never on its tips);
 * if the same second drawn at 30, 60 and 120 frames a second puts anything in a different place at the same
 * moment (more than FPS_PX art pixel); and if the ivy comes loose (IVY below): a leaf's stalk drawn off the twig,
 * creeping stem or strand that holds it, a hanging strand's stem in a solid it hangs over, a strand stretched or
 * shrunk, a strand not kept out of something it can reach, or the strands starting over mid-run.
 *
 *   bun scripts/hero-wind-check.ts             fair, a breezy visit, a storm: 20 s each at 60 fps (about a minute)
 *   bun scripts/hero-wind-check.ts --quick     8 s each
 *   bun scripts/hero-wind-check.ts --plant carry  puts one cause back (probe.ts WIND_PLANTS): must FAIL, at shifts
 *                                                0 to 4 unless --shift says (the page's layout alone met keepout's
 *                                                put-out too seldom to fail once seeds and lines rode over the drums)
 *                                                carry, rate, hover: shakes and a hovering leaf; keepout, eddy: seeds
 *                                                hopping round a post, swept round one; detach: leaves carried
 *                                                off their stems; free, drift, jolt: strands through solids, stretching,
 *                                                shaking (ivy.ts RopePlant)
 *   bun scripts/hero-wind-check.ts --src <dir> measures <dir>/client instead (a pinned copy: the before of a change)
 *   bun scripts/hero-wind-check.ts --json      the stats as JSON too (--out <file>: into a file, with --trace <class>
 *                                                the frames of a few of that class that popped)
 *   --runs fair,storm  --classes fern,grass  --seconds 20  --from 300   which runs, classes and stretch
 *   --shift 0,1,2,3,4                            each run at each of these cards' layout shifts (plants.ts buildCards:
 *                                                the wind lines, dust, seeds and butterflies laid elsewhere; 0, the
 *                                                page's, alone by default): smooth wherever they are, not by luck
 *   --try 'find=>replace'                        an edit to the probe's copy of the shader (repeatable): take a
 *                                                suspected cause out and watch the numbers move
 *
 * Needs Google Chrome with WebGPU (the Mac).
 */
import { join } from 'node:path';
import type { WindClass, WindResult, WindRun } from '../client/lib/hero/probe';
import { clientDir, inChrome } from './hero-chrome';

const arg = (name: string) => {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
};
const src = clientDir();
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
const shifts = (arg('shift') ?? (plant ? '0,1,2,3,4' : '0')).split(',').map(Number);
if (shifts.some((k) => !Number.isInteger(k) || k < 0)) throw new Error(`--shift: whole numbers from 0, comma-separated (got ${arg('shift')})`);

/**
 * Per class: the most shake (art px, worst thing), turns a second (95th percentile thing) and pops a second (all
 * things) allowed: about half again what each did at its worst over the three runs on 2026-12-05. Everything rooted
 * pops under 0.07 a second (it was up to 0.7: a fern in a storm); the carried cards still pop (a torn leaf about 8 a
 * second, from 13), so theirs only keep them from getting worse. The fire's embers and smoke are the fire's, and
 * have none here.
 */
const LIMITS: Partial<Record<WindClass, { shake: number; turns: number; pops: number }>> = {
	grass: { shake: 1.6, turns: 5, pops: 0.15 },
	stem: { shake: 1.1, turns: 5, pops: 0.15 },
	flower: { shake: 1.2, turns: 5, pops: 0.15 },
	fern: { shake: 2.5, turns: 5, pops: 0.15 },
	crown: { shake: 1, turns: 5, pops: 0.15 },
	ivy: { shake: 1.3, turns: 5, pops: 0.15 },
	// (The ivy's hanging strands, leaves and stem: ivy.ts swings them.)
	strand: { shake: 1.3, turns: 5, pops: 0.15 },
	stalk: { shake: 1.3, turns: 5, pops: 0.15 },
	falling: { shake: 7, turns: 2.5, pops: 0.15 },
	wire: { shake: 0.1, turns: 2, pops: 0.05 },
	'torn leaf': { shake: 15, turns: 45, pops: 12 },
	seed: { shake: 6.5, turns: 12, pops: 3.2 },
	'wind line': { shake: 1.5, turns: 3.2, pops: 1 },
	mote: { shake: 3.5, turns: 5.5, pops: 0.75 },
	dust: { shake: 0.8, turns: 2.1, pops: 0.1 },
	butterfly: { shake: 1.3, turns: 3.5, pops: 0.5 },
	petal: { shake: 2.5, turns: 0.8, pops: 0.15 },
};
/**
 * The ivy held: a leaf's stalk foot at most PETIOLE from what holds it (metres: it is drawn exactly there, this is
 * float slack); a strand's stem at least STEM clear of every solid it can reach (its own half-thickness: it may lie
 * on one, never in it); its length within DRIFT of what it is.
 */
const IVY = { petiole: 0.001, stem: 0.01, drift: 0.02 };
/** The most a fallen leaf lying may be over the ground (metres): its own thickness and a blade's root. */
const HOVER = 0.04;
/** The most two frame rates may disagree on where a thing is at the same moment (art px). */
const FPS_PX = 0.05;

const skies: WindRun[] = ([
	{ name: 'fair', sky: { seed: 1, held: [[0, 'clear']] }, from, seconds, fps: 60, plant },
	{ name: 'breezy', sky: { seed: 3 }, from: from + 40, seconds, fps: 60, plant },
	{ name: 'storm', sky: { seed: 1, held: [[0, 'storm']] }, from, seconds, fps: 60, plant },
] as WindRun[]).filter((r) => !only || only.includes(r.name ?? '')).map((r) => ({ ...r, tries, ...(classes ? { classes } : {}), ...(arg('trace') ? { trace: arg('trace') as WindClass } : {}) }));
// (Each sky at each shift: "fair" at the page's layout, "fair+2" at shift 2.)
const runs: WindRun[] = shifts.flatMap((shift) => skies.map((r) => ({ ...r, shift, name: shift ? `${r.name}+${shift}` : r.name })));
// The frame rates: one second of the storm at 30, 60 and 120 frames a second, each thing compared at every 30th of a second.
const rates = only || plant ? [] : [30, 60, 120];
const fpsRuns: WindRun[] = rates.map((fps) => ({ name: `fps${fps}`, sky: { seed: 1, held: [[0, 'storm']] }, from: from + 3, seconds: 1, fps, per: 40, raw: true, tries }));
const raws: Record<number, number[][]> = {};
const entry = `import '${join(src, 'lib/hero/engine.ts')}';
import { windProbe } from '${join(src, 'lib/hero/probe.ts')}';
window.__run = (run) => windProbe(run);`;

let bad = 0;
const all: Record<string, WindResult> = {};
const pad = (s: string | number, n: number) => String(s).padStart(n);
await inChrome<WindRun, WindResult>('hero-wind-check', entry, [...runs, ...fpsRuns], (run, r) => {
	if (run.raw) {
		raws[run.fps] = r.raw!;
		return;
	}
	all[run.name ?? ''] = r;
	// (A --src client from before the strands has no ivy measures: said, not failed.)
	const v = r.ivy;
	const loose = v
		? [
				v.petiole > IVY.petiole && `a leaf's stalk ${(v.petiole * 100).toFixed(1)} cm off what holds it (a ${v.petioleAt?.join(' at ')})`,
				v.deepest < IVY.stem && `a strand's stem ${(v.deepest * 100).toFixed(1)} cm from a solid (at ${v.deepestAt?.join(',')}; at least ${IVY.stem * 100} cm)`,
				v.drift > IVY.drift && `a strand ${(v.drift * 100).toFixed(1)}% off its length (at most ${IVY.drift * 100}%)`,
				v.missed > 0 && `${v.missed} solids a strand can reach that it is not kept out of`,
				v.starts > 0 && `the strands started over ${v.starts} times mid-run`,
			].filter(Boolean)
		: [];
	if (loose.length) bad++;
	if (!v) console.log("  -- ivy held: not measured (this client's probe has no strands)");
	else console.log(`${loose.length ? 'FAIL' : 'ok  '} ivy held: ${loose.length ? loose.join('; ') : `stalks within ${(v.petiole * 1000).toFixed(2)} mm of their stems; ${v.strands} strands at least ${(v.deepest * 100).toFixed(1)} cm clear of solids, within ${(v.drift * 100).toFixed(2)}% of their length, no restart`}`);
	const high = r.lying && r.hover! > HOVER;
	if (high) bad++;
	const lie = r.lying ? `${high ? 'FAIL' : 'ok  '} lying leaves: ${r.lying} frames, the highest ${(r.hover! * 100).toFixed(1)} cm over the ground (at ${r.hoverAt!.join(',')}; at most ${HOVER * 100} cm)` : 'no fallen leaf lay in sight';
	if (brief) {
		console.log(`${run.name}: ${Object.entries(r.stats).map(([c, s]) => `${c} ${s.shake[2].toFixed(2)}/${s.turns[1].toFixed(1)}/${s.popRate.toFixed(2)}`).join('  ')}`);
		console.log(`  ${lie}`);
		for (const [c, s] of Object.entries(r.stats)) {
			const lim = LIMITS[c as WindClass];
			if (lim && (s.shake[2] > lim.shake || s.turns[1] > lim.turns || s.popRate > lim.pops)) bad++;
		}
		return;
	}
	console.log(`  ${lie}`);
	console.log(`${run.name} (${r.frames} frames at ${r.fps} fps)      things  seen s  speed   shake p50/p95/max    turns/s p50/p95/max   pops (per s)`);
	for (const [c, s] of Object.entries(r.stats)) {
		const lim = LIMITS[c as WindClass];
		const over = lim && (s.shake[2] > lim.shake || s.turns[1] > lim.turns || s.popRate > lim.pops);
		if (over) bad++;
		console.log(`${over ? 'FAIL' : 'ok  '} ${c.padEnd(12)} ${pad(s.things, 6)} ${pad(s.seen, 7)} ${pad(s.speed.toFixed(1), 6)}   ${s.shake.map((v) => v.toFixed(3)).join(' / ').padStart(20)}   ${s.turns.map((v) => v.toFixed(2)).join(' / ').padStart(18)}   ${s.pops} (${s.popRate})${s.firstPop ? `  first t ${s.firstPop.t.toFixed(3)} #${s.firstPop.index} d2 ${s.firstPop.d2} at ${s.firstPop.at.join(',')}` : ''}`);
	}
});
if (rates.length) {
	const got = raws;
	let worst = 0;
	for (const fps of [60, 120]) {
		const k = fps / 30;
		for (let t = 0; t < got[30].length; t++)
			for (let f = 0; f <= 30; f++) worst = Math.max(worst, Math.hypot(got[30][t][f * 2] - got[fps][t][f * k * 2], got[30][t][f * 2 + 1] - got[fps][t][f * k * 2 + 1]));
	}
	const off = worst > FPS_PX;
	if (off) bad++;
	console.log(`${off ? 'FAIL' : 'ok  '} frame rates: at 30, 60 and 120 fps the same moment puts each of ${got[30].length} things within ${worst.toFixed(3)} art px (at most ${FPS_PX})`);
}
if (json) console.log(JSON.stringify(all));
if (arg("out")) await Bun.write(arg("out")!, JSON.stringify(all));
console.log(`hero-wind-check${plant ? ` --plant ${plant}` : ''}: ${bad ? `${bad} classes over their limits` : 'everything the wind moves moved smoothly'} over ${runs.length} runs${shifts.length > 1 || shifts[0] ? ` (shifts ${shifts.join(', ')})` : ''} (${Math.round((performance.now() - t0) / 1000)} s)`);
process.exit(bad ? 1 : 0);

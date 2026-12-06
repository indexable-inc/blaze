/**
 * The proof that the home page's lightning stays inside the photosensitive limit (WCAG 2.3.1, three flashes): a storm
 * minute of the picture drawn frame by frame at 60 frames a second as the page draws it (client/lib/hero/mount.ts
 * `burst`), and the relative luminance of the whole frame and of every 341 x 256 box (the limit's area at 1024 x 768,
 * on a grid of half steps) followed through it. A transition is a change of 0.1 or more of relative luminance (from
 * the last turn, the darker side under 0.8); a flash is a pair of them. It fails (exit 1) if any one second of any box
 * holds more than three flashes, and prints the worst second; it also says the most a stroke gave.
 *
 * The minute is the one round the nearest stroke that, uncapped, would show the most return strokes (sky.ts
 * `strokesOf`), in the held storm's first 2000 s: the worst a storm gives. Seed 1. A second run, six seconds round the
 * brightest double fizz of the splice by night in the same 2000 s (sky.ts `fizzesAt`: its blue burst, light and
 * sparks above white), holds it to the same limit; it is in every mode but the plant.
 *
 *   bun scripts/hero-flash-check.ts            the minute, then the same under reduced motion (no flash at all)
 *   bun scripts/hero-flash-check.ts --quick    twenty seconds round that stroke
 *   bun scripts/hero-flash-check.ts --plant    the safety cap off (sky.ts FLASH_CAP: every return stroke a real flash
 *                                              has, up to five): must FAIL
 *   [--json]                                   the counts as JSON
 *   [--trace]                                  the whole frame's and the worst box's relative luminance through the stroke
 *
 * Needs Google Chrome with WebGPU (the Mac).
 */
import { join } from 'node:path';
import { DAY, FLASH_CAP, type Fizz, type Strike, fizzesAt, hour, strikesAt } from '../client/lib/hero/sky';
import { inChrome } from './hero-chrome';

const site = join(import.meta.dir, '..');
const plant = process.argv.includes('--plant');
const quick = process.argv.includes('--quick');
const json = process.argv.includes('--json');
const t0 = performance.now();

const SEED = 1;
const FPS = 60;
const W = 1024;
const H = 576;
/** The limit's own numbers. */
const STEP = 0.1;
const DARK = 0.8;
const MOST = 3;

// The worst stroke: near, with the most return strokes it would have uncapped.
const cap = { ...FLASH_CAP };
Object.assign(FLASH_CAP, { perSecond: Number.POSITIVE_INFINITY, mostly: Number.POSITIVE_INFINITY });
const seen = new Map<number, Strike>();
for (let t = 0; t < 2000; t += 4) for (const s of strikesAt(t, { seed: SEED, origin: 0, force: 'storm' })) seen.set(s.at, s);
Object.assign(FLASH_CAP, cap);
const worst = [...seen.values()].filter((s) => s.distance < 1200 && s.at > 12).sort((a, b) => b.strokes.length - a.strokes.length || a.distance - b.distance)[0];
if (!worst) throw new Error('hero-flash-check: no near stroke in the first 2000 s of the held storm (seed 1)');
const seconds = quick ? 20 : 60;
const from = Math.max(0, worst.at - (quick ? 8 : 25));
// The brightest double fizz by night (its blue light on the dark the most it can move a box).
const fizzes = new Map<number, Fizz>();
for (let t = 0; t < 2000; t += 2) for (const f of fizzesAt(t, { seed: SEED, origin: 0, force: 'storm' })) fizzes.set(f.at, f);
const fizz = [...fizzes.values()].filter((f) => f.pops.length > 1 && f.at > 12 && hour(f.at % DAY).night > 0.8).sort((a, b) => b.k - a.k)[0];
if (!fizz) throw new Error('hero-flash-check: no double fizz by night in the first 2000 s of the held storm (seed 1)');

// The boxes: 341 x 256 at 1024 x 768 is a third of the width and a third of the height; on this 1024 x 576 picture
// a third of the width and 256 / 576 of the height, set on a grid of half steps, and the whole frame.
const parts: Record<string, [number, number, number, number]> = { all: [0, 0, 1, 1] };
const bw = 341 / W;
const bh = 256 / H;
for (let x = 0; x + bw <= 1.0001; x += bw / 2) for (let y = 0; y + bh <= 1.0001; y += bh / 2) parts[`box ${x.toFixed(2)},${y.toFixed(2)}`] = [x, y, Math.min(1, x + bw), Math.min(1, y + bh)];
if (Object.keys(parts).length < 10) throw new Error('hero-flash-check: too few boxes');

type Run = { name: string; calm: boolean; plant: boolean; from: number; seconds: number };
const runs: Run[] = [{ name: plant ? 'storm, cap off (plant)' : 'storm', calm: false, plant, from, seconds }];
if (!quick && !plant) runs.push({ name: 'storm, reduced motion', calm: true, plant: false, from, seconds });
if (!plant) runs.push({ name: 'storm, the splice fizzing', calm: false, plant: false, from: fizz.at - 3, seconds: 6 });

type Got = string | { parts: Record<string, { rel?: number[] }> };
const entry = `import { burst } from '${join(site, 'client/lib/hero/mount.ts')}';
window.__run = async (o) => {
	const canvas = document.createElement('canvas');
	document.body.append(canvas);
	const got = await burst(canvas, o);
	canvas.remove();
	return typeof got === 'string' ? got : { parts: Object.fromEntries(Object.entries(got.parts).map(([k, v]) => [k, { rel: v.rel }])) };
};`;

/** The transitions in a series of relative luminance: when it has moved STEP or more from its last turn, the darker side under DARK. */
function transitions(L: number[]): number[] {
	const out: number[] = [];
	let lo = L[0];
	let hi = L[0];
	let dir = 0;
	for (let i = 1; i < L.length; i++) {
		const v = L[i];
		lo = Math.min(lo, v);
		hi = Math.max(hi, v);
		if (dir <= 0 && v - lo >= STEP && lo < DARK) {
			out.push(i);
			dir = 1;
			hi = v;
			lo = v;
		} else if (dir >= 0 && hi - v >= STEP && v < DARK) {
			out.push(i);
			dir = -1;
			lo = v;
			hi = v;
		}
	}
	return out;
}
/** The most transitions any one second holds, and where. */
function busiest(tr: number[]): { n: number; at: number } {
	let best = { n: 0, at: 0 };
	for (let a = 0, b = 0; b < tr.length; b++) {
		while (tr[b] - tr[a] >= FPS) a++;
		if (b - a + 1 > best.n) best = { n: b - a + 1, at: tr[a] };
	}
	return best;
}

const report: { run: string; from: number; seconds: number; flashesWorstSecond: number; transitionsWorstSecond: number; worstBox: string; worstAt: number; wholeFrame: number; boxes: number; failed: boolean }[] = [];
await inChrome<object, Got>(
	'hero-flash-check',
	entry,
	runs.map((r) => ({ phone: false, width: W, height: H, from: r.from, n: r.seconds * FPS + 1, fps: FPS, parts, weather: 'storm', seed: SEED, calm: r.calm, plant: r.plant, rel: true })),
	(arg, got) => {
		const run = runs[report.length];
		if (typeof got === 'string') throw new Error(`hero-flash-check: ${run.name}: ${got}`);
		let worstBox = 'all';
		let w = { n: 0, at: 0 };
		let whole = 0;
		for (const [k, v] of Object.entries(got.parts)) {
			if (!v.rel) throw new Error(`hero-flash-check: no relative luminance for ${k}`);
			const b = busiest(transitions(v.rel));
			if (k === 'all') whole = b.n;
			if (b.n > w.n) {
				w = b;
				worstBox = k;
			}
		}
		if (process.argv.includes('--trace')) {
			const i0 = Math.round(((run.name.includes('fizz') ? fizz.at : worst.at) - run.from) * FPS) - 2;
			for (const k of ['all', worstBox]) console.log(`trace ${run.name} ${k}: ${got.parts[k].rel!.slice(i0, i0 + 36).map((v) => v.toFixed(3)).join(' ')}`);
		}
		const flashes = w.n / 2;
		const failed = run.calm ? w.n > 0 : flashes > MOST;
		report.push({ run: run.name, from: run.from, seconds: run.seconds, flashesWorstSecond: flashes, transitionsWorstSecond: w.n, worstBox, worstAt: +(run.from + (w.at + 1) / FPS).toFixed(2), wholeFrame: whole / 2, boxes: Object.keys(got.parts).length, failed });
		void arg;
	},
	1_800_000,
);

const failed = report.some((r) => r.failed);
if (json) console.log(JSON.stringify({ worstStroke: { at: worst.at, distance: Math.round(worst.distance), strokesUncapped: worst.strokes.length }, fizz: { at: fizz.at, k: fizz.k, pops: fizz.pops }, report }, null, 1));
else {
	console.log(`hero-flash-check: stroke at ${worst.at.toFixed(2)} s, ${Math.round(worst.distance)} m (${worst.strokes.length} return strokes uncapped); ${from.toFixed(1)}..${(from + seconds).toFixed(1)} s at ${FPS} fps, ${report[0]?.boxes ?? 0} boxes`);
	console.log(`hero-flash-check: the splice's brightest double fizz by night at ${fizz.at.toFixed(2)} s (k ${fizz.k.toFixed(2)}), ${(fizz.at - 3).toFixed(1)}..${(fizz.at + 3).toFixed(1)} s`);
	for (const r of report) console.log(`  ${r.failed ? 'FAIL' : 'ok  '} ${r.run}: worst second ${r.flashesWorstSecond} flashes (${r.transitionsWorstSecond} transitions) in ${r.worstBox} at ${r.worstAt} s; whole frame ${r.wholeFrame}; limit ${r.run.includes('reduced') ? 0 : MOST}`);
	console.log(`hero-flash-check: ${failed ? 'FAILED' : 'passed'} (${((performance.now() - t0) / 1000).toFixed(0)} s)`);
}
process.exit(failed ? 1 : 0);

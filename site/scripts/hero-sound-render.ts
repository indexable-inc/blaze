/**
 * Renders the home page scene's sound offline and prints its levels: one command instead of listening through the
 * page after a change to client/lib/hero/sound.ts or ear.ts.
 *
 *   bun scripts/hero-sound-render.ts [--out <dir>] [--seed 7] [--storm-seeds 3,11] [--seconds 72] [--json]
 *
 * It bundles scripts/hero-sound-sim.ts (a simulated minute of the scene: the story's poses, the fire story, a walk,
 * the birds, the pointer in the grass, one whole day; read its header), opens headless Google Chrome and renders it
 * into an OfflineAudioContext at 48 kHz through the real ear and sound: once with everything (`mix`), then each
 * family alone (`wind`, `fire`, `machine`, `life`, `wild`, `weather`), then the storm, the storm without its strokes
 * and a shower for `--seed` and each of `--storm-seeds`. Each goes to <out>/<name>.wav (default $TMPDIR/hero-sound/;
 * the storm renders of the other seeds as <name>-<seed>.wav).
 *
 * Prints per render: integrated loudness (BS.1770, gated), the loudest 400 ms and 3 s, the sample peak, DC, the
 * first 50 ms (its level and largest sample jump: a click at the gesture's start shows here), the largest jump
 * anywhere, NaNs, and which cues the ear heard. Then the checks on the mix, each PASS or FAIL; exits 1 if one fails:
 * integrated -30 to -26 LUFS; peak under -6 dBFS; no NaN; DC under -60 dBFS; the start silent (first 50 ms under
 * -60 dBFS RMS); every cue kind the minute stages heard at least once; the storm's margins over the shower (`BEDS`,
 * `THUNDER`, `STORM`), each at its worst over the storm seeds, and the storm's peak.
 */
import { mkdir, mkdtemp, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { chromium } from 'playwright-core';
import type { Family } from '../client/lib/hero/sound';
import type { Scene, SimOut } from './hero-sound-sim';
import { type Levels, measure, wav16 } from './loudness';

const CHROME = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
const SITE = join(import.meta.dir, '..');

function arg(name: string): string | undefined {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
}
const out = arg('out') ?? join(process.env.TMPDIR ?? '/tmp', 'hero-sound');
const seed = Number(arg('seed') ?? 7);
const seconds = Number(arg('seconds') ?? 72);
const asJson = process.argv.includes('--json');

const dir = await mkdtemp(join(tmpdir(), 'hero-sound-'));
const entry = join(dir, 'entry.ts');
await writeFile(entry, `import { renderHero } from ${JSON.stringify(join(SITE, 'scripts/hero-sound-sim.ts'))};\nObject.assign(globalThis, { heroSim: { renderHero } });\n`);
const built = await Bun.build({ entrypoints: [entry], format: 'iife', target: 'browser' });
if (!built.success) throw new Error(`bundling hero-sound-sim.ts: ${built.logs.join('\n')}`);
const bundle = await built.outputs[0]!.text();

const RENDERS: [string, Family[] | null, Scene][] = [
	['mix', null, 'day'],
	['wind', ['wind'], 'day'],
	['fire', ['fire'], 'day'],
	['machine', ['machine'], 'day'],
	['life', ['life'], 'day'],
	['wild', ['wild'], 'day'],
	['weather', ['weather'], 'day'],
	// A storm cell (strokes far, nearer, near, going away), the storm without its strokes (its beds alone), and the same
	// minute as a plain shower, to compare. These three are rendered for every seed of `--storm-seeds`.
	['storm', null, 'storm'],
	['storm-still', null, 'storm-still'],
	['shower', null, 'rain'],
];
/**
 * The storm's margins over the shower, each checked at its worst over the storm seeds (each seed draws the thunder's
 * rolls, the drops and the rest differently): its beds (rain and wind, `storm-still`) a fixed BEDS dB over the shower's
 * within BEDS_SLACK, set by the weather alone; its thunder (`storm` over `storm-still`: the rolls, cracks, the cell's
 * gusts, the rain's hush and the sky opening after a near crack, sky.ts `pourOf`) at most THUNDER dB, thunder's own
 * allowance; the whole storm at most STORM dB over the shower. A change to thunder that needs more room changes THUNDER
 * here, said in its commit. (1.5 and 3 before the sky opened: the rain's beds swelling up to 2 LU for a few seconds
 * after each near crack add about 0.5 dB over the minute, measured 1.66-1.74 and 3.21-3.29 over the seeds.)
 */
const BEDS = 1.5;
const BEDS_SLACK = 0.5;
const THUNDER = 1.9;
const STORM = 3.4;
const stormSeeds = [...new Set([seed, ...(arg('storm-seeds') ?? '3,11').split(',').map(Number)])];
/** Every cue the simulated minute stages, which the ear must hear. */
const STAGED = ['press', 'poke-fox', 'spark', 'ignite', 'lamp', 'puff', 'gauge', 'relay', 'key', 'step-stone', 'paw-stone', 'chirp', 'sniff', 'shake', 'yawn', 'breath', 'lid', 'takeoff', 'land'];

const unpack = (s: string) => {
	const b = Buffer.from(s, 'base64');
	return Float32Array.from(new Float32Array(b.buffer, b.byteOffset, b.byteLength / 4));
};

await mkdir(out, { recursive: true });
const browser = await chromium.launch({ executablePath: CHROME, headless: true });
const results: { name: string; seed: number; scene: Scene; file: string; m: Levels; cues: Record<string, number> }[] = [];
/** Every render: the minute and its families for `--seed`, then the storm's three for each other storm seed. */
const jobs: [string, Family[] | null, Scene, number][] = [
	...RENDERS.map(([name, only, scene]): [string, Family[] | null, Scene, number] => [name, only, scene, seed]),
	...stormSeeds
		.filter((x) => x !== seed)
		.flatMap((x) => RENDERS.filter(([, , scene]) => scene !== 'day').map(([name, only, scene]): [string, Family[] | null, Scene, number] => [`${name}-${x}`, only, scene, x])),
];
try {
	const page = await browser.newPage();
	const errors: string[] = [];
	page.on('pageerror', (e) => errors.push(e.stack ?? e.message));
	await page.goto('about:blank');
	await page.addScriptTag({ content: bundle });
	if (errors.length) throw new Error(`the bundle threw on load: ${errors.join('; ')}`);
	for (const [name, only, scene, seed] of jobs) {
		const o = await page.evaluate(
			(a) => (globalThis as unknown as { heroSim: { renderHero(x: typeof a): Promise<SimOut> } }).heroSim.renderHero(a),
			{ only, seed, seconds, scene },
		);
		if (errors.length) throw new Error(`the page threw rendering ${name}: ${errors.join('; ')}`);
		const L = unpack(o.L);
		const R = unpack(o.R);
		const file = join(out, `${name}.wav`);
		await Bun.write(file, wav16(L, R));
		results.push({ name, seed, scene, file, m: measure(L, R), cues: o.cues });
	}
} finally {
	await browser.close();
}

const mix = results[0]!;
/** Each storm seed's margins (dB): the beds over the shower, the thunder over the beds, the storm over the shower; and the storm's peak. */
const margins = stormSeeds.map((x) => {
	const of = (scene: Scene) => results.find((r) => r.seed === x && r.scene === scene)!.m;
	const [storm, still, shower] = [of('storm'), of('storm-still'), of('rain')];
	return { seed: x, beds: still.lufsI - shower.lufsI, thunder: storm.lufsI - still.lufsI, storm: storm.lufsI - shower.lufsI, peak: storm.peakDb };
});
/** The worst seed by `k`, and every seed's value. */
const worst = (k: 'beds' | 'thunder' | 'storm' | 'peak', far: (a: number) => number = (a) => a) => {
	const w = margins.reduce((a, b) => (far(b[k]) > far(a[k]) ? b : a));
	return { v: w[k], all: margins.map((m) => `${m[k].toFixed(2)} at seed ${m.seed}`).join(', ') };
};
const beds = worst('beds', (a) => Math.abs(a - BEDS));
const thunder = worst('thunder');
const whole = worst('storm');
const peak = worst('peak');
const missing = STAGED.filter((k) => !mix.cues[k]);
const checks: [string, boolean][] = [
	[`integrated -30 to -26 LUFS (${mix.m.lufsI.toFixed(1)})`, mix.m.lufsI >= -30 && mix.m.lufsI <= -26],
	[`peak under -6 dBFS (${mix.m.peakDb.toFixed(1)})`, mix.m.peakDb < -6],
	['no NaN', results.every((r) => r.m.nan === 0)],
	[`DC under -60 dBFS (${mix.m.dcDb.toFixed(1)})`, results.every((r) => r.m.dcDb < -60)],
	[`the start silent: first 50 ms under -60 dBFS RMS (${mix.m.startRmsDb.toFixed(1)}), no jump over -60 (${mix.m.startJumpDb.toFixed(1)})`, mix.m.startRmsDb < -60 && mix.m.startJumpDb < -60],
	[`the storm's beds ${BEDS} dB over the shower's, within ${BEDS_SLACK}, every seed (${beds.all})`, Math.abs(beds.v - BEDS) <= BEDS_SLACK],
	[`the storm's thunder at most ${THUNDER} dB over its beds, every seed (${thunder.all})`, thunder.v <= THUNDER],
	[`the storm at most ${STORM} dB over the shower, every seed (${whole.all})`, whole.v <= STORM],
	[`the storm's peak under -6 dBFS, every seed (${peak.all})`, peak.v < -6],
	[`every staged cue heard${missing.length ? ` (missing: ${missing.join(', ')})` : ''}`, missing.length === 0],
];

if (asJson) console.log(JSON.stringify({ results, margins, checks }));
else {
	console.log(`hero sound: ${seconds} s simulated, seed ${seed} (storm seeds ${stormSeeds.join(', ')}), into ${out}`);
	console.log('render        LUFS-I  mom max  3s max  peak dBFS  DC dBFS  start rms/jump  max jump  NaN  file');
	for (const { name, file, m } of results) {
		console.log(
			`${name.padEnd(13)}${m.lufsI.toFixed(1).padStart(7)} ${m.momMax.toFixed(1).padStart(8)} ${m.shortMax.toFixed(1).padStart(7)} ${m.peakDb.toFixed(1).padStart(10)} ${m.dcDb.toFixed(0).padStart(8)} ${`${m.startRmsDb.toFixed(0)}/${m.startJumpDb.toFixed(0)}`.padStart(15)} ${m.jumpDb.toFixed(1).padStart(9)} ${String(m.nan).padStart(4)}  ${file}`,
		);
	}
	console.log(`cues heard: ${Object.entries(mix.cues).map(([k, n]) => `${k} ${n}`).join(', ')}`);
	console.log(`mix momentary every 0.5 s (LUFS): ${mix.m.momentary.map((x) => x.toFixed(0)).join(' ')}`);
	for (const [c, ok] of checks) console.log(`${ok ? 'PASS' : 'FAIL'}  ${c}`);
}
if (checks.some(([, ok]) => !ok)) process.exit(1);

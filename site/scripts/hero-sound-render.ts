/**
 * Renders the home page scene's sound offline and prints its levels: one command instead of listening through the
 * page after a change to client/lib/hero/sound.ts or ear.ts.
 *
 *   bun scripts/hero-sound-render.ts [--out <dir>] [--seed 7] [--seconds 72] [--json]
 *
 * It bundles scripts/hero-sound-sim.ts (a simulated minute of the scene: the story's poses, the fire story, a walk,
 * the birds, the pointer in the grass, one whole day; read its header), opens headless Google Chrome and renders it
 * into an OfflineAudioContext at 48 kHz through the real ear and sound: once with everything (`mix`), then each
 * family alone (`wind`, `fire`, `machine`, `life`, `wild`, `weather`). Each goes to <out>/<name>.wav (default
 * $TMPDIR/hero-sound/).
 *
 * Prints per render: integrated loudness (BS.1770, gated), the loudest 400 ms and 3 s, the sample peak, DC, the
 * first 50 ms (its level and largest sample jump: a click at the gesture's start shows here), the largest jump
 * anywhere, NaNs, and which cues the ear heard. Then the checks on the mix, each PASS or FAIL; exits 1 if one fails:
 * integrated -30 to -26 LUFS; peak under -6 dBFS; no NaN; DC under -60 dBFS; the start silent (first 50 ms under
 * -60 dBFS RMS); every cue kind the minute stages heard at least once.
 */
import { mkdir, mkdtemp, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { chromium } from 'playwright-core';
import type { Family } from '../client/lib/hero/sound';
import type { SimOut } from './hero-sound-sim';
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

type Scene = 'day' | 'storm' | 'rain';
const RENDERS: [string, Family[] | null, Scene][] = [
	['mix', null, 'day'],
	['wind', ['wind'], 'day'],
	['fire', ['fire'], 'day'],
	['machine', ['machine'], 'day'],
	['life', ['life'], 'day'],
	['wild', ['wild'], 'day'],
	['weather', ['weather'], 'day'],
	// A storm cell (strokes far, nearer, near, going away) and the same minute as a plain shower, to compare.
	['storm', null, 'storm'],
	['shower', null, 'rain'],
];
/** Every cue the simulated minute stages, which the ear must hear. */
const STAGED = ['press', 'poke-fox', 'spark', 'ignite', 'lamp', 'puff', 'gauge', 'relay', 'key', 'step-stone', 'paw', 'yawn', 'lid', 'takeoff', 'land'];

const unpack = (s: string) => {
	const b = Buffer.from(s, 'base64');
	return Float32Array.from(new Float32Array(b.buffer, b.byteOffset, b.byteLength / 4));
};

await mkdir(out, { recursive: true });
const browser = await chromium.launch({ executablePath: CHROME, headless: true });
const results: { name: string; file: string; m: Levels; cues: Record<string, number> }[] = [];
try {
	const page = await browser.newPage();
	const errors: string[] = [];
	page.on('pageerror', (e) => errors.push(e.stack ?? e.message));
	await page.goto('about:blank');
	await page.addScriptTag({ content: bundle });
	if (errors.length) throw new Error(`the bundle threw on load: ${errors.join('; ')}`);
	for (const [name, only, scene] of RENDERS) {
		const o = await page.evaluate(
			(a) => (globalThis as unknown as { heroSim: { renderHero(x: typeof a): Promise<SimOut> } }).heroSim.renderHero(a),
			{ only, seed, seconds, scene },
		);
		if (errors.length) throw new Error(`the page threw rendering ${name}: ${errors.join('; ')}`);
		const L = unpack(o.L);
		const R = unpack(o.R);
		const file = join(out, `${name}.wav`);
		await Bun.write(file, wav16(L, R));
		results.push({ name, file, m: measure(L, R), cues: o.cues });
	}
} finally {
	await browser.close();
}

const mix = results[0]!;
const storm = results.find((x) => x.name === 'storm')!;
const shower = results.find((x) => x.name === 'shower')!;
const missing = STAGED.filter((k) => !mix.cues[k]);
const checks: [string, boolean][] = [
	[`integrated -30 to -26 LUFS (${mix.m.lufsI.toFixed(1)})`, mix.m.lufsI >= -30 && mix.m.lufsI <= -26],
	[`peak under -6 dBFS (${mix.m.peakDb.toFixed(1)})`, mix.m.peakDb < -6],
	['no NaN', results.every((r) => r.m.nan === 0)],
	[`DC under -60 dBFS (${mix.m.dcDb.toFixed(1)})`, results.every((r) => r.m.dcDb < -60)],
	[`the start silent: first 50 ms under -60 dBFS RMS (${mix.m.startRmsDb.toFixed(1)}), no jump over -60 (${mix.m.startJumpDb.toFixed(1)})`, mix.m.startRmsDb < -60 && mix.m.startJumpDb < -60],
	[`the storm minute at most 3 dB over the shower (${(storm.m.lufsI - shower.m.lufsI).toFixed(1)} dB)`, storm.m.lufsI - shower.m.lufsI <= 3],
	[`the storm's peak under -6 dBFS (${storm.m.peakDb.toFixed(1)})`, storm.m.peakDb < -6],
	[`every staged cue heard${missing.length ? ` (missing: ${missing.join(', ')})` : ''}`, missing.length === 0],
];

if (asJson) console.log(JSON.stringify({ results, checks }));
else {
	console.log(`hero sound: ${seconds} s simulated, seed ${seed}, into ${out}`);
	console.log('render    LUFS-I  mom max  3s max  peak dBFS  DC dBFS  start rms/jump  max jump  NaN  file');
	for (const { name, file, m } of results) {
		console.log(
			`${name.padEnd(9)}${m.lufsI.toFixed(1).padStart(7)} ${m.momMax.toFixed(1).padStart(8)} ${m.shortMax.toFixed(1).padStart(7)} ${m.peakDb.toFixed(1).padStart(10)} ${m.dcDb.toFixed(0).padStart(8)} ${`${m.startRmsDb.toFixed(0)}/${m.startJumpDb.toFixed(0)}`.padStart(15)} ${m.jumpDb.toFixed(1).padStart(9)} ${String(m.nan).padStart(4)}  ${file}`,
		);
	}
	console.log(`cues heard: ${Object.entries(mix.cues).map(([k, n]) => `${k} ${n}`).join(', ')}`);
	console.log(`mix momentary every 0.5 s (LUFS): ${mix.m.momentary.map((x) => x.toFixed(0)).join(' ')}`);
	for (const [c, ok] of checks) console.log(`${ok ? 'PASS' : 'FAIL'}  ${c}`);
}
if (checks.some(([, ok]) => !ok)) process.exit(1);

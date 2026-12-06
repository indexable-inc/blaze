/**
 * Renders the fox's sounds (client/lib/hero/sound.ts: its voice, its breath asleep, its coat, its paws) offline
 * through the scene's own master, and sets their level beside the scene's.
 *
 *   bun scripts/hero-fox-sound-render.ts [--out <dir>] [--seed 7] [--json]
 *
 * Bundles scripts/hero-fox-sound-sim.ts and opens headless Google Chrome (as scripts/hero-sound-render.ts does), then
 * renders into an OfflineAudioContext at 48 kHz:
 * - one WAV per sound alone (`SOLOS`), each a few of it in a row (every one made afresh, so no two alike), the fox
 *   where the page's clock starts it;
 * - `scene.wav`: two minutes of the real simulation heard through the real ear (hero-fox-sound-sim.ts `SCENE`: the fox
 *   sniffs, looks, naps and breathes asleep, wakes and shakes, yawns, shakes off the rain, is pressed), everything in it;
 * - `scene-fox.wav`: the same two minutes, the fox alone.
 * Prints each solo's loudest 400 ms and peak against the scene's integrated loudness, and each of the fox's moments in
 * the scene with its loudest 400 ms alone and the scene's at that time. Checks: no NaN, every peak under -6 dBFS, the
 * fox's loudest 400 ms in the scene under the scene's integrated loudness, every solo's cues heard; exits 1 if one
 * fails. (The scene's own loudness is printed, not checked: this scene is quieter than the page's reference minute,
 * and scripts/hero-sound-render.ts holds that level.)
 */
import { mkdir, mkdtemp, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { chromium } from 'playwright-core';
import type { SoundKind } from '../client/lib/hero/sound';
import type { FoxMoment, Rendered, Solo } from './hero-fox-sound-sim';
import { measure, wav16 } from './loudness';

const CHROME = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
const SITE = join(import.meta.dir, '..');
const SR = 48000;

function arg(name: string): string | undefined {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
}
const out = arg('out') ?? join(process.env.TMPDIR ?? '/tmp', 'hero-fox-sound');
const seed = Number(arg('seed') ?? 7);
const asJson = process.argv.includes('--json');

/** `n` of `kind` from second `from`, `every` seconds apart, each `dur` long at `strength`. */
const row = (kind: SoundKind, n: number, from: number, every: number, dur = 0, strength = 1): Solo['events'] =>
	Array.from({ length: n }, (_, i) => [from + i * every, kind, strength, dur]);
/** A walk: four paws a stride, `stride` seconds a stride, for `seconds`, from `from`. */
const walk = (kind: SoundKind, from: number, seconds: number, stride = 0.6): Solo['events'] => {
	const out: Solo['events'] = [];
	for (let t = from; t < from + seconds; t += stride) for (const [k, o] of [0, 0.5, 0.25, 0.75].entries()) out.push([t + o * stride + 0.01 * k, kind, 0.8, 0]);
	return out;
};
const BREATH = 1 / 0.28;
const SOLOS: Solo[] = ([
	{ name: 'yawn', seconds: 10, events: row('yawn', 4, 1.5, 2.2, 1.9) },
	{ name: 'sniff', seconds: 10, events: [...row('sniff', 1, 1.5, 0, 2.5), ...row('sniff', 1, 5, 0, 2), ...row('sniff', 1, 7.5, 0, 1.8)] },
	{ name: 'sleep', seconds: 2 + 16 * BREATH, events: row('breath', 16, 1.5, BREATH, BREATH) },
	{ name: 'shake', seconds: 8, events: [...row('shake', 1, 1.5, 0, 1.0), ...row('shake', 2, 4, 2, 1.1)], wetFrom: 3.5 },
	{ name: 'shiver', seconds: 5, events: row('shiver', 2, 1.5, 1.6, 0.9) },
	{ name: 'flinch', seconds: 10, events: [...row('flinch', 4, 1.5, 1, 0.5), ...row('flinch', 4, 6, 1, 0.5, 0.4)] },
	{ name: 'alert', seconds: 10, events: row('alert', 8, 1.5, 1, 0.4) },
	{ name: 'chirp', seconds: 6, events: row('chirp', 4, 1.5, 1, 0.4) },
	{ name: 'happy', seconds: 8, events: row('happy', 3, 1.5, 2.1, 1.7) },
	{ name: 'sleepy-look', seconds: 8, events: row('sleepyLook', 3, 1.5, 2, 1.6) },
	{ name: 'paws', seconds: 13, events: [...walk('paw-stone', 1.5, 3), ...walk('paw-grass', 5, 3), ...walk('paw-splash', 8.5, 3)] },
] satisfies Solo[]).map((s) => ({ ...s, events: s.events.sort((a, b) => a[0] - b[0]) }));

const dir = await mkdtemp(join(tmpdir(), 'hero-fox-sound-'));
const entry = join(dir, 'entry.ts');
await writeFile(entry, `import * as fox from ${JSON.stringify(join(SITE, 'scripts/hero-fox-sound-sim.ts'))};\nObject.assign(globalThis, { heroFox: fox });\n`);
const built = await Bun.build({ entrypoints: [entry], format: 'iife', target: 'browser' });
if (!built.success) throw new Error(`bundling hero-fox-sound-sim.ts: ${built.logs.join('\n')}`);
const bundle = await built.outputs[0]!.text();

type Api = {
	renderSolo(a: { seed: number; solo: Solo }): Promise<Rendered>;
	renderScene(a: { seed: number; fox: boolean }): Promise<Rendered>;
	foxScene(): FoxMoment[];
};
const unpack = (s: string) => {
	const b = Buffer.from(s, 'base64');
	return Float32Array.from(new Float32Array(b.buffer, b.byteOffset, b.byteLength / 4));
};

await mkdir(out, { recursive: true });
const browser = await chromium.launch({ executablePath: CHROME, headless: true });
const solos: { solo: Solo; r: Rendered }[] = [];
let scene: Rendered;
let fox: Rendered;
let moments: FoxMoment[];
try {
	const page = await browser.newPage();
	const errors: string[] = [];
	page.on('pageerror', (e) => errors.push(e.stack ?? e.message));
	await page.goto('about:blank');
	await page.addScriptTag({ content: bundle });
	for (const solo of SOLOS) solos.push({ solo, r: await page.evaluate((x) => (globalThis as unknown as { heroFox: Api }).heroFox.renderSolo(x), { seed, solo }) });
	scene = await page.evaluate((x) => (globalThis as unknown as { heroFox: Api }).heroFox.renderScene(x), { seed, fox: false });
	fox = await page.evaluate((x) => (globalThis as unknown as { heroFox: Api }).heroFox.renderScene(x), { seed, fox: true });
	moments = await page.evaluate(() => (globalThis as unknown as { heroFox: Api }).heroFox.foxScene());
	if (errors.length) throw new Error(`the page threw: ${errors.join('; ')}`);
} finally {
	await browser.close();
}

const files: Record<string, string> = {};
const write = async (name: string, L: Float32Array, R: Float32Array) => {
	files[name] = join(out, `${name}.wav`);
	await Bun.write(files[name], wav16(L, R));
};
const sL = unpack(scene.L);
const sR = unpack(scene.R);
const fL = unpack(fox.L);
const fR = unpack(fox.R);
const sceneM = measure(sL, sR);
const foxM = measure(fL, fR);
await write('scene', sL, sR);
await write('scene-fox', fL, fR);

/** The loudest 400 ms and the sample peak of seconds `a`..`b` of a render (the window padded to 400 ms). */
const windowOf = (L: Float32Array, R: Float32Array, a: number, b: number) => {
	const i0 = Math.max(0, Math.round(a * SR));
	const i1 = Math.min(L.length, Math.round(b * SR));
	const n = Math.max(i1 - i0, Math.round(0.4 * SR));
	const wL = new Float32Array(n);
	const wR = new Float32Array(n);
	wL.set(L.subarray(i0, i1));
	wR.set(R.subarray(i0, i1));
	const m = measure(wL, wR);
	return { momMax: m.momMax, peakDb: m.peakDb };
};
const soloRows = [];
for (const { solo, r } of solos) {
	const L = unpack(r.L);
	const R = unpack(r.R);
	await write(solo.name, L, R);
	const m = measure(L, R);
	const want: Record<string, number> = {};
	for (const [, kind] of solo.events) want[kind] = (want[kind] ?? 0) + 1;
	const heard = Object.entries(want).every(([k, n]) => (r.cues[k] ?? 0) === n);
	soloRows.push({ name: solo.name, momMax: m.momMax, peakDb: m.peakDb, nan: m.nan, heard, cues: r.cues });
}
// Each of the fox's moments in the scene: alone, and the scene there (the scene's clock is the render's).
const momentRows = moments
	.filter((e) => e.act !== 'breath')
	.map((e) => ({ ...e, fox: windowOf(fL, fR, e.time - 0.1, e.time + e.dur + 0.4), scene: windowOf(sL, sR, e.time - 0.1, e.time + e.dur + 0.4) }));
const breaths = moments.filter((e) => e.act === 'breath');
const sleep = breaths.length ? { from: breaths[0].time, to: breaths[breaths.length - 1].time + BREATH, n: breaths.length } : null;
const sleepRow = sleep ? { fox: windowOf(fL, fR, sleep.from, sleep.to), scene: windowOf(sL, sR, sleep.from, sleep.to) } : null;

const checks: [string, boolean][] = [
	['no NaN', sceneM.nan === 0 && foxM.nan === 0 && soloRows.every((r) => r.nan === 0)],
	[`every peak under -6 dBFS (scene ${sceneM.peakDb.toFixed(1)}, solos up to ${Math.max(...soloRows.map((r) => r.peakDb)).toFixed(1)})`, sceneM.peakDb < -6 && soloRows.every((r) => r.peakDb < -6)],
	[`the fox's loudest 400 ms in the scene under the scene's integrated loudness (${foxM.momMax.toFixed(1)} vs ${sceneM.lufsI.toFixed(1)} LUFS)`, foxM.momMax < sceneM.lufsI],
	[`every solo's cues heard${soloRows.every((r) => r.heard) ? '' : ` (not: ${soloRows.filter((r) => !r.heard).map((r) => r.name).join(', ')})`}`, soloRows.every((r) => r.heard)],
];

if (asJson) console.log(JSON.stringify({ files, scene: { lufsI: sceneM.lufsI, momMax: sceneM.momMax, peakDb: sceneM.peakDb }, fox: { lufsI: foxM.lufsI, momMax: foxM.momMax, peakDb: foxM.peakDb }, solos: soloRows, moments: momentRows, sleep, sleepRow, checks }));
else {
	const f = (x: number) => (Number.isFinite(x) ? x.toFixed(1) : '-inf').padStart(7);
	console.log(`the fox's sounds, seed ${seed}, into ${out}`);
	console.log(`scene (120 s, everything): integrated ${sceneM.lufsI.toFixed(1)} LUFS, loudest 400 ms ${sceneM.momMax.toFixed(1)}, peak ${sceneM.peakDb.toFixed(1)} dBFS`);
	console.log(`scene, the fox alone:      integrated ${foxM.lufsI.toFixed(1)} LUFS, loudest 400 ms ${foxM.momMax.toFixed(1)}, peak ${foxM.peakDb.toFixed(1)} dBFS`);
	console.log('solo          loudest 400 ms  vs scene  peak dBFS  cues');
	for (const r of soloRows) console.log(`${r.name.padEnd(13)} ${f(r.momMax)}         ${f(r.momMax - sceneM.lufsI)}  ${f(r.peakDb)}    ${Object.entries(r.cues).map(([k, n]) => `${k} ${n}`).join(', ')}`);
	console.log('in the scene: at s   act         dur   wet   fox loudest 400 ms  scene there  fox peak dBFS');
	for (const r of momentRows) console.log(`             ${r.time.toFixed(2).padStart(6)}  ${r.act.padEnd(10)} ${r.dur.toFixed(2)} ${r.wet.toFixed(2)}  ${f(r.fox.momMax)}             ${f(r.scene.momMax)}      ${f(r.fox.peakDb)}`);
	if (sleep && sleepRow) console.log(`             asleep ${sleep.from.toFixed(1)}..${sleep.to.toFixed(1)} s (${sleep.n} breaths): fox loudest 400 ms ${sleepRow.fox.momMax.toFixed(1)}, scene there ${sleepRow.scene.momMax.toFixed(1)}`);
	for (const [c, ok] of checks) console.log(`${ok ? 'PASS' : 'FAIL'}  ${c}`);
	console.log(`files: ${Object.values(files).join(' ')}`);
}
if (checks.some(([, ok]) => !ok)) process.exit(1);

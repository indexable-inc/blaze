/**
 * Renders the page menu's sounds (client/lib/hero/sound.ts `ui`: a choice's relay with the air under its glide, and
 * the cursor's tick) offline through the scene's own master, and sets their level beside the scene's.
 *
 *   bun scripts/hero-ui-sound-render.ts [--out <dir>] [--seed 7] [--scene-seconds 24] [--json]
 *
 * Bundles the real sound.ts and opens headless Google Chrome (as scripts/hero-sound-render.ts does), then renders
 * into an OfflineAudioContext at 48 kHz:
 * - `ui.wav`: the menu alone, from 2 s (after the master's 1.5 s fade in): three ticks 0.35 s apart, a choice with a
 *   0.8 s glide, a choice with a 0.6 s glide, a choice with no glide (reduced motion), two ticks;
 * - `scene.wav`: the scene's minute (scripts/hero-sound-sim.ts), its first `--scene-seconds`;
 * - `scene-ui.wav`: the two added sample by sample (the scene with the menu over it, to listen to).
 * Prints for each menu instant its sample peak and loudest 400 ms, against the scene's integrated loudness, its
 * median 400 ms and its peak. Checks: no NaN, the menu's peak under -6 dBFS, the tick at least 6 dB under the choice,
 * the choice's loudest 400 ms under the scene's integrated loudness; exits 1 if one fails.
 */
import { mkdir, mkdtemp, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { chromium } from 'playwright-core';
import type { SimOut } from './hero-sound-sim';
import { readBank } from './igniter-bank';
import { readSquirrelBank } from './squirrel-bank';
import { readThornBank } from './thorn-bank';
import { measure, wav16 } from './loudness';

const CHROME = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
const SITE = join(import.meta.dir, '..');
const SR = 48000;

function arg(name: string): string | undefined {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
}
const out = arg('out') ?? join(process.env.TMPDIR ?? '/tmp', 'hero-ui-sound');
const seed = Number(arg('seed') ?? 7);
const sceneSeconds = Number(arg('scene-seconds') ?? 24);
const asJson = process.argv.includes('--json');

/** The menu's instants: [second, kind, glide seconds]. */
type Instant = [number, 'select' | 'tick', number];
const INSTANTS: Instant[] = [
	[2.0, 'tick', 0],
	[2.35, 'tick', 0],
	[2.7, 'tick', 0],
	[3.5, 'select', 0.8],
	[5.0, 'select', 0.6],
	[6.5, 'select', 0],
	[7.5, 'tick', 0],
	[7.85, 'tick', 0],
];
const UI_SECONDS = 9;

const dir = await mkdtemp(join(tmpdir(), 'hero-ui-sound-'));
const entry = join(dir, 'entry.ts');
await writeFile(
	entry,
	`import { renderHero } from ${JSON.stringify(join(SITE, 'scripts/hero-sound-sim.ts'))};
import { createHeroSound } from ${JSON.stringify(join(SITE, 'client/lib/hero/sound.ts'))};
const b64 = (x: Float32Array) => {
	const u = new Uint8Array(x.buffer, x.byteOffset, x.byteLength);
	let s = '';
	for (let i = 0; i < u.length; i += 0x8000) s += String.fromCharCode(...u.subarray(i, i + 0x8000));
	return btoa(s);
};
async function renderUi(a: { seed: number; seconds: number; instants: [number, 'select' | 'tick', number][] }) {
	const ctx = new OfflineAudioContext(2, Math.round(${SR} * a.seconds), ${SR});
	const sound = createHeroSound({ ctx, seed: a.seed });
	await sound.ready;
	await sound.start();
	for (const [t, kind, glide] of a.instants) {
		void ctx.suspend(t).then(() => {
			sound.ui(kind, glide);
			void ctx.resume();
		});
	}
	const buf = await ctx.startRendering();
	return { L: b64(buf.getChannelData(0)), R: b64(buf.getChannelData(1)), heard: sound.debug().hits };
}
Object.assign(globalThis, { heroUi: { renderHero, renderUi } });
`,
);
const built = await Bun.build({ entrypoints: [entry], format: 'iife', target: 'browser' });
if (!built.success) throw new Error(`bundling the menu's render: ${built.logs.join('\n')}`);
const bundle = await built.outputs[0]!.text();

const unpack = (s: string) => {
	const b = Buffer.from(s, 'base64');
	return Float32Array.from(new Float32Array(b.buffer, b.byteOffset, b.byteLength / 4));
};

type UiOut = { L: string; R: string; heard: Record<string, number> };
type Api = {
	renderHero(x: { only: null; seed: number; seconds: number; igniter: string; thorn: string; squirrel: string }): Promise<SimOut>;
	renderUi(x: { seed: number; seconds: number; instants: Instant[] }): Promise<UiOut>;
};

await mkdir(out, { recursive: true });
const browser = await chromium.launch({ executablePath: CHROME, headless: true });
let ui: UiOut;
let scene: SimOut;
try {
	const page = await browser.newPage();
	const errors: string[] = [];
	page.on('pageerror', (e) => errors.push(e.stack ?? e.message));
	await page.goto('about:blank');
	await page.addScriptTag({ content: bundle });
	ui = await page.evaluate((a) => (globalThis as unknown as { heroUi: Api }).heroUi.renderUi(a), { seed, seconds: UI_SECONDS, instants: INSTANTS });
	scene = await page.evaluate((a) => (globalThis as unknown as { heroUi: Api }).heroUi.renderHero(a), { only: null, seed, seconds: sceneSeconds, igniter: await readBank(), thorn: await readThornBank(), squirrel: await readSquirrelBank() });
	if (errors.length) throw new Error(`the page threw: ${errors.join('; ')}`);
} finally {
	await browser.close();
}

const uL = unpack(ui.L);
const uR = unpack(ui.R);
const sL = unpack(scene.L);
const sR = unpack(scene.R);
// The menu over the scene from the scene's 10th second (the fire lit, the keys going), added sample by sample.
const at = Math.round(10 * SR);
const mL = sL.slice();
const mR = sR.slice();
for (let i = 0; i < uL.length && at + i < mL.length; i++) {
	mL[at + i] = (mL[at + i] ?? 0) + (uL[i] ?? 0);
	mR[at + i] = (mR[at + i] ?? 0) + (uR[i] ?? 0);
}
const files = { ui: join(out, 'ui.wav'), scene: join(out, 'scene.wav'), mix: join(out, 'scene-ui.wav') };
await Bun.write(files.ui, wav16(uL, uR));
await Bun.write(files.scene, wav16(sL, sR));
await Bun.write(files.mix, wav16(mL, mR));

const db = (x: number) => 20 * Math.log10(Math.max(x, 1e-10));
const sceneM = measure(sL, sR);
const sorted = sceneM.momentary.filter(Number.isFinite).sort((a, b) => a - b);
const sceneMedian = sorted[Math.floor(sorted.length / 2)] ?? Number.NaN;
/** Each instant's window: from 20 ms before it to its glide's end (at least 0.3 s). */
const rows = INSTANTS.map(([t, kind, glide]) => {
	const a = Math.round((t - 0.02) * SR);
	const b = Math.round((t + Math.max(0.3, glide + 0.15)) * SR);
	let peak = 0;
	for (let i = a; i < b; i++) peak = Math.max(peak, Math.abs(uL[i] ?? 0), Math.abs(uR[i] ?? 0));
	// The loudest 400 ms: momentary loudness of the window padded with silence to at least 400 ms.
	const n = Math.max(b - a, Math.round(0.4 * SR));
	const wL = new Float32Array(n);
	const wR = new Float32Array(n);
	wL.set(uL.subarray(a, b));
	wR.set(uR.subarray(a, b));
	return { t, kind, glide, peakDb: db(peak), momMax: measure(wL, wR).momMax };
});
const uiM = measure(uL, uR);
const sel = rows.filter((r) => r.kind === 'select');
const tick = rows.filter((r) => r.kind === 'tick');
const loudest = (rs: typeof rows) => Math.max(...rs.map((r) => r.momMax));
const checks: [string, boolean][] = [
	['no NaN', uiM.nan === 0 && sceneM.nan === 0],
	[`the menu's peak under -6 dBFS (${uiM.peakDb.toFixed(1)})`, uiM.peakDb < -6],
	[`the tick at least 6 dB under the choice (${(loudest(sel) - loudest(tick)).toFixed(1)} dB)`, loudest(sel) - loudest(tick) >= 6],
	[`the choice's loudest 400 ms under the scene's integrated loudness (${loudest(sel).toFixed(1)} vs ${sceneM.lufsI.toFixed(1)} LUFS)`, loudest(sel) < sceneM.lufsI],
	[`every instant heard (select ${ui.heard['ui-select'] ?? 0}/3, tick ${ui.heard['ui-tick'] ?? 0}/5)`, (ui.heard['ui-select'] ?? 0) === 3 && (ui.heard['ui-tick'] ?? 0) === 5],
];

if (asJson) console.log(JSON.stringify({ files, scene: { lufsI: sceneM.lufsI, momMedian: sceneMedian, momMax: sceneM.momMax, peakDb: sceneM.peakDb }, rows, checks }));
else {
	console.log(`the page menu's sounds, seed ${seed}, into ${out}`);
	console.log(`scene (${sceneSeconds} s): integrated ${sceneM.lufsI.toFixed(1)} LUFS, median 400 ms ${sceneMedian.toFixed(1)}, loudest 400 ms ${sceneM.momMax.toFixed(1)}, peak ${sceneM.peakDb.toFixed(1)} dBFS`);
	console.log('at s    kind    glide  peak dBFS  loudest 400 ms (LUFS)  vs scene integrated');
	for (const r of rows) {
		console.log(`${r.t.toFixed(2).padEnd(7)} ${r.kind.padEnd(7)} ${r.glide.toFixed(1).padStart(5)} ${r.peakDb.toFixed(1).padStart(10)} ${r.momMax.toFixed(1).padStart(22)} ${(r.momMax - sceneM.lufsI).toFixed(1).padStart(19)}`);
	}
	for (const [c, ok] of checks) console.log(`${ok ? 'PASS' : 'FAIL'}  ${c}`);
	console.log(`files: ${files.ui} ${files.scene} ${files.mix}`);
}
if (checks.some(([, ok]) => !ok)) process.exit(1);

/**
 * Holds the hero fox's growl and alarm bark (client/lib/hero/sound.ts `growlOf`, `barkOf`, at a night visitor) to what
 * real red foxes' measure (fox-voice-reference.json `range`, by fox-voice-measure.ts): each of twelve of each, made
 * from twelve seeds as the page makes them, must fall inside the range on every feature (its length, pitch, loudest
 * band, share under 400 Hz, the growl's pulse); every bark of the reference recordings must too (the range is not
 * narrower than the foxes it came from). Then the planted controls, the fox's other voices put in their place, must
 * fall outside: the soft single bark (`yipOf`) is no alarm bark, the sleepy grumble (`whineOf('sleepy')`) no growl.
 *
 *   bun scripts/fox-voice-check.ts [--out <dir>] [--json]   # exits 1 on a FAIL; --out also writes growl.wav, bark.wav
 *                                                          # (seed 1, alone, loud enough to listen to) and the controls'
 *   bun scripts/fox-voice-check.ts --scene --out <dir>     # also through the page's ear and sound (hero-sound-sim.ts,
 *                                                          # headless Chrome): the night end of the minute, 60..72 s, as
 *                                                          # it was (scene-before.wav), with the fox's growl and bark at
 *                                                          # its place (scene-after.wav), and those two alone, placed
 *                                                          # (scene-alone.wav); checks each heard once, the after the
 *                                                          # same as the before up to the growl, the growl under the
 *                                                          # bark (a threat to one close by; the bark carries), the
 *                                                          # bark's loudest 400 ms over the night's, the peak under -6 dBFS
 */
import { mkdir, mkdtemp, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { chromium } from 'playwright-core';
import type { SimEvent } from '../client/lib/hero/behave';
import { BARK, GROWL } from '../client/lib/hero/foxacts';
import type { SimOut } from './hero-sound-sim';
import { mulberry32 } from '../client/lib/film-voices';
import { barkOf, growlOf, whineOf, yipOf } from '../client/lib/hero/sound';
import { type Call, measure, outside, readReference, said } from './fox-voice-measure';
import { readBank } from './igniter-bank';
import { readSquirrelBank } from './squirrel-bank';
import { readThornBank } from './thorn-bank';
import { measure as levels, wav16 } from './loudness';

const SR = 48000;
const SEEDS = 12;
const arg = (name: string) => {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
};
const out = arg('out');
const ref = await readReference();

/** The one call of a sound made alone (its loudest, if the measure splits it). */
const callOf = (x: Float32Array, what: string): Call => {
	const padded = new Float32Array(x.length + SR / 2);
	padded.set(x, SR / 4);
	const calls = measure(padded);
	if (!calls.length) throw new Error(`fox-voice-check: no call found in ${what}`);
	return calls.reduce((a, b) => (b.levelDb > a.levelDb ? b : a));
};
const made = (kind: 'growl' | 'bark', seed: number) => (kind === 'growl' ? growlOf : barkOf)(SR, mulberry32(seed));

const checks: [string, boolean][] = [];
const rows: Record<string, Call[]> = { growl: [], bark: [] };
for (const kind of ['growl', 'bark'] as const) {
	const bad: string[] = [];
	for (let seed = 1; seed <= SEEDS; seed++) {
		const c = callOf(made(kind, seed), `${kind} ${seed}`);
		rows[kind].push(c);
		const o = outside(c, ref.range[kind]);
		if (o.length) bad.push(`seed ${seed}: ${o.join('; ')}`);
	}
	checks.push([`the ${kind}, ${SEEDS} seeds, each within the range real foxes measure${bad.length ? ` (${bad.join(' | ')})` : ''}`, bad.length === 0]);
}
const realBad = ref.sources.flatMap((s) => (s.measured ?? []).flatMap((c) => outside(c, ref.range.bark).map((o) => `${s.id}@${c.t.toFixed(2)}: ${o}`)));
const realN = ref.sources.reduce((n, s) => n + (s.measured?.length ?? 0), 0);
checks.push([`the recordings' ${realN} barks within the bark range${realBad.length ? ` (${realBad.join('; ')})` : ''}`, realN > 0 && realBad.length === 0]);
const yip = callOf(yipOf(SR, mulberry32(1), false), 'the soft bark');
const grumble = callOf(whineOf(SR, mulberry32(1), 'sleepy'), 'the sleepy grumble');
const yipOut = outside(yip, ref.range.bark);
const grumbleOut = outside(grumble, ref.range.growl);
checks.push([`the planted soft bark (yipOf) caught outside the bark range (${yipOut.join('; ') || said(yip)})`, yipOut.length > 0]);
checks.push([`the planted sleepy grumble (whineOf) caught outside the growl range (${grumbleOut.join('; ') || said(grumble)})`, grumbleOut.length > 0]);

const span = (v: number[]) => `${Math.min(...v).toFixed(v[0] < 10 ? 3 : 0)}..${Math.max(...v).toFixed(v[0] < 10 ? 3 : 0)}`;
for (const kind of ['growl', 'bark'] as const) {
	const r = rows[kind];
	const ra = ref.range[kind];
	console.log(`${kind}: length ${span(r.map((c) => c.dur))} s (range ${ra.dur.join('..')}), pitch ${span(r.map((c) => c.f0 ?? 0))} Hz (${ra.f0.join('..')}), loudest ${span(r.map((c) => c.peakHz))} Hz (${ra.peakHz.join('..')}), under 400 Hz ${span(r.map((c) => c.lowShare))} (${ra.lowShare.join('..')}), pulse ${kind === 'growl' ? `${span(r.map((c) => c.pulse ?? 0))}/s (${ra.pulse?.join('..')})` : 'n/a'}`);
}
if (out) {
	await mkdir(out, { recursive: true });
	const write = async (name: string, x: Float32Array, peak: number) => {
		const m = x.reduce((a, v) => Math.max(a, Math.abs(v)), 0) || 1;
		const y = new Float32Array(x.length + SR / 2);
		for (let i = 0; i < x.length; i++) y[i + SR / 4] = (x[i] / m) * peak;
		await Bun.write(join(out, name), wav16(y, y));
		console.log(join(out, name));
	};
	// At a level to listen at (a third of full scale), not the page's: the page's are far quieter, under the scene.
	await write('growl.wav', made('growl', 1), 0.35);
	await write('bark.wav', made('bark', 1), 0.35);
	await write('control-soft-bark.wav', yipOf(SR, mulberry32(1), false), 0.35);
	await write('control-sleepy-grumble.wav', whineOf(SR, mulberry32(1), 'sleepy'), 0.35);
}
if (process.argv.includes('--scene')) {
	if (!out) throw new Error('fox-voice-check: --scene needs --out');
	// The minute's night end (hero-sound-sim.ts: night from about 64; the fox asleep, breathing, from 62).
	const GROWL_AT = 64.5;
	const BARK_AT = GROWL_AT + GROWL.dur + 0.4;
	// (The engine first, as the page loads it: world.ts and the shaders import each other through it.)
	await import('../client/lib/hero/engine');
	const { FOX } = await import('../client/lib/hero/world');
	const fox = (act: 'growl' | 'bark', t: number, dur: number): SimEvent => ({ kind: 'fox', act, dur, x: FOX[0], z: FOX[2], time: t, strength: 1 });
	const more = [fox('growl', GROWL_AT, GROWL.dur), fox('bark', BARK_AT, BARK.dur)];
	const dir = await mkdtemp(join(tmpdir(), 'fox-voice-'));
	const entry = join(dir, 'entry.ts');
	await writeFile(entry, `import { renderHero } from ${JSON.stringify(join(import.meta.dir, 'hero-sound-sim.ts'))};\nObject.assign(globalThis, { heroSim: { renderHero } });\n`);
	const built = await Bun.build({ entrypoints: [entry], format: 'iife', target: 'browser' });
	if (!built.success) throw new Error(`bundling hero-sound-sim.ts: ${built.logs.join('\n')}`);
	const browser = await chromium.launch({ executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', headless: true, timeout: 60_000 });
	const unpack = (b64: string) => new Float32Array(Uint8Array.from(atob(b64), (c) => c.charCodeAt(0)).buffer);
	const igniter = await readBank();
	const thorn = await readThornBank();
	const squirrel = await readSquirrelBank();
	const FROM = 60;
	const cut = (x: Float32Array) => x.slice(FROM * SR);
	const runs: Record<string, { L: Float32Array; R: Float32Array; cues: Record<string, number> }> = {};
	try {
		const page = await browser.newPage();
		const errors: string[] = [];
		page.on('pageerror', (e) => errors.push(e.stack ?? e.message));
		await page.addScriptTag({ content: await built.outputs[0]!.text() });
		for (const [name, a] of [
			['before', { only: null, seed: 7, seconds: 72, igniter, thorn, squirrel }],
			['after', { only: null, seed: 7, seconds: 72, igniter, thorn, squirrel, more }],
			['alone', { only: ['life'], kinds: ['growl', 'bark'], seed: 7, seconds: 72, igniter, thorn, squirrel, more }],
		] as const) {
			const o = await Promise.race([
				page.evaluate((x) => (globalThis as unknown as { heroSim: { renderHero(y: typeof x): Promise<SimOut> } }).heroSim.renderHero(x), a),
				new Promise<never>((_, no) => setTimeout(() => no(new Error(`fox-voice-check: the ${name} render took over 600 s: hung`)), 600_000)),
			]);
			if (errors.length) throw new Error(`fox-voice-check: the page threw rendering ${name}: ${errors.join('; ')}`);
			runs[name] = { L: cut(unpack(o.L)), R: cut(unpack(o.R)), cues: o.cues };
			const file = join(out, `scene-${name}.wav`);
			await Bun.write(file, wav16(runs[name].L, runs[name].R));
			console.log(file);
		}
	} finally {
		await browser.close();
	}
	/** The loudest 400 ms (dBFS RMS, both channels) of a render between seconds a and b of the cut. */
	const loudest = (r: { L: Float32Array; R: Float32Array }, a: number, b: number) => {
		const n = Math.round(0.4 * SR);
		let best = -200;
		for (let i = Math.round(a * SR); i + n <= Math.min(r.L.length, b * SR); i += SR / 50) {
			let s2 = 0;
			for (let j = 0; j < n; j++) s2 += r.L[i + j] ** 2 + r.R[i + j] ** 2;
			best = Math.max(best, 10 * Math.log10(s2 / (2 * n) + 1e-14));
		}
		return best;
	};
	const g0 = GROWL_AT - FROM;
	const b0 = BARK_AT - FROM;
	const before = runs.before;
	const after = runs.after;
	let stray = 0;
	for (let i = 0; i < before.L.length; i++) {
		const t = i / SR;
		// (From the growl on, the fox's own random stream has moved on: its later breaths are others.)
		if (t > g0 - 0.05) break;
		stray = Math.max(stray, Math.abs(after.L[i] - before.L[i]), Math.abs(after.R[i] - before.R[i]));
	}
	const growlDb = loudest(runs.alone, g0, g0 + GROWL.dur + 0.1);
	const barkDb = loudest(runs.alone, b0, b0 + 0.6);
	const nightDb = loudest(before, 0, 12);
	const peak = levels(after.L, after.R).peakDb;
	console.log(`in the scene: the growl's loudest 400 ms ${growlDb.toFixed(1)} dBFS, the bark's ${barkDb.toFixed(1)}, the night's (60..72 s) ${nightDb.toFixed(1)}; the mix's peak ${peak.toFixed(1)} dBFS`);
	checks.push([`the growl and the bark each heard once in the scene (${JSON.stringify({ growl: after.cues.growl ?? 0, bark: after.cues.bark ?? 0 })})`, after.cues.growl === 1 && after.cues.bark === 1]);
	checks.push([`the scene unchanged before them (largest difference ${stray.toExponential(1)})`, stray < 1e-6]);
	checks.push([`the growl quiet, under the bark (${growlDb.toFixed(1)} < ${barkDb.toFixed(1)} dBFS)`, growlDb < barkDb]);
	checks.push([`the bark heard over the night (${barkDb.toFixed(1)} > ${nightDb.toFixed(1)} dBFS) and the mix's peak under -6 dBFS (${peak.toFixed(1)})`, barkDb > nightDb && peak < -6]);
}
let failed = 0;
for (const [what, ok] of checks) {
	console.log(`${ok ? 'PASS' : 'FAIL'} ${what}`);
	if (!ok) failed++;
}
if (process.argv.includes('--json')) console.log(JSON.stringify({ rows, controls: { yip, grumble }, range: ref.range, checks }));
process.exit(failed ? 1 : 0);

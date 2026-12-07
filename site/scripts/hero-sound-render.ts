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
 * and a shower for `--seed` and each of `--storm-seeds`, and the firebox's burner lit alone (`lighting`: the fire
 * family with no cue but the igniter's). Each goes to <out>/<name>.wav (default $TMPDIR/hero-sound/; the storm renders
 * of the other seeds as <name>-<seed>.wav), and the lighting's seconds again as lighting-alone.wav and, cut from the
 * mix, lighting-scene.wav.
 *
 * Prints per render: integrated loudness (BS.1770, gated), the loudest 400 ms and 3 s, the sample peak, DC, the
 * first 50 ms (its level and largest sample jump: a click at the gesture's start shows here), the largest jump
 * anywhere, NaNs, and which cues the ear heard. Then the checks on the mix, each PASS or FAIL; exits 1 if one fails:
 * integrated -30 to -26 LUFS; peak under -6 dBFS; no NaN; DC under -60 dBFS; the start silent (first 50 ms under
 * -60 dBFS RMS); every cue kind the minute stages heard at least once; the storm's margins over the shower (`BEDS`,
 * `THUNDER`, `STORM`), each at its worst over the storm seeds, and the storm's peak; the lighting's every tick heard
 * (a click on the told tick's instant, `TICK_OVER` times the gas's loudest sample step) and its loudest 400 ms under the
 * mix's integrated level (quiet under the scene, as the fox is); the lighting like a real igniter (the render minus the
 * fire rendered alike without its cue, only the clicks on the told ticks): its clicks' length, centroid and tonality,
 * their rate and jitter and the gas under them each within the range twenty recordings of real stoves measure
 * (igniter-measure.ts `HELD`, igniter-reference.json `range`), and the planted control caught: the lighting rendered
 * again with the old synthesised ring put back on its clicks (igniter-bank.ts `readBank('ring')`, written as
 * lighting-ring.wav) must fall outside that range. Last, the thorn scene's sounds (hero-sound-sim.ts `THORN_TOLD`) no
 * louder than the fox's own voice: the life family rendered with only the thorn's cues (`thorn`), with only the fox's
 * voice (`fox-voice`: its chirp, sniff, shake, yawn and breaths) and with no cue (`life-bare`); each less the bare one
 * is what its cues alone add, and each thorn beat's loudest 400 ms in that must be no louder than the fox's voice's
 * loudest 400 ms, and heard (over -80 LUFS). Likewise the squirrel's (hero-sound-sim.ts `SQUIRREL_TOLD`: its chatter, a
 * scold's bursts, a nut cracked), in the wild family: rendered with only its cues (`squirrel`) and with none
 * (`wild-bare`), each sound's loudest 400 ms in what its cues add no louder than the fox's voice, and heard.
 */
import { mkdir, mkdtemp, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { chromium } from 'playwright-core';
import { type Family, type SoundKind } from '../client/lib/hero/sound';
import { THORN_HEARD } from '../client/lib/hero/ear';
import { LIGHTING, type Scene, type SimOut, SQUIRREL_TOLD, THORN_TOLD } from './hero-sound-sim';
import { readSquirrelBank } from './squirrel-bank';
import { readThornBank } from './thorn-bank';
import { readBank } from './igniter-bank';
import { measure as measureIgniter, outside, readReference, type Summary, summarize } from './igniter-measure';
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

/** The thorn scene's cues (sound.ts `THORN_HEARD`), and the fox's voice in the minute (hero-sound-sim.ts `TOLD`). */
const THORN_KINDS = [...new Set(Object.values(THORN_HEARD))];
const FOX_VOICE: SoundKind[] = ['chirp', 'sniff', 'shake', 'yawn', 'breath'];
/** The squirrel's cues (squirrel.ts `SqSound`, ear.ts plays each as `sq-` it). */
const SQUIRREL_KINDS: SoundKind[] = ['sq-chatter', 'sq-scold', 'sq-crack'];
const RENDERS: [string, Family[] | null, Scene, SoundKind[]?][] = [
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
	// The burner lit alone: the fire family (its bed, from the catch) and of its cues only the igniter's.
	['lighting', ['fire'], 'day', ['igniter']],
	// The thorn scene's cues alone, the fox's voice alone, and neither, in the life family (its beds the same in each).
	['thorn', ['life'], 'day', THORN_KINDS],
	['fox-voice', ['life'], 'day', FOX_VOICE],
	['life-bare', ['life'], 'day', []],
	// The squirrel's cues alone, and none, in the wild family.
	['squirrel', ['wild'], 'day', SQUIRREL_KINDS],
	['wild-bare', ['wild'], 'day', []],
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
const STAGED = ['press', 'poke-fox', 'spark', 'igniter', 'ignite', 'lamp', 'puff', 'gauge', 'relay', 'key', 'step-stone', 'paw-stone', 'chirp', 'sniff', 'shake', 'yawn', 'breath', 'lid', 'takeoff', 'land', ...THORN_KINDS, ...SQUIRREL_KINDS];

const unpack = (s: string) => {
	const b = Buffer.from(s, 'base64');
	return Float32Array.from(new Float32Array(b.buffer, b.byteOffset, b.byteLength / 4));
};

await mkdir(out, { recursive: true });
const browser = await chromium.launch({ executablePath: CHROME, headless: true });
let ringed: [Float32Array, Float32Array] | null = null;
let unlit: [Float32Array, Float32Array] | null = null;
const results: { name: string; seed: number; scene: Scene; file: string; m: Levels; cues: Record<string, number>; L: Float32Array; R: Float32Array }[] = [];
/** The early fizz rendered trimmed, then with its planted control: what each came to (see `early` below). */
let earlyFizz: [string, string] = ['not rendered', 'not rendered'];
/** How long one render may take (s) before it is a hang, named and failed; the early fizz's two seconds alone. */
const RENDER_LIMIT = 900;
const EARLY_LIMIT = 120;
const within = <T>(p: Promise<T>, s: number, what: string): Promise<T> => {
	let timer: ReturnType<typeof setTimeout> | undefined;
	const late = new Promise<never>((_, no) => {
		timer = setTimeout(() => no(new Error(`hero-sound-render: ${what} took over ${s} s: a hung render`)), s * 1000);
	});
	return Promise.race([p, late]).finally(() => clearTimeout(timer));
};
/** Every render: the minute and its families for `--seed`, then the storm's three for each other storm seed. */
const bank = await readBank();
const thorn = await readThornBank();
const squirrel = await readSquirrelBank();
const jobs: [string, Family[] | null, Scene, number, SoundKind[]?][] = [
	...RENDERS.map(([name, only, scene, kinds]): [string, Family[] | null, Scene, number, SoundKind[]?] => [name, only, scene, seed, kinds]),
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
	for (const [name, only, scene, seed, kinds] of jobs) {
		const o = await within(
			page.evaluate(
				(a) => (globalThis as unknown as { heroSim: { renderHero(x: typeof a): Promise<SimOut> } }).heroSim.renderHero(a),
				{ only, seed, seconds, scene, kinds, igniter: bank, thorn, squirrel },
			),
			RENDER_LIMIT,
			name,
		);
		if (errors.length) throw new Error(`the page threw rendering ${name}: ${errors.join('; ')}`);
		const L = unpack(o.L);
		const R = unpack(o.R);
		const file = join(out, `${name}.wav`);
		await Bun.write(file, wav16(L, R));
		results.push({ name, seed, scene, file, m: measure(L, R), cues: o.cues, L, R });
	}
	// The lighting's fire without its cue (what the igniter is measured against), then the planted control: the
	// lighting again, its clicks with the ring put back.
	const fire = (kinds: SoundKind[], igniter: string) =>
		page.evaluate((a) => (globalThis as unknown as { heroSim: { renderHero(x: typeof a): Promise<SimOut> } }).heroSim.renderHero(a), {
			only: ['fire'] as Family[],
			seed,
			seconds,
			scene: 'day' as Scene,
			kinds,
			igniter,
			thorn,
			squirrel,
		});
	const u = await fire([], bank);
	if (errors.length) throw new Error(`the page threw rendering the unlit fire: ${errors.join('; ')}`);
	unlit = [unpack(u.L), unpack(u.R)];
	const o = await fire(['igniter'], await readBank('ring'));
	if (errors.length) throw new Error(`the page threw rendering lighting-ring: ${errors.join('; ')}`);
	ringed = [unpack(o.L), unpack(o.R)];
	// A fizz cue that fell 50 ms before the render's first step (a render begun just after a fizz): trimmed, its crack
	// plays from that step; with the planted control (sound.ts `untrimmed`) it must fail by name, in time, not hang.
	const early = (untrimmed: boolean) =>
		within(
			page.evaluate((a) => (globalThis as unknown as { heroSim: { renderHero(x: typeof a): Promise<SimOut> } }).heroSim.renderHero(a), {
				only: ['weather'] as Family[],
				seed,
				seconds: 2,
				scene: 'day' as Scene,
				early: 0.05,
				untrimmed,
			}),
			EARLY_LIMIT,
			`the early fizz${untrimmed ? ', untrimmed' : ''}`,
		).then(
			(r) => `rendered, fizz cues ${r.cues.fizz ?? 0}`,
			(e: unknown) => (e instanceof Error ? e.message : String(e)),
		);
	earlyFizz = [await early(false), await early(true)];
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
// The lighting (hero-sound-sim.ts `LIGHTING`): its seconds alone and in the mix, and each told tick found in it.
const SR = 48000;
const lit = results.find((r) => r.name === 'lighting')!;
const cut = (x: Float32Array, a: number, b: number) => x.subarray(Math.round(a * SR), Math.round(b * SR));
const [w0, w1] = [LIGHTING.at - 0.6, LIGHTING.at + LIGHTING.dur + 2.4];
await Bun.write(join(out, 'lighting-alone.wav'), wav16(cut(lit.L, w0, w1), cut(lit.R, w0, w1)));
await Bun.write(join(out, 'lighting-scene.wav'), wav16(cut(mix.L, w0 - 1.5, w1 + 2), cut(mix.R, w0 - 1.5, w1 + 2)));
/** The lighting's loudest 400 ms: from the gas opening to just past the whumph (the bed only starting under it). */
const lightLevel = measure(cut(lit.L, LIGHTING.at, LIGHTING.at + LIGHTING.dur + 0.4), cut(lit.R, LIGHTING.at, LIGHTING.at + LIGHTING.dur + 0.4)).momMax;
/** How far over the gas's loudest sample step a tick's click must stand. */
const TICK_OVER = 3;
if (!ringed || !unlit) throw new Error('hero-sound-render: the ringed lighting or the unlit fire was not rendered');
const [unL, unR] = unlit;
const ticks = (() => {
	// Sample steps (a click is all steep edges; the gas's hiss has few), the louder channel: of the lighting for the
	// ticks, of the lighting minus the unlit fire for the gas (an ember's crack between two ticks is not the gas).
	const step = (i: number) => Math.max(Math.abs(lit.L[i]! - lit.L[i - 1]!), Math.abs(lit.R[i]! - lit.R[i - 1]!));
	const gasStep = (i: number) =>
		Math.max(Math.abs(lit.L[i]! - unL[i]! - lit.L[i - 1]! + unL[i - 1]!), Math.abs(lit.R[i]! - unR[i]! - lit.R[i - 1]! + unR[i - 1]!));
	const near = (t: number, a: number, b: number, of = step) => {
		let m = 0;
		for (let i = Math.round((t + a) * SR); i < Math.round((t + b) * SR); i++) m = Math.max(m, of(i));
		return m;
	};
	// The ear plays an instant a step after its time (ear.ts `lag`): find that offset by lining up all the ticks at once.
	const told = LIGHTING.ticks.map((t) => LIGHTING.at + t);
	let lag = 0;
	let best = -1;
	for (let o = 0; o <= 0.15; o += 0.001) {
		const sum = told.reduce((a, t) => a + near(t + o, 0, 0.002), 0);
		if (sum > best) [best, lag] = [sum, o];
	}
	// The gas alone: its first tenth of a second after it opens (no tick comes so early) and each gap's middle.
	const gaps = [LIGHTING.at + lag + 0.05, ...told.slice(1).map((t, i) => (t + told[i]!) / 2 + lag)];
	const gas = Math.max(...gaps.map((t) => near(t, -0.02, 0.02, gasStep)));
	const over = told.map((t) => near(t + lag, -0.003, 0.004) / gas);
	return { lag, n: told.length, heard: over.filter((x) => x >= TICK_OVER).length, worst: Math.min(...over) };
})();
/**
 * The lighting measured as the recordings are (igniter-measure.ts): the render minus the unlit fire (the same seed:
 * identical, to the sample, until the gas opens), on its louder channel (the two differ by the burner's place: an
 * average would comb its clicks), from the gas opening to two seconds past the catch, only clicks on the told ticks.
 */
const igniterOf = (L: Float32Array, R: Float32Array): Summary => {
	const dL = L.map((v, i) => v - (unL[i] ?? 0));
	const dR = R.map((v, i) => v - (unR[i] ?? 0));
	const before = Math.round((LIGHTING.at - 0.05) * SR);
	let stray = 0;
	for (let i = 0; i < before; i++) stray = Math.max(stray, Math.abs(dL[i]), Math.abs(dR[i]));
	if (stray > 1e-6) throw new Error(`hero-sound-render: the lighting and the unlit fire differ by ${stray} before the gas opens: the igniter cannot be taken out of the fire`);
	const [a, b] = [LIGHTING.at - 0.3, LIGHTING.at + LIGHTING.dur + 2];
	const energy = (x: Float32Array) => cut(x, a, b).reduce((s, v) => s + v * v, 0);
	const near = LIGHTING.ticks.map((t) => t + 0.3 + ticks.lag);
	return summarize(measureIgniter(Float32Array.from(cut(energy(dL) >= energy(dR) ? dL : dR, a, b)), SR, { near }));
};
const reference = await readReference();
const real = igniterOf(lit.L, lit.R);
const ring = igniterOf(...ringed);
await Bun.write(join(out, 'lighting-ring.wav'), wav16(cut(ringed[0], w0, w1), cut(ringed[1], w0, w1)));
const realOut = outside(real, reference.range);
const ringOut = outside(ring, reference.range);
/**
 * The thorn scene against the fox's voice: what each render's cues alone add (it less `life-bare`), each thorn beat's
 * loudest 400 ms from its told instant to 0.7 s past its end (the ear plays it a step late), the loudest of each cue
 * kind, and the fox's voice's loudest anywhere.
 */
const alone = (name: string, bareName = 'life-bare') => {
	const r = results.find((x) => x.name === name)!;
	const bare = results.find((x) => x.name === bareName)!;
	return [r.L.map((v, i) => v - bare.L[i]!), r.R.map((v, i) => v - bare.R[i]!)] as const;
};
const [thL, thR] = alone('thorn');
const foxVoice = measure(...alone('fox-voice')).momMax;
const thornLevels: Partial<Record<SoundKind, number>> = {};
for (const b of THORN_TOLD) {
	const kind = THORN_HEARD[b.beat];
	if (!kind || b.t >= seconds) continue;
	const [a, z] = [b.t, Math.min(seconds, b.t + b.dur + 0.7)];
	thornLevels[kind] = Math.max(thornLevels[kind] ?? -99, measure(cut(thL, a, z), cut(thR, a, z)).momMax);
}
await Bun.write(join(out, 'thorn-alone.wav'), wav16(thL, thR));
// The squirrel's, likewise: each of its sounds from its told instant to 0.7 s past its end.
const [sqL, sqR] = alone('squirrel', 'wild-bare');
const squirrelLevels: Partial<Record<SoundKind, number>> = {};
for (const q of SQUIRREL_TOLD) {
	if (q.t >= seconds) continue;
	const kind: SoundKind = `sq-${q.what}`;
	const [a, z] = [q.t, Math.min(seconds, q.t + q.dur + 0.7)];
	squirrelLevels[kind] = Math.max(squirrelLevels[kind] ?? -99, measure(cut(sqL, a, z), cut(sqR, a, z)).momMax);
}
await Bun.write(join(out, 'squirrel-alone.wav'), wav16(sqL, sqR));
const squirrelSaid = Object.entries(squirrelLevels).map(([k, v]) => `${k} ${v.toFixed(1)}`).join(', ');
const thornSaid = Object.entries(thornLevels).map(([k, v]) => `${k} ${v.toFixed(1)}`).join(', ');
const said = (s: Summary) => `length ${s.lenMs} ms, centroid ${s.centroid} Hz, tonal ${s.tonalDb} dB, ${s.rate} a second, jitter ${s.jitter}, gas ${s.hissUnderDb} dB under`;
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
	[`the lighting's ticks heard: ${ticks.heard} of ${ticks.n} (each at least ${TICK_OVER} times the gas's loudest step; the weakest ${ticks.worst.toFixed(1)}, played ${(ticks.lag * 1000).toFixed(0)} ms after told)`, ticks.heard === ticks.n],
	[`the lighting under the scene: its loudest 400 ms (${lightLevel.toFixed(1)} LUFS) under the mix's integrated level (${mix.m.lufsI.toFixed(1)})`, lightLevel < mix.m.lufsI],
	[`the lighting like a real igniter: ${said(real)}, each within the recordings' range${realOut.length ? ` (outside: ${realOut.join('; ')})` : ''}`, realOut.length === 0],
	[`the planted ring caught: the lighting with it put back falls outside the recordings' range (${ringOut.join('; ') || said(ring)})`, ringOut.length > 0],
	[`every staged cue heard${missing.length ? ` (missing: ${missing.join(', ')})` : ''}`, missing.length === 0],
	[
		`the thorn scene no louder than the fox's voice: each beat's loudest 400 ms (${thornSaid} LUFS) under the voice's (${foxVoice.toFixed(1)}), each heard (over -80)`,
		THORN_KINDS.every((k) => (thornLevels[k] ?? -99) <= foxVoice && (thornLevels[k] ?? -99) > -80),
	],
	[
		`the squirrel no louder than the fox's voice: each sound's loudest 400 ms (${squirrelSaid} LUFS) under the voice's (${foxVoice.toFixed(1)}), each heard (over -80)`,
		SQUIRREL_KINDS.every((k) => (squirrelLevels[k] ?? -99) <= foxVoice && (squirrelLevels[k] ?? -99) > -80),
	],
	[`a fizz cue 50 ms old at the render's first step renders, its crack trimmed to that step (${earlyFizz[0]})`, earlyFizz[0] === 'rendered, fizz cues 1'],
	[`the planted untrimmed fizz fails by name, not a hang (${earlyFizz[1]})`, /hero sound: a hit scheduled at -/.test(earlyFizz[1])],
];

if (asJson) console.log(JSON.stringify({ results: results.map(({ L: _, R: __, ...r }) => r), margins, lighting: { ...ticks, level: lightLevel, real, ring, range: reference.range }, checks }));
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

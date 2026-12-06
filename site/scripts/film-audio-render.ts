/**
 * Renders the home page film's whole score offline and prints its form and levels, chapter by chapter. One command
 * replaces listening through the film after a change to client/lib/film-audio.ts or to the story (content/film.flecs).
 *
 *   bun scripts/film-audio-render.ts [--wav <file>] [--seed 7] [--no-cues] [--json] [--score <file.ts>] [--until <s>]
 *
 * It bundles client/lib/film-audio.ts, opens headless Google Chrome (no server needed) and plays the film into an
 * OfflineAudioContext at 48 kHz: the chapters and their seconds come from content/film.flecs; each chapter after the
 * first starts with a 1.25 s camera flight (`flight` then `chapter`, as client/lib/film-player.ts calls them), plays
 * its seconds from the landing, then settles; the end chapter runs 20 s, for its last tick and the hall's tail. A simulated camera flies
 * 70 units per chapter, and unless --no-cues, the scenes' story cues fire at their beats (SCENE_CUES below).
 *
 * Prints, per chapter: momentary loudness (BS.1770, 400 ms) mean and max, the loudest 3 s (short-term), the limiter's
 * deepest gain reduction, the melody notes played per voice and their range; then the whole film's true sample
 * peak, integrated loudness, stereo width above 200 Hz and NaN count; then the checks (the motif A, F# or F, E in every
 * chapter; loudness building from comet to peaks; the storm's lantern going out to silence; the descent a hush; the
 * film opening and closing on the spark's note and the cursor's tick; the end loudest and widest; the opening quiet;
 * the peak under -1 dBFS; no NaN), each PASS or FAIL. Exits 1 if a check fails. Writes the render as a 16-bit WAV (default
 * $TMPDIR/film-audio.wav) to listen to. --json prints the raw numbers instead of the table, with the momentary
 * loudness and the limiter's reduction every 0.25 s (`momentary`, `limiter`) to find where a level comes from.
 * --score renders another copy of the score (an A/B of a change); --until stops the render early (the checks then
 * cover only what was rendered).
 *
 *   bun scripts/film-audio-render.ts --voices <dir> [--seed 7]
 *
 * renders each demo of client/lib/film-voices.ts (each instrument alone, and `ensemble`) through a master like the
 * film's to <dir>/<name>.wav and prints its peak, loudest 400 ms and 3 s, notes and NaN count; exits 1 if a voice
 * peaks at or over -1 dBFS or has a NaN.
 */
import { mkdtemp, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { chromium } from 'playwright-core';
import { measure, wav16 } from './loudness';

const CHROME = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
const SITE = join(import.meta.dir, '..');
const FLIGHT = 1.25;
const TAIL = 20;

function arg(name: string): string | undefined {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
}
const wavPath = arg('wav') ?? join(process.env.TMPDIR ?? '/tmp', 'film-audio.wav');
const seed = Number(arg('seed') ?? 7);
const cues = !process.argv.includes('--no-cues');
const asJson = process.argv.includes('--json');
const score = arg('score') ?? join(SITE, 'client/lib/film-audio.ts');
const until = Number(arg('until') ?? Infinity);

// --voices <dir>: each of client/lib/film-voices.ts's demos rendered alone to <dir>/<name>.wav, with its levels.
const voicesDir = arg('voices');
if (voicesDir) {
	const vdir = await mkdtemp(join(tmpdir(), 'film-voices-'));
	const ventry = join(vdir, 'entry.ts');
	const voices = join(SITE, 'client/lib/film-voices.ts');
	await writeFile(ventry, `import { voiceDemo, VOICE_DEMOS } from ${JSON.stringify(voices)};\nObject.assign(globalThis, { voiceDemo, VOICE_DEMOS });\n`);
	const vbuilt = await Bun.build({ entrypoints: [ventry], format: 'iife', target: 'browser' });
	if (!vbuilt.success) throw new Error(`bundling film-voices.ts: ${vbuilt.logs.join('\n')}`);
	const vbundle = await vbuilt.outputs[0]!.text();
	type VOut = { names: string[]; L: string; R: string; played: { inst: string; t: number; m: number }[] };
	/** Runs in the page: render demo `name` (or list the demos) and return each channel as base64 float32. */
	async function renderVoice(a: { name: string | null; seed: number }): Promise<VOut> {
		type G = { voiceDemo: (c: BaseAudioContext, n: string, s: number) => VOut['played']; VOICE_DEMOS: Record<string, { seconds: number }> };
		const g = globalThis as unknown as G;
		const names = Object.keys(g.VOICE_DEMOS);
		if (a.name === null) return { names, L: '', R: '', played: [] };
		const sr = 48000;
		const ctx = new OfflineAudioContext(2, Math.round(sr * (g.VOICE_DEMOS[a.name]?.seconds ?? 1)), sr);
		const played = g.voiceDemo(ctx, a.name, a.seed);
		const buf = await ctx.startRendering();
		const pack = (x: Float32Array) => {
			const b = new Uint8Array(x.buffer, x.byteOffset, x.byteLength);
			let s = '';
			for (let i = 0; i < b.length; i += 0x8000) s += String.fromCharCode(...b.subarray(i, i + 0x8000));
			return btoa(s);
		};
		return { names, L: pack(buf.getChannelData(0)), R: pack(buf.getChannelData(1)), played };
	}
	const unpack = (s: string) => {
		const b = Buffer.from(s, 'base64');
		return new Float32Array(b.buffer, b.byteOffset, b.byteLength / 4);
	};
	const browser = await chromium.launch({ executablePath: CHROME, headless: true });
	try {
		const page = await browser.newPage();
		const errors: string[] = [];
		page.on('pageerror', (e) => errors.push(e.message));
		await page.goto('about:blank');
		await page.addScriptTag({ content: vbundle });
		const { names } = await page.evaluate(renderVoice, { name: null, seed });
		console.log('voice          seconds  peak dBFS  mom max  3s max  notes  NaN  file');
		let bad = false;
		for (const name of names) {
			const o = await page.evaluate(renderVoice, { name, seed });
			if (errors.length) throw new Error(`the page threw rendering ${name}: ${errors.join('; ')}`);
			const L = Float32Array.from(unpack(o.L));
			const R = Float32Array.from(unpack(o.R));
			const m = measure(L, R);
			const file = join(voicesDir, `${name}.wav`);
			await Bun.write(file, wav16(L, R));
			bad ||= m.peakDb >= -1 || m.nan > 0;
			console.log(`${name.padEnd(14)}${(L.length / 48000).toFixed(1).padStart(7)} ${m.peakDb.toFixed(2).padStart(10)} ${m.momMax.toFixed(1).padStart(8)} ${m.shortMax.toFixed(1).padStart(7)} ${String(o.played.length).padStart(6)} ${String(m.nan).padStart(4)}  ${file}`);
		}
		if (bad) {
			console.log('FAIL  a voice peaks at or over -1 dBFS or has NaN');
			process.exit(1);
		}
	} finally {
		await browser.close();
	}
	process.exit(0);
}

/** The scenes' story cues, seconds after the landing, by scene name. */
/** The twelve keystrokes of `hello, world`, a little uneven, as the dawn and the end type them. */
const KEYS = (from: number, to: number): [number, string, number][] =>
	[0, 0.09, 0.21, 0.29, 0.4, 0.55, 0.66, 0.79, 0.86, 0.95, 1.07, 1.2].map((x) => [from + (x / 1.2) * (to - from), 'key', 1]);
const SCENE_CUES: Record<string, [number, string, number][]> = {
	dawn: KEYS(1, 2.6),
	comet: [[0.2, 'launch', 1], [2.5, 'arrive', 0.8]],
	spire: [[1, 'ignite', 1]],
	storm: [[2.2, 'lightning', 0.9], [5.5, 'thunder', 0.7]],
	peaks: [[3.5, 'ignite', 1], [4.6, 'ignite', 1], [5.7, 'ignite', 1], [6.8, 'ignite', 1], [8, 'ignite', 1]],
	end: KEYS(0.3, 1.5),
};

type Chapter = { title: string; scene: string; seconds: number };
const flecs = await Bun.file(join(SITE, 'content/film.flecs')).text();
const chapters: Chapter[] = [...flecs.matchAll(/FilmChapter:\s*\{\s*"([^"]*)",\s*"([^"]*)",\s*([\d.]+)\s*\}/g)].map((m) => ({
	title: m[1] ?? '',
	scene: m[2] ?? '',
	seconds: Number(m[3]),
}));
if (!chapters.length) throw new Error('content/film.flecs: no FilmChapter found');

// The plan: when each chapter goes (its flight starts), lands and settles.
type Ev = { t: number; go?: number; settle?: true; cue?: string; s?: number };
const plan: Ev[] = [];
const lands: number[] = [];
let t = 0;
chapters.forEach((c, i) => {
	if (i > 0) plan.push({ t, go: i });
	const land = i > 0 ? t + FLIGHT : 0.5;
	lands.push(land);
	plan.push({ t: land + c.seconds - 0.3, settle: true });
	if (cues) for (const [at, cue, s] of SCENE_CUES[c.scene] ?? []) plan.push({ t: land + at, cue, s });
	t = land + c.seconds;
});
const dur = Math.min(until, (lands[lands.length - 1] ?? 0) + TAIL);
plan.sort((a, b) => a.t - b.t);

// The score, bundled for the page.
const dir = await mkdtemp(join(tmpdir(), 'film-audio-'));
const entry = join(dir, 'entry.ts');
await writeFile(entry, `import { scoreOn } from ${JSON.stringify(score)};\n(globalThis as unknown as { scoreOn: typeof scoreOn }).scoreOn = scoreOn;\n`);
const built = await Bun.build({ entrypoints: [entry], format: 'iife', target: 'browser' });
if (!built.success) throw new Error(`bundling film-audio.ts: ${built.logs.join('\n')}`);
const bundle = await built.outputs[0]!.text();

type Played = { t: number; part: string; inst: string; m: number };
type Out = { played: Played[]; red: number[]; peakDb: number; nan: number; lufsI: number; width: number; mom: number[]; st: number[]; wav: string };

/** Runs in the page: render the plan, measure it, and return the numbers and the WAV as base64. */
async function render(a: { dur: number; plan: Ev[]; count: number; seed: number }): Promise<Out> {
	type S = {
		start(): void; chapter(i: number, n: number): void; flight(s?: number): void; settle(): void; pump(): void;
		cue(n: string, s?: number, at?: number[]): void; camera(eye: number[], at: number[], dt: number): void;
		played: Played[]; reduction(): { glue: number; limit: number };
	};
	const sr = 48000;
	const ctx = new OfflineAudioContext(2, Math.round(sr * a.dur), sr);
	const s = (globalThis as unknown as { scoreOn: (c: BaseAudioContext, seed: number) => S }).scoreOn(ctx, a.seed);
	const Q = 5120 / sr;
	const ev = a.plan.map((e) => ({ ...e, done: false }));
	const inOut = (x: number) => (x < 0.5 ? 4 * x * x * x : 1 - (-2 * x + 2) ** 3 / 2);
	let ch = 0;
	let from = 0;
	let fly = -9;
	const red: number[] = [];
	const cam = (tt: number) => {
		const f = Math.min(1, Math.max(0, (tt - fly) / 1.25));
		const x = (from + (ch - from) * inOut(f)) * 70 + Math.sin(tt * 0.2) * 2;
		return [[x, 6 + Math.sin(Math.PI * f) * 10, 24], [x, 2, 0]] as const;
	};
	const run = (tt: number) => {
		for (const e of ev)
			if (!e.done && e.t <= tt + 1e-9) {
				e.done = true;
				if (e.go !== undefined) {
					from = ch;
					ch = e.go;
					fly = tt;
					s.flight(1.25);
					s.chapter(e.go, a.count);
				}
				if (e.settle) s.settle();
				if (e.cue) s.cue(e.cue, e.s ?? 1, [ch * 70, 4, -10]);
			}
		const [eye, at] = cam(tt);
		s.camera([...eye], [...at], Q);
		s.pump();
		red.push(s.reduction().limit);
	};
	for (let k = 1; k * Q < a.dur - Q; k++) {
		const tt = k * Q;
		void ctx.suspend(tt).then(() => {
			run(tt);
			void ctx.resume();
		});
	}
	s.start();
	s.chapter(0, a.count);
	run(0);
	const buf = await ctx.startRendering();
	const L = buf.getChannelData(0);
	const R = buf.getChannelData(1);
	const n = L.length;
	let peak = 0;
	let nan = 0;
	for (let i = 0; i < n; i++) {
		const x = Math.abs(L[i] ?? 0);
		const y = Math.abs(R[i] ?? 0);
		if (!(x < 10) || !(y < 10)) nan++;
		peak = Math.max(peak, x, y);
	}
	// BS.1770 K-weighting at 48 kHz.
	const kweight = (x: Float32Array): Float64Array => {
		const stages = [[1.53512485958697, -2.69169618940638, 1.19839281085285, -1.69065929318241, 0.73248077421585], [1, -2, 1, -1.99004745483398, 0.99007225036621]];
		let y = Float64Array.from(x);
		for (const [b0 = 0, b1 = 0, b2 = 0, a1 = 0, a2 = 0] of stages) {
			const o = new Float64Array(y.length);
			let x1 = 0, x2 = 0, y1 = 0, y2 = 0;
			for (let i = 0; i < y.length; i++) {
				const v = b0 * (y[i] ?? 0) + b1 * x1 + b2 * x2 - a1 * y1 - a2 * y2;
				x2 = x1; x1 = y[i] ?? 0; y2 = y1; y1 = v; o[i] = v;
			}
			y = o;
		}
		return y;
	};
	const kl = kweight(L);
	const kr = kweight(R);
	const cum = new Float64Array(n + 1);
	for (let i = 0; i < n; i++) cum[i + 1] = (cum[i] ?? 0) + (kl[i] ?? 0) ** 2 + (kr[i] ?? 0) ** 2;
	const ms = (x: number, y: number) => ((cum[y] ?? 0) - (cum[x] ?? 0)) / (y - x);
	const lufs = (m: number) => -0.691 + 10 * Math.log10(m + 1e-20);
	const blk = Math.round(0.4 * sr);
	const mom: number[] = [];
	const blocks: number[] = [];
	for (let x = 0; x + blk <= n; x += Math.round(0.1 * sr)) blocks.push(ms(x, x + blk));
	for (let x = 0; x + blk <= n; x += Math.round(0.25 * sr)) mom.push(+lufs(ms(x, x + blk)).toFixed(1));
	const g1 = blocks.filter((m) => lufs(m) > -70);
	const m1 = g1.reduce((p, q) => p + q, 0) / g1.length;
	const g2 = g1.filter((m) => lufs(m) > lufs(m1) - 10);
	const lufsI = lufs(g2.reduce((p, q) => p + q, 0) / g2.length);
	const st: number[] = [];
	for (let x = 0; x + 3 * sr <= n; x += Math.round(0.5 * sr)) st.push(+lufs(ms(x, x + 3 * sr)).toFixed(1));
	// Width above 200 Hz: the correlation of the two channels after a one-pole high-pass.
	const hp = (x: Float32Array) => {
		const o = new Float32Array(x.length);
		const c = Math.exp((-2 * Math.PI * 200) / sr);
		let px = 0, py = 0;
		for (let i = 0; i < x.length; i++) { py = c * (py + (x[i] ?? 0) - px); px = x[i] ?? 0; o[i] = py; }
		return o;
	};
	const hl = hp(L);
	const hr = hp(R);
	let lr = 0, l2 = 0, r2 = 0;
	for (let i = 0; i < n; i++) { lr += (hl[i] ?? 0) * (hr[i] ?? 0); l2 += (hl[i] ?? 0) ** 2; r2 += (hr[i] ?? 0) ** 2; }
	// The WAV, 16-bit stereo, as base64.
	const wav = new DataView(new ArrayBuffer(44 + n * 4));
	const str = (o: number, v: string) => { for (let i = 0; i < v.length; i++) wav.setUint8(o + i, v.charCodeAt(i)); };
	str(0, 'RIFF'); wav.setUint32(4, 36 + n * 4, true); str(8, 'WAVE'); str(12, 'fmt ');
	wav.setUint32(16, 16, true); wav.setUint16(20, 1, true); wav.setUint16(22, 2, true); wav.setUint32(24, sr, true);
	wav.setUint32(28, sr * 4, true); wav.setUint16(32, 4, true); wav.setUint16(34, 16, true); str(36, 'data'); wav.setUint32(40, n * 4, true);
	for (let i = 0; i < n; i++) {
		wav.setInt16(44 + i * 4, Math.max(-1, Math.min(1, L[i] ?? 0)) * 32767, true);
		wav.setInt16(46 + i * 4, Math.max(-1, Math.min(1, R[i] ?? 0)) * 32767, true);
	}
	const bytes = new Uint8Array(wav.buffer);
	let bin = '';
	for (let i = 0; i < bytes.length; i += 0x8000) bin += String.fromCharCode(...bytes.subarray(i, i + 0x8000));
	return { played: s.played, red, peakDb: 20 * Math.log10(peak), nan, lufsI, width: lr / Math.sqrt(l2 * r2), mom, st, wav: btoa(bin) };
}

const browser = await chromium.launch({ executablePath: CHROME, headless: true });
let out: Out;
try {
	const page = await browser.newPage();
	const errors: string[] = [];
	page.on('pageerror', (e) => errors.push(e.message));
	await page.goto('about:blank');
	await page.addScriptTag({ content: bundle });
	out = await page.evaluate(render, { dur, plan, count: chapters.length, seed });
	if (errors.length) throw new Error(`the page threw: ${errors.join('; ')}`);
} finally {
	await browser.close();
}
await Bun.write(wavPath, Buffer.from(out.wav, 'base64'));

// Per chapter: from its landing to the next chapter's flight (the end: to the end of the tail).
const NAMES = ['C', 'C#', 'D', 'Eb', 'E', 'F', 'F#', 'G', 'Ab', 'A', 'Bb', 'B'];
const name = (m: number) => `${NAMES[m % 12]}${Math.floor(m / 12) - 1}`;
const Q = 5120 / 48000;
const rows = chapters.map((c, i) => {
	const a = lands[i] ?? 0;
	const b = i + 1 < chapters.length ? (lands[i + 1] ?? dur) - FLIGHT : dur;
	const mom = out.mom.filter((_, k) => k * 0.25 >= a && k * 0.25 + 0.4 <= b);
	const st = out.st.filter((_, k) => k * 0.5 >= a && k * 0.5 + 3 <= b + 1.5);
	const red = Math.min(0, ...out.red.filter((_, k) => k * Q >= a && k * Q < b));
	const notes = out.played.filter((p) => p.t >= a - 0.05 && p.t < b);
	const melody = notes.filter((p) => p.inst !== 'ostinato');
	const ms = notes.map((p) => p.m);
	const voices: Record<string, string[]> = {};
	for (const p of notes) (voices[p.inst] ??= []).push(name(p.m));
	// The motif: A, then F# or F, then E, in time order (in the melody, else in the ostinato's cell).
	const motif = (ps: Played[]) => {
		let want = 0;
		for (const p of ps) {
			const pc = p.m % 12;
			if (want === 0 && pc === 9) want = 1;
			else if (want === 1 && (pc === 6 || pc === 5)) want = 2;
			else if (want === 2 && pc === 4) return true;
		}
		return false;
	};
	const has = motif(melody) ? 'melody' : motif(notes) ? 'ostinato' : 'no';
	const mean = mom.length ? 10 * Math.log10(mom.reduce((p, q) => p + 10 ** (q / 10), 0) / mom.length) : -99;
	return {
		chapter: i, scene: c.scene, from: +a.toFixed(2), to: +b.toFixed(2),
		momMean: +mean.toFixed(1), momMax: Math.max(...mom), shortMax: Math.max(...st), limitDb: +red.toFixed(1),
		notes: melody.length, voices: Object.keys(voices).length,
		low: ms.length ? Math.min(...ms) : 0, high: ms.length ? Math.max(...ms) : 0, motif: has, lines: voices,
	};
});

const end = rows[rows.length - 1];
const scene = (n: string) => rows.find((r) => r.scene === n);
const descent = scene('descent');
const peaks = scene('peaks');
const build = ['comet', 'spire', 'peaks'].map(scene).filter((r) => r !== undefined);
// The storm's lantern going out: the loudest momentary block inside the dark (6.4 to 7.2 s) against the second before.
const storm = scene('storm');
const inside = (a: number, b: number) => out.mom.filter((_, k) => k * 0.25 >= a && k * 0.25 + 0.4 <= b);
const dark = storm ? Math.max(...inside(storm.from + 6.45, storm.from + 7.2)) : -99;
const before = storm ? Math.max(...inside(storm.from + 5.4, storm.from + 6.4)) : -99;
const sparks = out.played.filter((p) => p.inst === 'spark');
const ticks = out.played.filter((p) => p.inst === 'tick');
const last = out.played.filter((p) => end && p.t >= end.from - 0.05).at(-1);
const checks: [string, boolean][] = [
	['the motif in every chapter', rows.every((r) => r.motif !== 'no')],
	['loudness builds from comet to peaks (mean, within 0.5 dB)', build.every((r, i) => i === 0 || r.momMean >= (build[i - 1]?.momMean ?? -99) - 0.5)],
	[`the lantern goes out: the storm's dark ${dark.toFixed(1)} LUFS, 20 dB under the second before (${before.toFixed(1)})`, !storm || dark < before - 20],
	['descent a hush (mean 8 dB under peaks)', !descent || !peaks || descent.momMean < peaks.momMean - 8],
	["the film opens and closes on the spark's note, then the cursor's tick", sparks[0]?.m === sparks.at(-1)?.m && (sparks[0]?.t ?? 9) < 9 && !!end && (sparks.at(-1)?.t ?? 0) > end.from && last?.inst === 'tick' && (ticks[0]?.t ?? 9) < 1],
	['the end loudest (3 s short-term)', !!end && rows.every((r) => r === end || r.shortMax < end.shortMax)],
	['the end short-term -13 to -9 LUFS', !!end && end.shortMax >= -13 && end.shortMax <= -9],
	['the end widest in register', !!end && rows.every((r) => r === end || r.high - r.low <= end.high - end.low)],
	['the opening quiet (dawn mean under -26 LUFS)', (rows[0]?.momMean ?? 0) < -26],
	['peak under -1 dBFS', out.peakDb < -1],
	['no NaN', out.nan === 0],
];

if (asJson) {
	// The timelines every 0.25 s: momentary loudness (LUFS, 400 ms blocks) and the limiter's deepest reduction (dB).
	const limiter = out.mom.map((_, k) => +Math.min(0, ...out.red.slice(Math.floor((k * 0.25) / Q), Math.floor(((k + 1) * 0.25) / Q) + 1)).toFixed(1));
	console.log(JSON.stringify({ wav: wavPath, peakDb: out.peakDb, lufsI: out.lufsI, width: out.width, nan: out.nan, rows, checks, shortTerm: out.st, momentary: out.mom, limiter }));
} else {
	console.log(`film score: ${chapters.length} chapters, ${dur.toFixed(1)} s rendered, seed ${seed}, cues ${cues ? 'on' : 'off'}; WAV ${wavPath}`);
	console.log('ch scene        from     mom mean  mom max  3s max  limiter  notes voices  range       motif');
	for (const r of rows) {
		console.log(
			`${String(r.chapter).padEnd(3)}${r.scene.padEnd(12)}${r.from.toFixed(1).padStart(6)} s ${r.momMean.toFixed(1).padStart(8)} ${r.momMax.toFixed(1).padStart(8)} ${r.shortMax.toFixed(1).padStart(7)} ${r.limitDb.toFixed(1).padStart(6)} dB ${String(r.notes).padStart(5)} ${String(r.voices).padStart(6)}  ${(r.high ? `${name(r.low)}..${name(r.high)}` : '-').padEnd(11)} ${r.motif}`,
		);
		for (const [v, ns] of Object.entries(r.lines)) console.log(`     ${v.padEnd(9)} ${ns.slice(0, 16).join(' ')}${ns.length > 16 ? ` (+${ns.length - 16})` : ''}`);
	}
	console.log(`whole film: peak ${out.peakDb.toFixed(2)} dBFS, integrated ${out.lufsI.toFixed(1)} LUFS, width above 200 Hz ${out.width.toFixed(2)} (1 is mono), NaN ${out.nan}`);
	for (const [c, ok] of checks) console.log(`${ok ? 'PASS' : 'FAIL'}  ${c}`);
}
if (checks.some(([, ok]) => !ok)) process.exit(1);

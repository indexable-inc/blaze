/**
 * The listener's head, measured (client/lib/hero/space.ts): what reaches the two ears from a voice placed left, right,
 * behind and hidden, and what the page's scenes put there as the fox walks, the view zooms and thunder strikes.
 *
 *   bun scripts/hero-space-check.ts [--out DIR] [--plant swap|open]
 *
 * In headless Chrome (the real Web Audio graph, OfflineAudioContext), the same bundle hero-sound-render uses:
 *
 * 1. One `Voice` alone playing white noise from a spot 8.18 m off (R_REF) at 90 degrees left, 90 right, straight
 *    behind and straight ahead, and ahead but hidden (occ 1). From each, the ears' level difference above 2 kHz (ILD,
 *    dB, left over right) and their time difference below 1.2 kHz (ITD, ms, the right ear's lag by cross-correlation).
 *    A sphere head (Woodworth; Brown and Duda 1998) gives at 90 degrees an ITD of (a/c)(pi/2 + 1) = 0.656 ms and above
 *    its corner an ILD near 17 dB. Checks: left ILD over +8 dB and ITD -0.5..-0.8 ms; right the mirror; behind and
 *    ahead ILD within 1 dB and ITD within 0.05 ms (on the median plane); behind 2 dB or more darker above 4 kHz than
 *    ahead (the rear cue); the hidden one 10 dB or more down above 2 kHz, 4 dB more than below 500 Hz, and no more than
 *    9 dB down there (muffled, not gone).
 * 2. The scenes (scripts/hero-sound-sim.ts `walk`, `zoom`, `thunder`), written as WAVs to listen to on headphones:
 *    - walk.wav: the fox trots left to right across the front (0.5..9.5 s), then behind the machine (12..22 s). Each
 *      paw's ILD (2..8 kHz, its first 60 ms) must follow the fox: over +3 dB (median) while the fox is left of 30
 *      degrees, under -3 dB while it is right of 30. The same walk is rendered with occlusion off (`open`): the paws in
 *      front must come out the same (within 0.5 dB: nothing else differs), the paws behind the machine 6 dB or more
 *      quieter above 2 kHz, and that loss 3 dB more than below 800 Hz's (a duller sound, not only a quieter one).
 *    - zoom.wav: the fox sniffs every 3 s while the view closes in on its head (4..9 s) and opens again (14..19 s).
 *      Each sniff's level; the zoomed ones (10, 13 s) must be 6 dB or more over the wide ones (1, 4, 19 s): the head
 *      came in with the view.
 *    - thunder-left.wav: the weather alone, a far stroke in the wood on the left (flash at 0.5 s, 3 km: heard from
 *      9.2 s, its roll) and a nearer one there (flash at 25 s, 700 m: heard from 27 s, its crack). The crack's first
 *      400 ms must be 4 dB or more louder in the left ear above 2 kHz and reach it first; the far roll's first 8 s lean
 *      left.
 *    Every WAV: no NaN, peak under -1 dBFS.
 *
 * `--plant swap` hands every voice an ear law with left and right swapped, `--plant open` one that ignores what hides
 * a source: each must make this check fail (the run's last line says FAIL and the exit is 1).
 */
import { mkdtemp, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { chromium } from 'playwright-core';
import type { SoundKind } from '../client/lib/hero/sound';
import { R_REF, type Spot, lateral, spotOf } from '../client/lib/hero/space';
import { type Plant, type SimOut, type Space, THUNDER, WALK, homeHead, walkAt } from './hero-sound-sim';
import { SR, wav16 } from './loudness';

const CHROME = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
const SITE = join(import.meta.dir, '..');
const arg = (name: string) => {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
};
const out = arg('out') ?? join(process.env.TMPDIR ?? '/tmp', 'hero-space');
const plantArg = arg('plant');
if (plantArg !== undefined && plantArg !== 'swap' && plantArg !== 'open') throw new Error(`--plant takes swap or open, not ${plantArg}`);
const plant: Plant | undefined = plantArg;

// ---- signal measures ----

/** One RBJ biquad over `x` (`lp` or `hp`, Q 0.707). */
function biquad(x: Float32Array, kind: 'lp' | 'hp', f: number): Float32Array {
	const w = (2 * Math.PI * f) / SR;
	const al = Math.sin(w) / (2 * Math.SQRT1_2);
	const c = Math.cos(w);
	const a0 = 1 + al;
	const [b0, b1, b2] = kind === 'lp' ? [(1 - c) / 2, 1 - c, (1 - c) / 2] : [(1 + c) / 2, -(1 + c), (1 + c) / 2];
	const a1 = -2 * c;
	const a2 = 1 - al;
	const y = new Float32Array(x.length);
	let x1 = 0;
	let x2 = 0;
	let y1 = 0;
	let y2 = 0;
	for (let i = 0; i < x.length; i++) {
		const v = (b0 * x[i] + b1 * x1 + b2 * x2 - a1 * y1 - a2 * y2) / a0;
		x2 = x1;
		x1 = x[i];
		y2 = y1;
		y1 = v;
		y[i] = v;
	}
	return y;
}
/** `x` between `lo` and `hi` Hz (12 dB/oct each side, twice); 0 leaves that side open. */
const band = (x: Float32Array, lo: number, hi: number) => {
	let y = x;
	if (lo > 0) y = biquad(biquad(y, 'hp', lo), 'hp', lo);
	if (hi > 0) y = biquad(biquad(y, 'lp', hi), 'lp', hi);
	return y;
};
const db = (x: number) => 10 * Math.log10(Math.max(x, 1e-20));
/** Mean square of `x` over [a, b) seconds. */
function power(x: Float32Array, a: number, b: number): number {
	const i0 = Math.max(0, Math.round(a * SR));
	const i1 = Math.min(x.length, Math.round(b * SR));
	let e = 0;
	for (let i = i0; i < i1; i++) e += x[i] * x[i];
	return e / Math.max(1, i1 - i0);
}
/** The right ear's lag behind the left over [a, b) s (ms; negative: the right ear leads), by cross-correlation within 1 ms, sub-sample by a parabola. */
function lagMs(L: Float32Array, R: Float32Array, a: number, b: number): number {
	const i0 = Math.round(a * SR) + 48;
	const i1 = Math.min(L.length, Math.round(b * SR)) - 48;
	const at = (k: number) => {
		let s = 0;
		for (let i = i0; i < i1; i++) s += L[i] * R[i + k];
		return s;
	};
	let best = 0;
	let bv = -Infinity;
	const c: number[] = [];
	for (let k = -48; k <= 48; k++) {
		const v = at(k);
		c.push(v);
		if (v > bv) {
			bv = v;
			best = k;
		}
	}
	const j = best + 48;
	const frac = j > 0 && j < c.length - 1 ? (0.5 * (c[j - 1] - c[j + 1])) / (c[j - 1] - 2 * c[j] + c[j + 1] || 1) : 0;
	return ((best + frac) / SR) * 1000;
}
const median = (xs: number[]) => {
	const s = [...xs].sort((a, b) => a - b);
	return s.length ? (s.length % 2 ? s[(s.length - 1) / 2] : (s[s.length / 2 - 1] + s[s.length / 2]) / 2) : Number.NaN;
};
const peakDb = (L: Float32Array, R: Float32Array) => {
	let p = 0;
	let nan = 0;
	for (const x of [L, R])
		for (let i = 0; i < x.length; i++) {
			if (!Number.isFinite(x[i])) nan++;
			else p = Math.max(p, Math.abs(x[i]));
		}
	return { peak: 20 * Math.log10(p || 1e-9), nan };
};

// ---- the browser ----

const dir = await mkdtemp(join(tmpdir(), 'hero-space-'));
const entry = join(dir, 'entry.ts');
await writeFile(
	entry,
	`import { renderHero, probeVoice } from ${JSON.stringify(join(SITE, 'scripts/hero-sound-sim.ts'))};\nObject.assign(globalThis, { heroSim: { renderHero, probeVoice } });\n`,
);
const built = await Bun.build({ entrypoints: [entry], format: 'iife', target: 'browser' });
if (!built.success) throw new Error(`bundling hero-sound-sim.ts: ${built.logs.join('\n')}`);
const bundle = await built.outputs[0]!.text();
const unpack = (s: string) => {
	const b = Buffer.from(s, 'base64');
	return Float32Array.from(new Float32Array(b.buffer, b.byteOffset, b.byteLength / 4));
};
type Sim = {
	renderHero(a: { only: ['life'] | ['weather']; seed: number; seconds: number; scene: Space; kinds?: SoundKind[]; plant?: Plant }): Promise<SimOut>;
	probeVoice(a: { spots: Spot[]; seconds: number; plant?: Plant }): Promise<{ L: string; R: string }[]>;
};
await Bun.$`mkdir -p ${out}`.quiet();
const browser = await chromium.launch({ executablePath: CHROME, headless: true });
const checks: [string, boolean][] = [];
const check = (name: string, ok: boolean) => {
	checks.push([name, ok]);
	console.log(`${ok ? 'PASS' : 'FAIL'}  ${name}`);
};
const f1 = (x: number) => x.toFixed(1);
const f2 = (x: number) => x.toFixed(2);
try {
	const page = await browser.newPage();
	const errors: string[] = [];
	page.on('pageerror', (e) => errors.push(e.stack ?? e.message));
	await page.goto('about:blank');
	await page.addScriptTag({ content: bundle });
	if (errors.length) throw new Error(`the bundle threw on load: ${errors.join('; ')}`);
	const sim = <K extends keyof Sim>(k: K, a: Parameters<Sim[K]>[0]) =>
		page.evaluate(([k, a]) => (globalThis as unknown as { heroSim: Record<string, (x: unknown) => Promise<unknown>> }).heroSim[k](a), [k, a] as const) as ReturnType<Sim[K]>;
	const wav = async (name: string, L: Float32Array, R: Float32Array) => {
		const file = join(out, `${name}.wav`);
		await Bun.write(file, wav16(L, R));
		const { peak, nan } = peakDb(L, R);
		check(`${name}.wav: no NaN (${nan}), peak under -1 dBFS (${f1(peak)})`, nan === 0 && peak < -1);
		return file;
	};

	// ---- 1. one voice ----
	const r = R_REF;
	const spots: [string, Spot][] = [
		['left', { x: -r, y: 0, z: 0, occ: 0 }],
		['right', { x: r, y: 0, z: 0, occ: 0 }],
		['behind', { x: 0, y: 0, z: -r, occ: 0 }],
		['ahead', { x: 0, y: 0, z: r, occ: 0 }],
		['hidden', { x: 0, y: 0, z: r, occ: 1 }],
	];
	const probes = (await sim('probeVoice', { spots: spots.map(([, s]) => s), seconds: 1, plant })).map((p) => ({ L: unpack(p.L), R: unpack(p.R) }));
	if (errors.length) throw new Error(`the page threw probing: ${errors.join('; ')}`);
	const M = new Map(
		spots.map(([name], i) => {
			const { L, R } = probes[i];
			const hL = band(L, 2000, 0);
			const hR = band(R, 2000, 0);
			const ild = db(power(hL, 0.05, 1)) - db(power(hR, 0.05, 1));
			const itd = lagMs(band(L, 0, 1200), band(R, 0, 1200), 0.05, 1);
			const hf = db(power(hL, 0.05, 1) + power(hR, 0.05, 1));
			const top = db(power(band(L, 4000, 0), 0.05, 1) + power(band(R, 4000, 0), 0.05, 1));
			const lf = db(power(band(L, 0, 500), 0.05, 1) + power(band(R, 0, 500), 0.05, 1));
			return [name, { ild, itd, hf, top, lf }] as const;
		}),
	);
	const m = (k: string) => M.get(k)!;
	console.log('voice    ILD>2k dB  ITD ms  >2k dB  >4k dB  <500 dB');
	for (const [k] of spots) {
		const x = m(k);
		console.log(`${k.padEnd(8)} ${f1(x.ild).padStart(9)} ${f2(x.itd).padStart(7)} ${f1(x.hf).padStart(7)} ${f1(x.top).padStart(7)} ${f1(x.lf).padStart(8)}`);
	}
	check(`left: ILD over +8 dB (${f1(m('left').ild)}), the right ear 0.5..0.8 ms late (${f2(m('left').itd)})`, m('left').ild > 8 && m('left').itd > 0.5 && m('left').itd < 0.8);
	check(`right: ILD under -8 dB (${f1(m('right').ild)}), the left ear 0.5..0.8 ms late (${f2(m('right').itd)})`, m('right').ild < -8 && m('right').itd < -0.5 && m('right').itd > -0.8);
	for (const k of ['behind', 'ahead'])
		check(`${k}: on the median plane, |ILD| under 1 dB (${f1(m(k).ild)}), |ITD| under 0.05 ms (${f2(m(k).itd)})`, Math.abs(m(k).ild) < 1 && Math.abs(m(k).itd) < 0.05);
	check(`behind: 2 dB or more darker than ahead above 4 kHz (${f1(m('behind').top - m('ahead').top)})`, m('behind').top - m('ahead').top <= -2);
	const occHf = m('hidden').hf - m('ahead').hf;
	const occLf = m('hidden').lf - m('ahead').lf;
	check(`hidden: 10 dB or more down above 2 kHz (${f1(occHf)}), 4 dB more than below 500 Hz (${f1(occLf)}), which is within 9 dB`, occHf <= -10 && occHf - occLf <= -4 && occLf > -9);

	// ---- 2. the scenes ----
	const render = async (scene: Space, only: ['life'] | ['weather'], seconds: number, p = plant) => {
		const o = await sim('renderHero', { only, seed: 7, seconds, scene, plant: p });
		if (errors.length) throw new Error(`the page threw rendering ${scene}: ${errors.join('; ')}`);
		return { L: unpack(o.L), R: unpack(o.R), cues: o.cues };
	};

	// The walk: each paw's ILD against where the fox is.
	const walk = await render('walk', ['life'], 24);
	const open = await render('walk', ['life'], 24, 'open');
	const files = [await wav('walk', walk.L, walk.R), await wav('walk-unhidden', open.L, open.R)];
	const paws: { t: number; u: number; leg: 'front' | 'behind' }[] = [];
	for (const [leg, [t0, t1, u0, u1]] of [
		['front', WALK.front],
		['behind', WALK.behind],
	] as const)
		for (let t = t0; t < t1; t += WALK.stride)
			for (let k = 0; k < 4; k++) {
				const tt = t + k * 0.1;
				paws.push({ t: tt, u: u0 + ((u1 - u0) * (tt - t0)) / (t1 - t0), leg });
			}
	// The fox's bearing from the home view's head: the lateral sine of where the walk puts it (hero-sound-sim `walkAt`).
	const home = homeHead();
	const lat = (t: number) => lateral(spotOf(home, walkAt(t)));
	const H = (x: Float32Array) => band(x, 2000, 8000);
	const Lo = (x: Float32Array) => band(x, 0, 800);
	const W = { hL: H(walk.L), hR: H(walk.R), oL: H(open.L), oR: H(open.R), lL: Lo(walk.L), lR: Lo(walk.R), olL: Lo(open.L), olR: Lo(open.R) };
	const rows = paws.map((p) => {
		const a = p.t;
		const b = p.t + 0.06;
		const hf = db(power(W.hL, a, b) + power(W.hR, a, b));
		const ohf = db(power(W.oL, a, b) + power(W.oR, a, b));
		const lf = db(power(W.lL, a, b) + power(W.lR, a, b));
		const olf = db(power(W.olL, a, b) + power(W.olR, a, b));
		return { ...p, lat: lat(p.t), ild: db(power(W.hL, a, b)) - db(power(W.hR, a, b)), hide: hf - ohf, hideLf: lf - olf };
	});
	const front = rows.filter((x) => x.leg === 'front');
	const leftIld = median(front.filter((x) => x.lat < -0.5).map((x) => x.ild));
	const rightIld = median(front.filter((x) => x.lat > 0.5).map((x) => x.ild));
	console.log(`walk: paws ${rows.length}; front, fox left of 30 deg: median ILD ${f1(leftIld)} dB; right of 30 deg: ${f1(rightIld)} dB`);
	check(`walk: the paws follow the fox: ILD over +3 dB on the left (${f1(leftIld)}), under -3 dB on the right (${f1(rightIld)})`, leftIld > 3 && rightIld < -3);
	const frontSame = Math.max(...front.map((x) => Math.abs(x.hide)));
	check(`walk: in front, nothing hides the paws: the same with occlusion off (largest difference ${f2(frontSame)} dB)`, frontSame < 0.5);
	const hidden = rows.filter((x) => x.leg === 'behind' && x.u >= -4);
	const hideHf = median(hidden.map((x) => x.hide));
	const hideLf = median(hidden.map((x) => x.hideLf));
	console.log(`walk: behind the machine (${hidden.length} paws): above 2 kHz ${f1(hideHf)} dB, below 800 Hz ${f1(hideLf)} dB against occlusion off`);
	check(`walk: behind the machine the paws lose 6 dB or more above 2 kHz (${f1(hideHf)}), 3 dB more than below 800 Hz (${f1(hideLf)})`, hideHf <= -6 && hideHf - hideLf <= -3);

	// The zoom: each sniff's level.
	const zoom = await render('zoom', ['life'], 22);
	files.push(await wav('zoom', zoom.L, zoom.R));
	const sniff = (t: number) => db(power(zoom.L, t, t + 1.2) + power(zoom.R, t, t + 1.2));
	const wide = [1, 4, 19].map(sniff);
	const close = [10, 13].map(sniff);
	console.log(`zoom: sniffs wide ${wide.map(f1).join(', ')} dB; zoomed ${close.map(f1).join(', ')} dB`);
	const gain = Math.min(...close) - Math.max(...wide);
	check(`zoom: the zoomed sniffs 6 dB or more over the wide ones (${f1(gain)})`, gain >= 6);

	// The thunder from the left.
	const th = await render('thunder', ['weather'], 32);
	files.push(await wav('thunder-left', th.L, th.R));
	const tL = H(th.L);
	const tR = H(th.R);
	// Each stroke is heard distance / 343 s after its flash: find its onset (the first 10 ms over -50 dBFS from there).
	const onset = (from: number) => {
		for (let t = from; t < th.L.length / SR - 0.01; t += 0.01) if (db(power(th.L, t, t + 0.01) + power(th.R, t, t + 0.01)) > -50) return t;
		return Number.NaN;
	};
	const [[rollAt, rollM], [crackAt, crackM]] = THUNDER;
	const roll = onset(rollAt + rollM / 343 - 0.5);
	const crack = onset(crackAt + crackM / 343 - 0.5);
	console.log(`thunder: the far roll heard at ${f2(roll)} s (${f2(rollAt + rollM / 343)} expected), the crack at ${f2(crack)} s (${f2(crackAt + crackM / 343)})`);
	const crackIld = db(power(tL, crack, crack + 0.4)) - db(power(tR, crack, crack + 0.4));
	// (Above the roll's lows, which reach both ears as one field: space.ts `Bed`.)
	const crackItd = lagMs(band(th.L, 600, 1500), band(th.R, 600, 1500), crack, crack + 0.4);
	const rollIld = db(power(th.L, roll, roll + 8)) - db(power(th.R, roll, roll + 8));
	console.log(`thunder: crack ILD ${f1(crackIld)} dB, right ear ${f2(crackItd)} ms late; far roll ${f1(rollIld)} dB left over right`);
	check(`thunder: the crack from the left: 4 dB or more louder there above 2 kHz (${f1(crackIld)}), the left ear first (${f2(crackItd)} ms)`, crackIld >= 4 && crackItd > 0.1);
	check(`thunder: the far roll leans left (${f1(rollIld)} dB)`, rollIld > 0.5);

	// A picture of the walk: each paw's ILD and what hiding took, over the fox's way.
	const svg = picture(rows);
	const img = join(out, 'walk-paws.svg');
	await Bun.write(img, svg);
	console.log(`wrote ${[...files, img].join('\n      ')}`);
} finally {
	await browser.close();
}

function picture(rows: { t: number; ild: number; hide: number; lat: number }[]): string {
	const w = 960;
	const h = 360;
	const x = (t: number) => 50 + (t / 24) * (w - 70);
	const y = (d: number) => h / 2 - d * 6;
	const dots = (k: 'ild' | 'hide', fill: string) => rows.map((r) => `<circle cx="${x(r.t).toFixed(1)}" cy="${y(r[k]).toFixed(1)}" r="2.5" fill="${fill}"/>`).join('');
	const lat = rows.map((r, i) => `${i ? 'L' : 'M'}${x(r.t).toFixed(1)},${y(r.lat * 20).toFixed(1)}`).join('');
	const grid = [-20, -10, 0, 10, 20].map((d) => `<line x1="50" x2="${w - 20}" y1="${y(d)}" y2="${y(d)}" stroke="#333"/><text x="44" y="${y(d) + 4}" fill="#999" font-size="11" text-anchor="end">${d}</text>`).join('');
	return `<svg xmlns="http://www.w3.org/2000/svg" width="${w}" height="${h}" font-family="sans-serif"><rect width="100%" height="100%" fill="#111"/>${grid}<path d="${lat}" stroke="#777" fill="none" stroke-dasharray="4 3"/>${dots('ild', '#6cf')}${dots('hide', '#f96')}<text x="60" y="20" fill="#ddd" font-size="13">walk.wav, each paw: ILD 2-8 kHz, dB left over right (blue); loss above 2 kHz against occlusion off (orange); fox's lateral sine x20 (dashed). Front 0.5-9.5 s, behind the machine 12-22 s.</text></svg>`;
}

const failed = checks.filter(([, ok]) => !ok);
console.log(failed.length ? `FAIL: ${failed.length} of ${checks.length} checks${plant ? ` (planted: ${plant})` : ''}` : `PASS: ${checks.length} checks`);
process.exit(failed.length ? 1 : 0);

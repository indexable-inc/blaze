/**
 * Measures a fox's calls in a mono recording, or in a render of the hero's fox (client/lib/hero/sound.ts `growlOf`,
 * `barkOf`): each call's length, its pitch (the lowest band), its loudest band, how much of it is under 400 Hz, and
 * the rate its growl pulses at. The hero's growl and alarm bark are held to the range real ones measure
 * (fox-voice-reference.json `range`: the literature's measurements and the CC0 recordings measured this way;
 * scripts/fox-voice-check.ts).
 *
 *   bun scripts/fox-voice-measure.ts a.wav b.mp3 ...   # one line per call (decoded by ffmpeg to 48 kHz mono)
 *   bun scripts/fox-voice-measure.ts --fetch           # each recording in fox-voice-reference.json: fetched from its
 *                                                      # preview, its sha256 checked, measured; `measured` rewritten
 *
 * What a call is: the 5 ms level (band-passed 80 Hz..8 kHz) over its loudest less 24 dB and 10 dB over the floor (its 20th percentile), runs closer than 40 ms joined,
 * at least 40 ms long; its length runs between the points 20 dB under its own peak (or 6 dB over the floor). Its pitch is the median, over its
 * 30 ms frames within 12 dB of its peak, of the autocorrelation's first strong peak (60 Hz..2.2 kHz, at least 0.45 of
 * the zero lag); its loudest band the peak of its mean power spectrum (60 Hz..8 kHz, smoothed over 60 Hz); its low
 * share the power under 400 Hz over all of it (60 Hz..8 kHz); its pulse rate the strongest local peak, 12..50 a second, of
 * its 1 ms level's autocorrelation (null under 0.25: not pulsed).
 */
import { createHash } from 'node:crypto';
import { mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';

export type Call = { t: number; dur: number; f0: number | null; peakHz: number; lowShare: number; pulse: number | null; levelDb: number };

const SR = 48000;

function biquad(x: Float32Array, f: number, kind: 'hp' | 'lp'): Float32Array {
	const w = (2 * Math.PI * f) / SR;
	const c = Math.cos(w);
	const a = Math.sin(w) / (2 * Math.SQRT1_2);
	const b0 = kind === 'hp' ? (1 + c) / 2 : (1 - c) / 2;
	const b1 = kind === 'hp' ? -(1 + c) : 1 - c;
	const a0 = 1 + a;
	const k = [b0 / a0, b1 / a0, b0 / a0, (-2 * c) / a0, (1 - a) / a0];
	const y = new Float32Array(x.length);
	let x1 = 0;
	let x2 = 0;
	let y1 = 0;
	let y2 = 0;
	for (let i = 0; i < x.length; i++) {
		const v = k[0] * x[i] + k[1] * x1 + k[2] * x2 - k[3] * y1 - k[4] * y2;
		x2 = x1;
		x1 = x[i];
		y2 = y1;
		y1 = v;
		y[i] = v;
	}
	return y;
}

function levelDb(x: Float32Array, from: number, n: number): number {
	let s = 0;
	for (let j = 0; j < n; j++) s += (x[from + j] ?? 0) ** 2;
	return 10 * Math.log10(s / n + 1e-14);
}

/** In-place radix-2 FFT of (re, im), length a power of two. */
function fft(re: Float64Array, im: Float64Array) {
	const n = re.length;
	for (let i = 1, j = 0; i < n; i++) {
		let bit = n >> 1;
		for (; j & bit; bit >>= 1) j ^= bit;
		j ^= bit;
		if (i < j) {
			[re[i], re[j]] = [re[j], re[i]];
			[im[i], im[j]] = [im[j], im[i]];
		}
	}
	for (let len = 2; len <= n; len <<= 1) {
		const a = (-2 * Math.PI) / len;
		for (let i = 0; i < n; i += len)
			for (let k = 0; k < len / 2; k++) {
				const wr = Math.cos(a * k);
				const wi = Math.sin(a * k);
				const ur = re[i + k];
				const ui = im[i + k];
				const vr = re[i + k + len / 2] * wr - im[i + k + len / 2] * wi;
				const vi = re[i + k + len / 2] * wi + im[i + k + len / 2] * wr;
				re[i + k] = ur + vr;
				im[i + k] = ui + vi;
				re[i + k + len / 2] = ur - vr;
				im[i + k + len / 2] = ui - vi;
			}
	}
}

/** The mean power spectrum of x[a..b) (4096-point Hann frames, hop 1024), per bin of SR/4096 Hz. */
function spectrum(x: Float32Array, a: number, b: number): Float64Array {
	const N = 4096;
	const p = new Float64Array(N / 2);
	let frames = 0;
	for (let s = a; s === a || s + N <= b; s += 1024) {
		const re = new Float64Array(N);
		const im = new Float64Array(N);
		for (let i = 0; i < N; i++) re[i] = (s + i < b ? (x[s + i] ?? 0) : 0) * (0.5 - 0.5 * Math.cos((2 * Math.PI * i) / N));
		fft(re, im);
		for (let i = 0; i < N / 2; i++) p[i] += re[i] ** 2 + im[i] ** 2;
		frames++;
	}
	for (let i = 0; i < p.length; i++) p[i] /= frames;
	return p;
}

function pitchOf(x: Float32Array, at: number): number | null {
	const n = Math.round(0.03 * SR);
	const lo = Math.floor(SR / 2200);
	const hi = Math.ceil(SR / 60);
	let e0 = 0;
	for (let i = 0; i < n; i++) e0 += x[at + i] ** 2;
	if (!(e0 > 0)) return null;
	const r = new Float64Array(hi + 2);
	for (let l = lo - 1; l <= hi + 1; l++) {
		let s = 0;
		for (let i = 0; i < n; i++) s += x[at + i] * (x[at + i + l] ?? 0);
		r[l] = s / e0;
	}
	// The first lag whose correlation is a local peak over 0.45 (the period, not a multiple of it).
	for (let l = lo; l <= hi; l++) if (r[l] > 0.45 && r[l] >= r[l - 1] && r[l] >= r[l + 1]) return SR / l;
	return null;
}

function median(v: number[]): number | null {
	if (!v.length) return null;
	const s = [...v].sort((a, b) => a - b);
	return s[s.length >> 1];
}

/** The calls in `raw` (48 kHz mono). */
export function measure(raw: Float32Array): Call[] {
	const x = biquad(biquad(raw, 80, 'hp'), 8000, 'lp');
	const hop = Math.round(0.005 * SR);
	const env = Array.from({ length: Math.floor(x.length / hop) }, (_, i) => levelDb(x, i * hop, hop));
	const top = Math.max(...env);
	const floor = [...env].sort((a, b) => a - b)[Math.floor(env.length * 0.2)];
	const gate = Math.max(top - 24, floor + 10);
	const runs: [number, number][] = [];
	env.forEach((e, i) => {
		if (e < gate) return;
		const last = runs[runs.length - 1];
		if (last && i - last[1] <= 8) last[1] = i;
		else runs.push([i, i]);
	});
	const calls: Call[] = [];
	for (const [a0, b0] of runs) {
		if ((b0 - a0 + 1) * hop < 0.04 * SR) continue;
		let peak = -1e9;
		for (let i = a0; i <= b0; i++) peak = Math.max(peak, env[i]);
		let a = a0;
		let b = b0;
		const edge = Math.max(peak - 20, floor + 6);
		while (a > 0 && env[a - 1] > edge && env[a - 1] <= env[a] + 3) a--;
		while (b + 1 < env.length && env[b + 1] > edge && env[b + 1] <= env[b] + 3) b++;
		while (env[a] < edge) a++;
		while (env[b] < edge) b--;
		const s0 = a * hop;
		const s1 = (b + 1) * hop;
		const f0s: number[] = [];
		for (let i = a; i <= b; i += 2) if (env[i] > peak - 12) {
			const f = pitchOf(x, i * hop);
			if (f) f0s.push(f);
		}
		const p = spectrum(x, s0, s1);
		const bin = SR / 4096;
		const lo = Math.ceil(60 / bin);
		const hi = Math.floor(8000 / bin);
		let best = lo;
		let bestP = -1;
		let low = 0;
		let all = 0;
		for (let i = lo; i <= hi; i++) {
			let s = 0;
			for (let j = -2; j <= 2; j++) s += p[i + j] ?? 0;
			if (s > bestP) {
				bestP = s;
				best = i;
			}
			all += p[i];
			if (i * bin < 400) low += p[i];
		}
		// The pulse: the 1 ms level's autocorrelation (its mean taken off), 12..50 a second.
		const ms = Math.round(0.001 * SR);
		const lv = Array.from({ length: Math.floor((s1 - s0) / ms) }, (_, i) => Math.sqrt(10 ** (levelDb(x, s0 + i * ms, ms) / 10)));
		const mean = lv.reduce((s, v) => s + v, 0) / (lv.length || 1);
		const d = lv.map((v) => v - mean);
		const r0 = d.reduce((s, v) => s + v * v, 0);
		let pulse: number | null = null;
		let pr = 0.25;
		const ac = (l: number) => {
			let s = 0;
			for (let i = 0; i + l < d.length; i++) s += d[i] * d[i + l];
			return s / (r0 || 1);
		};
		for (let l = Math.round(1000 / 50); l <= Math.round(1000 / 12) && l < d.length / 2; l++) {
			const r = ac(l);
			if (r > pr && r >= ac(l - 1) && r >= ac(l + 1)) {
				pr = r;
				pulse = 1000 / l;
			}
		}
		calls.push({ t: s0 / SR, dur: (s1 - s0) / SR, f0: median(f0s), peakHz: best * bin, lowShare: low / (all || 1), pulse, levelDb: peak });
	}
	return calls;
}

export async function decode(file: string): Promise<Float32Array> {
	const dir = mkdtempSync(join(tmpdir(), 'fox-voice-'));
	try {
		const raw = join(dir, 'x.f32');
		const p = Bun.spawnSync(['ffmpeg', '-v', 'error', '-i', file, '-ac', '1', '-ar', String(SR), '-f', 'f32le', raw], { timeout: 60_000 });
		if (p.exitCode !== 0) throw new Error(`fox-voice-measure: ffmpeg ${file}: ${p.stderr.toString()}`);
		return new Float32Array(await Bun.file(raw).arrayBuffer());
	} finally {
		rmSync(dir, { recursive: true, force: true });
	}
}

/** A range per feature of one kind of call: [low, high], a call inside it on every one. */
export type Range = { dur: [number, number]; f0: [number, number]; peakHz: [number, number]; lowShare: [number, number]; pulse: [number, number] | null };
export type Reference = {
	about: string;
	sources: { id: string; url: string; author: string; title: string; licence: string; preview: string; sha256: string; calls: string; measured?: Call[] }[];
	literature: { cite: string; what: string }[];
	range: { growl: Range; bark: Range };
};
export const readReference = async (): Promise<Reference> => Bun.file(join(import.meta.dir, 'fox-voice-reference.json')).json();

/** Where a call falls outside a range, each named; empty when it is inside on every feature. */
export function outside(c: Call, r: Range): string[] {
	const out: string[] = [];
	const check = (name: string, v: number | null, [a, b]: [number, number], unit = '') => {
		if (v === null || v < a || v > b) out.push(`${name} ${v === null ? 'none' : v.toFixed(unit === 's' ? 3 : unit === '' ? 2 : 0)}${unit} not in ${a}..${b}${unit}`);
	};
	check('length', c.dur, r.dur, 's');
	check('pitch', c.f0, r.f0, ' Hz');
	check('loudest band', c.peakHz, r.peakHz, ' Hz');
	check('share under 400 Hz', c.lowShare, r.lowShare);
	if (r.pulse) check('pulse', c.pulse, r.pulse, '/s');
	return out;
}

export const said = (c: Call) => `${c.dur.toFixed(3)} s, pitch ${c.f0 === null ? 'none' : `${c.f0.toFixed(0)} Hz`}, loudest ${c.peakHz.toFixed(0)} Hz, ${(100 * c.lowShare).toFixed(0)}% under 400 Hz, pulse ${c.pulse === null ? 'none' : `${c.pulse.toFixed(1)}/s`}`;

if (import.meta.main) {
	if (process.argv.includes('--fetch')) {
		const path = join(import.meta.dir, 'fox-voice-reference.json');
		const ref = await readReference();
		for (const s of ref.sources) {
			const r = await fetch(s.preview, { signal: AbortSignal.timeout(30_000) });
			if (!r.ok) throw new Error(`fox-voice-measure: ${s.preview}: HTTP ${r.status}`);
			const bytes = new Uint8Array(await r.arrayBuffer());
			const sha = createHash('sha256').update(bytes).digest('hex');
			if (sha !== s.sha256) throw new Error(`fox-voice-measure: ${s.preview}: sha256 ${sha}, the reference says ${s.sha256}`);
			const dir = mkdtempSync(join(tmpdir(), 'fox-voice-'));
			const f = join(dir, 'x.mp3');
			await Bun.write(f, bytes);
			s.measured = measure(await decode(f));
			rmSync(dir, { recursive: true, force: true });
			console.log(`${s.id}: ${s.measured.length} calls`);
		}
		await Bun.write(path, `${JSON.stringify(ref, null, '\t')}\n`);
	} else
		for (const f of process.argv.slice(2)) for (const c of measure(await decode(f))) console.log(`${f} @${c.t.toFixed(2)}: ${said(c)} (${c.levelDb.toFixed(1)} dB)`);
}

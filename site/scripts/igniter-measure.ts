/**
 * Measures a gas igniter's lighting in a mono recording: the clicks (onsets, length, decay, centroid, bands, ring),
 * their rate and jitter, the hiss under them and the whoomp after them. The hero's igniter (client/lib/hero/sound.ts
 * `igniterOf`, behave.ts `igniter`) is held to the range of real ones measured this way (igniter-reference.json).
 *
 *   bun scripts/igniter-measure.ts a.wav b.mp3 ...   # one line per file (decoded by ffmpeg to 48 kHz mono)
 *   bun scripts/igniter-measure.ts --fetch           # each source in igniter-reference.json: its page's licence checked
 *                                                    # (CC0 or refused), its preview fetched and its sha256 checked,
 *                                                    # measured; `measured` and `range` rewritten. --keep <dir> keeps
 *                                                    # the decoded wavs there.
 *
 * What a click is: over the floor (the 30th percentile of the 2 kHz high-passed 0.5 ms level over 400 ms round it) by
 * 18 dB and up 12 dB within 1.5 ms; its length runs to 20 dB under its peak (or 3 dB over the floor); its centroid and
 * bands are of its first 5 ms; its ring is its 3..30 ms energy (floor taken off) against its first 3 ms, and its
 * tonality the loudest bin of that tail over its median bin (1..16 kHz). Only clicks within 15 dB of the loudest count
 * (a knob, a pan or the flame's pops are quieter). Rate is one over the median gap and jitter the gaps' coefficient of
 * variation, both over gaps under 0.7 s; the hiss is the median click peak over the median level between clicks.
 */
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, rmSync } from 'node:fs';
import { homedir, tmpdir } from 'node:os';
import { join } from 'node:path';
export type Click = { t: number; peakDb: number; lenMs: number; centroid: number; bands: number[]; ringDb: number; tonalDb: number };
export type Lighting = {
	clicks: Click[];
	rate: number | null;
	jitter: number | null;
	hissUnderDb: number | null;
	whoomp: { t: number; attackMs: number; centroid: number; overHissDb: number; underClicksDb: number; lowShare: number } | null;
};

function biquad(x: Float32Array, sr: number, f: number, kind: 'hp' | 'lp', q = Math.SQRT1_2): Float32Array {
	const w = (2 * Math.PI * f) / sr;
	const c = Math.cos(w);
	const a = Math.sin(w) / (2 * q);
	const b0 = kind === 'hp' ? (1 + c) / 2 : (1 - c) / 2;
	const b1 = kind === 'hp' ? -(1 + c) : 1 - c;
	const a0 = 1 + a;
	const k = [b0 / a0, b1 / a0, b0 / a0, (-2 * c) / a0, (1 - a) / a0];
	const y = new Float32Array(x.length);
	let x1 = 0, x2 = 0, y1 = 0, y2 = 0;
	for (let i = 0; i < x.length; i++) {
		const v = k[0] * x[i] + k[1] * x1 + k[2] * x2 - k[3] * y1 - k[4] * y2;
		x2 = x1; x1 = x[i]; y2 = y1; y1 = v; y[i] = v;
	}
	return y;
}
const filt = (x: Float32Array, sr: number, f: number, kind: 'hp' | 'lp') => biquad(biquad(x, sr, f, kind), sr, f, kind);

/** RMS in dB over hops of `hop` samples. */
function envDb(x: Float32Array, hop: number): Float64Array {
	const n = Math.floor(x.length / hop);
	const e = new Float64Array(n);
	for (let i = 0; i < n; i++) {
		let s = 0;
		for (let j = 0; j < hop; j++) s += x[i * hop + j] ** 2;
		e[i] = 10 * Math.log10(s / hop + 1e-14);
	}
	return e;
}

/** Power spectrum (radix-2 FFT) of x[from..from+len) with a Hann window, zero-padded to n. */
function power(x: Float32Array, from: number, len: number, n: number): Float64Array {
	const re = new Float64Array(n);
	const im = new Float64Array(n);
	for (let i = 0; i < len && from + i < x.length; i++) if (from + i >= 0) re[i] = x[from + i] * (0.5 - 0.5 * Math.cos((2 * Math.PI * (i + 0.5)) / len));
	for (let i = 1, j = 0; i < n; i++) {
		let bit = n >> 1;
		for (; j & bit; bit >>= 1) j ^= bit;
		j ^= bit;
		if (i < j) { [re[i], re[j]] = [re[j], re[i]]; [im[i], im[j]] = [im[j], im[i]]; }
	}
	for (let size = 2; size <= n; size <<= 1) {
		const ang = (-2 * Math.PI) / size;
		for (let i = 0; i < n; i += size)
			for (let k = 0; k < size / 2; k++) {
				const wr = Math.cos(ang * k), wi = Math.sin(ang * k);
				const a = i + k, b = a + size / 2;
				const tr = re[b] * wr - im[b] * wi, ti = re[b] * wi + im[b] * wr;
				re[b] = re[a] - tr; im[b] = im[a] - ti; re[a] += tr; im[a] += ti;
			}
	}
	const p = new Float64Array(n / 2);
	for (let i = 0; i < n / 2; i++) p[i] = re[i] ** 2 + im[i] ** 2;
	return p;
}
const median = (a: number[]) => { const s = [...a].sort((p, q) => p - q); return s.length ? s[Math.floor(s.length / 2)] : NaN; };
const pct = (a: ArrayLike<number>, q: number) => { const s = Array.from(a).sort((p, r) => p - r); return s[Math.min(s.length - 1, Math.floor(q * s.length))]; };

/** Band edges (Hz) of `Click.bands`: the share of the click's first 5 ms of energy in each. */
export const BANDS = [0, 500, 2000, 6000, 24000];

/**
 * `within`: look for clicks only between these seconds. `near`: keep only clicks whose onset is within 6 ms of one of
 * these instants (a render's told ticks: the scene's other sounds, an ember or a key, are not the igniter).
 */
export function measure(x: Float32Array, sr: number, o: { over?: number; within?: [number, number]; near?: readonly number[] } = {}): Lighting {
	const hop = Math.round(sr / 2000); // 0.5 ms
	const hp = filt(x, sr, 2000, 'hp');
	const e = envDb(hp, hop);
	// The floor: the 30th percentile of the 0.5 ms level over the 400 ms round each hop.
	const W = 400;
	const floor = new Float64Array(e.length);
	for (let i = 0; i < e.length; i += 20) {
		const v = pct(e.subarray(Math.max(0, i - W), Math.min(e.length, i + W)), 0.3);
		for (let j = i; j < Math.min(e.length, i + 20); j++) floor[j] = v;
	}
	const over = o.over ?? 18;
	const clicks: Click[] = [];
	const lo = o.within ? Math.floor((o.within[0] * sr) / hop) : 3;
	const hi = o.within ? Math.min(e.length - 80, Math.ceil((o.within[1] * sr) / hop)) : e.length - 80;
	for (let i = Math.max(3, lo); i < hi; i++) {
		// An onset: over the floor by `over` dB, and up 12 dB within 1.5 ms (the crack's near-instant rise).
		if (!(e[i] > floor[i] + over && e[i] - e[i - 3] > 12)) continue;
		let pk = i;
		for (let j = i; j < i + 6; j++) if (e[j] > e[pk]) pk = j;
		const peak = e[pk];
		let end = pk;
		while (end < pk + 200 && e[end] > Math.max(peak - 20, floor[pk] + 3)) end++;
		const lenMs = ((end - i) * hop * 1000) / sr;
		const s0 = i * hop - Math.round(0.0005 * sr);
		const head = power(x, s0, Math.round(0.005 * sr), 1024);
		let tot = 0, wsum = 0;
		const bands = BANDS.slice(1).map(() => 0);
		for (let k = 2; k < head.length; k++) {
			const f = (k * sr) / 1024;
			tot += head[k]; wsum += head[k] * f;
			const b = BANDS.findIndex((edge, n) => f >= edge && f < BANDS[n + 1]);
			if (b >= 0) bands[b] += head[k];
		}
		// The ring: what the 3..30 ms after the onset hold over the floor, against the first 3 ms; and how peaked the
		// tail's spectrum is (its loudest bin over its median, dB): a ringing click has a loud, tonal tail.
		const s = (a: number, b: number) => { let v = 0; for (let j = i * hop + Math.round(a * sr); j < i * hop + Math.round(b * sr); j++) v += hp[j] ** 2; return v; };
		const fl = 10 ** (floor[pk] / 10);
		const tail = Math.max(1e-14, s(0.003, 0.03) - fl * 0.027 * sr);
		const ringDb = 10 * Math.log10(tail / Math.max(1e-14, s(0, 0.003)));
		const tp = power(x, i * hop + Math.round(0.003 * sr), Math.round(0.027 * sr), 2048);
		const band = Array.from(tp.subarray(Math.round((1000 * 2048) / sr), Math.round((16000 * 2048) / sr)));
		const tonalDb = 10 * Math.log10(Math.max(...band) / median(band));
		clicks.push({ t: (i * hop) / sr, peakDb: peak, lenMs, centroid: wsum / tot, bands: bands.map((b) => b / tot), ringDb, tonalDb });
		i = pk + Math.round((0.06 * sr) / hop); // 60 ms refractory
	}
	if (o.near) {
		const near = o.near;
		for (let k = clicks.length - 1; k >= 0; k--) if (!near.some((t) => Math.abs(clicks[k].t - t) < 0.006)) clicks.splice(k, 1);
	}
	// The igniter's own clicks: within 15 dB of the loudest (a knob, a pan or the flame's pops are quieter).
	const top = Math.max(...clicks.map((c) => c.peakDb));
	for (let k = clicks.length - 1; k >= 0; k--) if (clicks[k].peakDb < top - 15) clicks.splice(k, 1);
	// Rate and jitter: over runs (gaps under 0.7 s).
	const gaps: number[] = [];
	for (let k = 1; k < clicks.length; k++) { const g = clicks[k].t - clicks[k - 1].t; if (g < 0.7) gaps.push(g); }
	const mg = gaps.reduce((a, b) => a + b, 0) / (gaps.length || 1);
	const sd = Math.sqrt(gaps.reduce((a, b) => a + (b - mg) ** 2, 0) / (gaps.length || 1));
	const rate = gaps.length >= 2 ? 1 / median(gaps) : null;
	const jitter = gaps.length >= 2 ? sd / mg : null;
	// The hiss under the clicks: the 2..12 kHz level between clicks (median over the run), against the clicks' median peak.
	let hissUnderDb: number | null = null;
	if (clicks.length >= 2) {
		const between: number[] = [];
		for (let k = 1; k < clicks.length; k++) {
			if (clicks[k].t - clicks[k - 1].t >= 0.7) continue;
			for (let j = Math.ceil(((clicks[k - 1].t + 0.04) * sr) / hop); j < Math.floor(((clicks[k].t - 0.005) * sr) / hop); j++) between.push(e[j]);
		}
		if (between.length) hissUnderDb = median(clicks.map((c) => c.peakDb)) - median(between);
	}
	// The whoomp: the loudest rise of the under-400 Hz level (20 ms RMS) in the 2.5 s after the last click, its attack
	// (10% to 90% of the rise in power), its centroid (100 ms at its peak) and its level over the hiss before it.
	let whoomp: Lighting['whoomp'] = null;
	if (clicks.length) {
		const last = clicks[clicks.length - 1].t;
		const lp = filt(x, sr, 400, 'lp');
		const h2 = Math.round(0.02 * sr);
		const le = envDb(lp, h2);
		const a = Math.floor((last * sr) / h2), b = Math.min(le.length, a + Math.round(2.5 / 0.02));
		const preAt = Math.max(0, Math.floor(((clicks[0].t - 0.05) * sr) / h2));
		const pre = median(Array.from(le.subarray(Math.max(0, preAt - 5), preAt + 1)));
		let pk = a;
		for (let j = a; j < b; j++) if (le[j] > le[pk]) pk = j;
		if (le[pk] > pre + 6) {
			const P = (d: number) => 10 ** (d / 10);
			const p0 = P(pre), p1 = P(le[pk]);
			let s10 = pk, s90 = pk;
			while (s10 > a && P(le[s10]) > p0 + 0.1 * (p1 - p0)) s10--;
			while (s90 > a && P(le[s90]) > p0 + 0.9 * (p1 - p0)) s90--;
			const sp = power(x, pk * h2 - Math.round(0.05 * sr), Math.round(0.1 * sr), 8192);
			let tot = 0, wsum = 0, low = 0;
			for (let k = 2; k < sp.length; k++) { const f = (k * sr) / 8192; tot += sp[k]; wsum += sp[k] * f; if (f < 500) low += sp[k]; }
			// Its level in the 2..12 kHz band's terms is not comparable; say its full-band 100 ms RMS against the clicks' peaks.
			let full = 0;
			for (let j = pk * h2 - Math.round(0.05 * sr); j < pk * h2 + Math.round(0.05 * sr); j++) full += (x[j] ?? 0) ** 2;
			const fullDb = 10 * Math.log10(full / (0.1 * sr) + 1e-14);
			let clickFull = 0;
			for (const c of clicks) { let v = 0; for (let j = Math.round(c.t * sr); j < Math.round((c.t + 0.002) * sr); j++) v += x[j] ** 2; clickFull = Math.max(clickFull, v / (0.002 * sr)); }
			whoomp = { t: (pk * h2) / sr, attackMs: (s90 - s10) * 20, centroid: wsum / tot, overHissDb: le[pk] - pre, underClicksDb: 10 * Math.log10(clickFull) - fullDb, lowShare: low / tot };
		}
	}
	return { clicks, rate, jitter, hissUnderDb, whoomp };
}

/** One recording's numbers: medians over its clicks, then its run's. */
export type Summary = {
	clicks: number;
	lenMs: number | null;
	centroid: number | null;
	tonalDb: number | null;
	ringDb: number | null;
	rate: number | null;
	jitter: number | null;
	hissUnderDb: number | null;
	whoomp: { attackMs: number; centroid: number; lowShare: number; overHissDb: number } | null;
};
/** What a render is held to: each within the reference recordings' [least, most]. */
export const HELD = ['lenMs', 'centroid', 'tonalDb', 'rate', 'jitter', 'hissUnderDb'] as const;
export type Held = (typeof HELD)[number];
export type Range = Record<Held, [number, number]>;

const r2 = (v: number) => Math.round(v * 100) / 100;
export function summarize(m: Lighting): Summary {
	const md = (k: (c: Click) => number) => (m.clicks.length ? r2(median(m.clicks.map(k))) : null);
	const w = m.whoomp;
	return {
		clicks: m.clicks.length,
		lenMs: md((c) => c.lenMs),
		centroid: md((c) => c.centroid),
		tonalDb: md((c) => c.tonalDb),
		ringDb: md((c) => c.ringDb),
		rate: m.rate === null ? null : r2(m.rate),
		jitter: m.jitter === null ? null : r2(m.jitter),
		hissUnderDb: m.hissUnderDb === null ? null : r2(m.hissUnderDb),
		whoomp: w ? { attackMs: w.attackMs, centroid: r2(w.centroid), lowShare: r2(w.lowShare), overHissDb: r2(w.overHissDb) } : null,
	};
}

/** The numbers of `s` outside `range`, each named with its value and the range (empty when all are in). */
export function outside(s: Summary, range: Range): string[] {
	return HELD.flatMap((k) => {
		const v = s[k];
		const [lo, hi] = range[k];
		return v === null ? [`${k}: none measured`] : v < lo || v > hi ? [`${k} ${v} outside [${lo}, ${hi}]`] : [];
	});
}

const ffmpeg = [process.env.FFMPEG, join(homedir(), '.nix-profile/bin/ffmpeg')].find((p) => p && existsSync(p)) ?? Bun.which('ffmpeg');
/** Decodes any audio file to 48 kHz mono float32 with ffmpeg. */
export async function decode(path: string): Promise<{ x: Float32Array; sr: number }> {
	if (!ffmpeg) throw new Error('igniter-measure: no ffmpeg (set $FFMPEG)');
	const p = Bun.spawn([ffmpeg, '-v', 'error', '-i', path, '-ac', '1', '-ar', '48000', '-f', 'f32le', '-'], { stdout: 'pipe', stderr: 'pipe' });
	const timer = setTimeout(() => p.kill(), 60_000);
	const [out, err, code] = await Promise.all([new Response(p.stdout).arrayBuffer(), new Response(p.stderr).text(), p.exited]);
	clearTimeout(timer);
	if (code !== 0) throw new Error(`igniter-measure: ffmpeg on ${path} exited ${code}: ${err.trim()}`);
	return { x: new Float32Array(out), sr: 48000 };
}

/** A recording's entry in igniter-reference.json. `use` is `reference` (its numbers make the range) or `excluded` (`why`). */
export type Source = { id: string; url: string; author: string; title: string; preview: string; sha256: string; use: 'reference' | 'excluded'; why?: string };
export type Reference = { about: string; licence: string; sources: Source[]; measured: Record<string, Summary>; range: Range };
export const REFERENCE = join(import.meta.dir, 'igniter-reference.json');
export const readReference = async (): Promise<Reference> => JSON.parse(await Bun.file(REFERENCE).text());

const CC0 = 'http://creativecommons.org/publicdomain/zero/1.0/';
const UA = { 'user-agent': 'Mozilla/5.0' };
/**
 * Fetches a source's preview after checking its page states CC0, and checks its bytes against `sha256` (filled if empty).
 * `seconds`: how long the preview may take (Freesound's previews come at about 80 kB/s: a long recording's, several
 * MB, needs minutes; thorn-bank.ts).
 */
export async function fetchSource(s: Source, seconds = 30): Promise<Uint8Array> {
	const page = await (await fetch(s.url, { headers: UA, signal: AbortSignal.timeout(20_000) })).text();
	const lic = page.match(/title="Go to the full license text" href="([^"]+)"/)?.[1];
	if (lic !== CC0) throw new Error(`igniter-measure: ${s.url} states licence ${lic ?? '(none found)'}, not CC0`);
	const res = await fetch(s.preview, { headers: UA, signal: AbortSignal.timeout(seconds * 1000) });
	if (!res.ok) throw new Error(`igniter-measure: ${s.preview}: HTTP ${res.status}`);
	const bytes = new Uint8Array(await res.arrayBuffer());
	const sha = createHash('sha256').update(bytes).digest('hex');
	if (s.sha256 && s.sha256 !== sha) throw new Error(`igniter-measure: ${s.preview} has sha256 ${sha}, igniter-reference.json says ${s.sha256}`);
	s.sha256 = sha;
	return bytes;
}

if (import.meta.main) {
	const args = process.argv.slice(2);
	if (args[0] === '--fetch') {
		const keepAt = args.indexOf('--keep');
		const keep = keepAt >= 0 ? args[keepAt + 1] : undefined;
		const dir = keep ?? mkdtempSync(join(tmpdir(), 'igniter-'));
		const ref = await readReference();
		const measured: Record<string, Summary> = {};
		for (const s of ref.sources) {
			const at = join(dir, `${s.id}.mp3`);
			await Bun.write(at, await fetchSource(s));
			measured[s.id] = summarize(measure((await decode(at)).x, 48000));
			console.log(s.id.padEnd(7), s.use.padEnd(9), JSON.stringify(measured[s.id]));
		}
		const refs = ref.sources.filter((s) => s.use === 'reference').map((s) => measured[s.id]);
		const range = Object.fromEntries(
			HELD.map((k) => {
				const v = refs.map((m) => m[k]).filter((x): x is number => x !== null);
				return [k, [Math.min(...v), Math.max(...v)]];
			}),
		) as Range;
		await Bun.write(REFERENCE, `${JSON.stringify({ ...ref, measured, range }, null, '\t')}\n`);
		console.log('range', JSON.stringify(range));
		if (!keep) rmSync(dir, { recursive: true, force: true });
	} else
		for (const f of args) {
			const s = summarize(measure((await decode(f)).x, 48000));
			console.log(f.split('/').pop()?.padEnd(16), JSON.stringify(s));
		}
}

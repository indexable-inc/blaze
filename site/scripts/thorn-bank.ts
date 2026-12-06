/**
 * Cuts static/sound/thorn.wav, the fox's yelp and whimper in the thorn scene (client/lib/hero/sound.ts `THORN_BANK`),
 * from two CC0 recordings of red foxes calling at night, their Freesound HQ previews, licences and sha256s checked as
 * thorn-reference.json states them (igniter-measure.ts `fetchSource`): the yelp from Simon Spiers's "Fox Cry.wav"
 * (https://freesound.org/people/Simon%20Spiers/sounds/431302/: a vixen's short cry, its last call, the cleanest), the
 * whimper from zybil's "Foxes crying at night in Brockley" (https://freesound.org/people/zybil/sounds/267958/: a
 * thin whine held at 1.75 kHz that falls to 1.45 kHz, the one long call with no bird over it).
 *
 *   bun scripts/thorn-bank.ts
 *
 * The bank, 48 kHz 16-bit mono: the yelp in its slot from `THORN_BANK.yelp.at`, the whimper in its own; each found as
 * the first 2 ms in its window (`CUTS`) within 20 dB of the window's loudest, cut from `pre` before that, band-passed
 * (600 Hz to 7 kHz, 24 dB an octave under, 12 over: the street's hum and the recorder's rumble gone, the calls kept),
 * faded in over `fadeIn` and out over its slot's last `fadeOut`, and scaled to a peak of 0.9 (the page sets the
 * level: sound.ts `THORN_LEVEL`).
 *
 * `readThornBank` hands the renders (hero-sound-render.ts, hero-ui-sound-render.ts, fox-voice-check.ts) the same bytes
 * the page fetches.
 */
import { mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { THORN_BANK as B } from '../client/lib/hero/sound';
import { decode, fetchSource, type Source } from './igniter-measure';

export const BANK = join(import.meta.dir, '../static/sound/thorn.wav');
const REFERENCE = join(import.meta.dir, 'thorn-reference.json');
type Reference = { about: string; licence: string; sources: Source[] };

/** Where each call is looked for in its recording (s), and how it is cut. */
const CUTS = {
	yelp: { id: '431302', from: 43.3, to: 43.8, pre: 0.01, fadeIn: 0.004, fadeOut: 0.2 },
	whimper: { id: '267958', from: 162.0, to: 163.0, pre: 0.02, fadeIn: 0.04, fadeOut: 0.35 },
} as const;

/** static/sound/thorn.wav as base64 (for a page.evaluate). */
export async function readThornBank(): Promise<string> {
	return Buffer.from(await Bun.file(BANK).arrayBuffer()).toString('base64');
}

/** Fetches a source (licence and sha256 checked) and decodes it at 48 kHz mono. squirrel-bank.ts's too. */
export async function load(id: string, sources: Source[]): Promise<Float32Array> {
	const src = sources.find((s) => s.id === id);
	if (!src) throw new Error(`thorn-bank: no source ${id} in the reference's sources`);
	const dir = mkdtempSync(join(tmpdir(), 'bank-'));
	try {
		const mp3 = join(dir, `${id}.mp3`);
		await Bun.write(mp3, await fetchSource(src, 240));
		return (await decode(mp3)).x;
	} finally {
		rmSync(dir, { recursive: true, force: true });
	}
}

/** One RBJ biquad, high- or low-pass at `f` (Q 0.707), run over `x` in place. */
function biquad(x: Float32Array, sr: number, f: number, high: boolean) {
	const w = (2 * Math.PI * f) / sr;
	const al = Math.sin(w) / (2 * Math.SQRT1_2);
	const c = Math.cos(w);
	const a0 = 1 + al;
	const b0 = (high ? (1 + c) / 2 : (1 - c) / 2) / a0;
	const b1 = (high ? -(1 + c) : 1 - c) / a0;
	const a1 = (-2 * c) / a0;
	const a2 = (1 - al) / a0;
	let [x1, x2, y1, y2] = [0, 0, 0, 0];
	for (let i = 0; i < x.length; i++) {
		const y = b0 * x[i] + b1 * x1 + b0 * x2 - a1 * y1 - a2 * y2;
		[x2, x1, y2, y1] = [x1, x[i], y1, y];
		x[i] = y;
	}
}

/** How a call is found in its recording (`from`..`to`, s) and cut; `band` its band-pass, Hz (600 to 7000 by default). */
export type Cut = { id: string; from: number; to: number; pre: number; fadeIn: number; fadeOut: number; band?: readonly [number, number] };

/**
 * The call in `x` cut as `c` says, `len` seconds, band-passed, faded and at a peak of 0.9; and where it was cut from.
 * squirrel-bank.ts cuts its calls by it too.
 */
export function cutCall(x: Float32Array, sr: number, c: Cut, len: number): { y: Float32Array; at: number } {
	// The band-pass over the window and a second either side (or from the recording's start), so the filters have
	// settled where the cut starts.
	const a0 = Math.max(0, c.from - 1);
	const w = x.slice(Math.round(a0 * sr), Math.round((c.to + len + 1) * sr));
	const [lo, hi] = c.band ?? [600, 7000];
	biquad(w, sr, lo, true);
	biquad(w, sr, lo, true);
	biquad(w, sr, hi, false);
	const h = Math.round(0.002 * sr);
	const rms: number[] = [];
	for (let i = Math.round((c.from - a0) * sr); i + h <= Math.round((c.to - a0) * sr); i += h) {
		let s = 0;
		for (let j = i; j < i + h; j++) s += w[j] ** 2;
		rms.push(Math.sqrt(s / h));
	}
	const loud = Math.max(...rms);
	const onset = c.from + (rms.findIndex((r) => r > loud / 10) * h) / sr;
	const o = Math.round((onset - c.pre - a0) * sr);
	const n = Math.round(len * sr);
	const ramp = (u: number) => 0.5 - 0.5 * Math.cos(Math.PI * Math.min(1, Math.max(0, u)));
	const y = new Float32Array(n);
	let peak = 0;
	for (let i = 0; i < n; i++) {
		const u = i / sr;
		y[i] = w[o + i] * ramp(u / c.fadeIn) * (1 - ramp((u - (len - c.fadeOut)) / c.fadeOut));
		peak = Math.max(peak, Math.abs(y[i]));
	}
	for (let i = 0; i < n; i++) y[i] = (y[i] / peak) * 0.9;
	return { y, at: onset - c.pre };
}

/** Fetches the recordings and writes the bank. */
async function cut() {
	const { sources }: Reference = JSON.parse(await Bun.file(REFERENCE).text());
	const sr = 48000;
	const out = new Float32Array(Math.round((B.whimper.at + B.whimper.len) * sr));
	const said: string[] = [];
	for (const k of ['yelp', 'whimper'] as const) {
		const { y, at } = cutCall(await load(CUTS[k].id, sources), sr, CUTS[k], B[k].len);
		out.set(y, Math.round(B[k].at * sr));
		said.push(`${k} from ${CUTS[k].id} at ${at.toFixed(3)} s`);
	}
	await writeMono(BANK, out, sr);
	console.log(`${BANK}: ${said.join(', ')}; ${(44 + 2 * out.length) / 1000} kB`);
}

/** `out` (-1..1) written to `path` as a 16-bit mono WAV at `sr`. */
export async function writeMono(path: string, out: Float32Array, sr: number) {
	const pcm = new Int16Array(out.length);
	for (let i = 0; i < out.length; i++) pcm[i] = Math.round(out[i] * 32767);
	const head = new DataView(new ArrayBuffer(44));
	const tag = (at: number, s: string) => [...s].forEach((ch, i) => head.setUint8(at + i, ch.charCodeAt(0)));
	tag(0, 'RIFF');
	head.setUint32(4, 36 + pcm.byteLength, true);
	tag(8, 'WAVE');
	tag(12, 'fmt ');
	head.setUint32(16, 16, true);
	head.setUint16(20, 1, true); // PCM
	head.setUint16(22, 1, true); // mono
	head.setUint32(24, sr, true);
	head.setUint32(28, sr * 2, true);
	head.setUint16(32, 2, true);
	head.setUint16(34, 16, true);
	tag(36, 'data');
	head.setUint32(40, pcm.byteLength, true);
	await Bun.write(path, new Blob([head, pcm]));
}

if (import.meta.main) await cut();

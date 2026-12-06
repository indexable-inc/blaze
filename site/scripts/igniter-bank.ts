/**
 * Cuts static/sound/igniter.wav, the hero's igniter (client/lib/hero/sound.ts `IGNITER_BANK`), from two CC0 recordings
 * of gas stoves lit, their Freesound HQ previews, licences and sha256s checked as igniter-reference.json states them
 * (igniter-measure.ts `fetchSource`): the snaps from megashroom's "Gas Stove 170427_1445.wav"
 * (https://freesound.org/people/megashroom/sounds/390159/: short, bright and the least tonal of the clean ones), the
 * catch from C-V's "Gas Stove Ignition 3" (https://freesound.org/people/C-V/sounds/751151/: the clearest catch).
 *
 *   bun scripts/igniter-bank.ts
 *
 * The bank, 48 kHz 16-bit mono: the first `IGNITER_BANK.clicks` clicks of the snaps' recording that do not clip, each
 * in its own `slot` from `pre` before its onset, held 12 ms and faded out by 30 ms (the recording's gas under it gone:
 * the page makes its own); then from 0.03 s after the catch's recording's last click, `catchLen` seconds of the gas
 * taking, faded in over 5 ms and out over its last 0.35 s, as loud against the snaps as it is against its own
 * recording's clicks (their median peaks, above 2 kHz, matched). One gain for all of it (peak 0.9).
 *
 * `readBank` hands the renders (hero-sound-render.ts, hero-ui-sound-render.ts) the same bytes the page fetches, or
 * with a planted bug: `ring` puts back the burner-metal ring an earlier synthesised igniter had (three modes at 3.7,
 * 5.9 and 9.1 kHz), which recordings of real igniters do not have; hero-sound-render.ts --plant ring must then fail.
 */
import { mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { IGNITER_BANK as B } from '../client/lib/hero/sound';
import { decode, fetchSource, measure, readReference, type Source } from './igniter-measure';

const SNAPS = '390159';
const CATCH = '751151';
export const BANK = join(import.meta.dir, '../static/sound/igniter.wav');
export type BankPlant = 'ring';

/** static/sound/igniter.wav as base64 (for a page.evaluate), as it is or with `plant` in it. */
export async function readBank(plant?: BankPlant): Promise<string> {
	const bytes = new Uint8Array(await Bun.file(BANK).arrayBuffer());
	if (plant === 'ring') {
		const v = new DataView(bytes.buffer, bytes.byteOffset);
		const sr = v.getUint32(24, true);
		const at = (i: number) => 44 + 2 * i;
		const n = Math.round(B.slot * sr);
		for (let k = 0; k < B.clicks; k++) {
			const o = Math.round(k * B.slot * sr);
			let peak = 0;
			for (let i = 0; i < n; i++) peak = Math.max(peak, Math.abs(v.getInt16(at(o + i), true)));
			for (let i = Math.round(B.pre * sr); i < n; i++) {
				const u = i / sr - B.pre;
				const ring = [3700, 5900, 9100].reduce((a, f) => a + Math.sin(2 * Math.PI * f * u), 0) / 3;
				const y = v.getInt16(at(o + i), true) + 0.6 * peak * ring * Math.exp(-u / 0.007);
				v.setInt16(at(o + i), Math.max(-32768, Math.min(32767, Math.round(y))), true);
			}
		}
	}
	return Buffer.from(bytes).toString('base64');
}

/** Fetches a source (licence and sha256 checked) and decodes it at 48 kHz mono. */
async function load(id: string, sources: Source[]): Promise<Float32Array> {
	const src = sources.find((s) => s.id === id);
	if (!src) throw new Error(`igniter-bank: igniter-reference.json has no source ${id}`);
	const dir = mkdtempSync(join(tmpdir(), 'igniter-bank-'));
	try {
		const mp3 = join(dir, `${id}.mp3`);
		await Bun.write(mp3, await fetchSource(src));
		return (await decode(mp3)).x;
	} finally {
		rmSync(dir, { recursive: true, force: true });
	}
}
const median = (a: number[]) => [...a].sort((p, q) => p - q)[Math.floor(a.length / 2)];

/** Fetches the recordings and writes the bank. */
async function cut() {
	const { sources } = await readReference();
	const sr = 48000;
	const x = await load(SNAPS, sources);
	const y = await load(CATCH, sources);
	const clean = measure(x, sr).clicks.filter((c) => {
		const a = Math.round((c.t - B.pre) * sr);
		return x.subarray(a, a + Math.round(B.slot * sr)).every((v) => Math.abs(v) < 0.98);
	});
	if (clean.length < B.clicks) throw new Error(`igniter-bank: ${SNAPS} has ${clean.length} clicks that do not clip, IGNITER_BANK wants ${B.clicks}`);
	const snaps = clean.slice(0, B.clicks);
	const theirs = measure(y, sr).clicks;
	const last = theirs[theirs.length - 1].t;
	const catchGain = 10 ** ((median(snaps.map((c) => c.peakDb)) - median(theirs.map((c) => c.peakDb))) / 20);

	const out = new Float32Array(Math.round((B.catchAt + B.catchLen) * sr));
	const ramp = (u: number) => 0.5 - 0.5 * Math.cos(Math.PI * Math.min(1, Math.max(0, u)));
	snaps.forEach((c, k) => {
		const a = Math.round((c.t - B.pre) * sr);
		const o = Math.round(k * B.slot * sr);
		for (let i = 0; i < Math.round(B.slot * sr); i++) {
			const u = i / sr;
			out[o + i] = x[a + i] * ramp(u / 0.0005) * (u < 0.012 ? 1 : 1 - ramp((u - 0.012) / 0.018));
		}
	});
	const ca = Math.round((last + 0.03) * sr);
	const co = Math.round(B.catchAt * sr);
	for (let i = 0; i < out.length - co; i++) {
		const u = i / sr;
		out[co + i] = (y[ca + i] ?? 0) * catchGain * ramp(u / 0.005) * (1 - ramp((u - (B.catchLen - 0.35)) / 0.35));
	}

	let peak = 0;
	for (const v of out) peak = Math.max(peak, Math.abs(v));
	const pcm = new Int16Array(out.length);
	for (let i = 0; i < out.length; i++) pcm[i] = Math.round((out[i] / peak) * 0.9 * 32767);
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
	await Bun.write(BANK, new Blob([head, pcm]));
	const at = snaps.map((c) => c.t.toFixed(3));
	console.log(`${BANK}: ${SNAPS}'s clicks at ${at.join(', ')} s, ${CATCH}'s catch from ${(last + 0.03).toFixed(3)} s at ${(20 * Math.log10(catchGain)).toFixed(1)} dB; ${(44 + pcm.byteLength) / 1000} kB`);
}

if (import.meta.main) await cut();

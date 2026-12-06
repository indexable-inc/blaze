/**
 * Measuring a 48 kHz stereo render, for the scripts that render the site's sound offline (film-audio-render.ts,
 * hero-sound-render.ts): BS.1770 K-weighting, integrated loudness with its two gates, the loudest 400 ms and 3 s,
 * the sample peak, NaNs, DC, and how the render starts (a click at the start shows as a big first-sample jump in the
 * first 50 ms); and a 16-bit WAV writer.
 */

export const SR = 48000;

/** BS.1770 K-weighting at 48 kHz. */
export function kweight(x: Float32Array): Float64Array {
	const stages = [
		[1.53512485958697, -2.69169618940638, 1.19839281085285, -1.69065929318241, 0.73248077421585],
		[1, -2, 1, -1.99004745483398, 0.99007225036621],
	];
	let y = Float64Array.from(x);
	for (const [b0 = 0, b1 = 0, b2 = 0, a1 = 0, a2 = 0] of stages) {
		const o = new Float64Array(y.length);
		let x1 = 0;
		let x2 = 0;
		let y1 = 0;
		let y2 = 0;
		for (let i = 0; i < y.length; i++) {
			const v = b0 * (y[i] ?? 0) + b1 * x1 + b2 * x2 - a1 * y1 - a2 * y2;
			x2 = x1;
			x1 = y[i] ?? 0;
			y2 = y1;
			y1 = v;
			o[i] = v;
		}
		y = o;
	}
	return y;
}

export type Levels = {
	/** Sample peak, dBFS. */
	peakDb: number;
	/** Integrated loudness (gated at -70 LUFS and 10 LU under the ungated mean), LUFS. */
	lufsI: number;
	/** The loudest 400 ms and 3 s, LUFS. */
	momMax: number;
	shortMax: number;
	/** Samples that are NaN or past 10. */
	nan: number;
	/** The mean of each channel, dBFS (DC). */
	dcDb: number;
	/** The first 50 ms: its RMS (dBFS) and its largest jump between two samples (dBFS). */
	startRmsDb: number;
	startJumpDb: number;
	/** The largest jump between two samples anywhere, dBFS. */
	jumpDb: number;
	/** Momentary loudness every 0.5 s, LUFS. */
	momentary: number[];
};

const db = (x: number) => 20 * Math.log10(Math.max(x, 1e-10));

export function measure(L: Float32Array, R: Float32Array): Levels {
	const n = L.length;
	let peak = 0;
	let nan = 0;
	let sumL = 0;
	let sumR = 0;
	let jump = 0;
	for (let i = 0; i < n; i++) {
		const x = L[i] ?? 0;
		const y = R[i] ?? 0;
		if (!(Math.abs(x) < 10) || !(Math.abs(y) < 10)) {
			nan++;
			continue;
		}
		peak = Math.max(peak, Math.abs(x), Math.abs(y));
		sumL += x;
		sumR += y;
		if (i > 0) jump = Math.max(jump, Math.abs(x - (L[i - 1] ?? 0)), Math.abs(y - (R[i - 1] ?? 0)));
	}
	const head = Math.min(n, Math.round(0.05 * SR));
	let e = 0;
	let startJump = Math.max(Math.abs(L[0] ?? 0), Math.abs(R[0] ?? 0));
	for (let i = 0; i < head; i++) {
		e += (L[i] ?? 0) ** 2 + (R[i] ?? 0) ** 2;
		if (i > 0) startJump = Math.max(startJump, Math.abs((L[i] ?? 0) - (L[i - 1] ?? 0)), Math.abs((R[i] ?? 0) - (R[i - 1] ?? 0)));
	}
	const kl = kweight(L);
	const kr = kweight(R);
	const cum = new Float64Array(n + 1);
	for (let i = 0; i < n; i++) cum[i + 1] = (cum[i] ?? 0) + (kl[i] ?? 0) ** 2 + (kr[i] ?? 0) ** 2;
	const ms = (x: number, y: number) => ((cum[y] ?? 0) - (cum[x] ?? 0)) / (y - x);
	const lufs = (m: number) => -0.691 + 10 * Math.log10(m + 1e-20);
	const blk = Math.round(0.4 * SR);
	const blocks: number[] = [];
	for (let x = 0; x + blk <= n; x += Math.round(0.1 * SR)) blocks.push(ms(x, x + blk));
	const g1 = blocks.filter((m) => lufs(m) > -70);
	const m1 = g1.reduce((p, q) => p + q, 0) / Math.max(1, g1.length);
	const g2 = g1.filter((m) => lufs(m) > lufs(m1) - 10);
	const lufsI = g2.length ? lufs(g2.reduce((p, q) => p + q, 0) / g2.length) : -99;
	let momMax = -99;
	let shortMax = -99;
	const momentary: number[] = [];
	for (let x = 0; x + blk <= n; x += Math.round(0.1 * SR)) momMax = Math.max(momMax, lufs(ms(x, x + blk)));
	for (let x = 0; x + blk <= n; x += Math.round(0.5 * SR)) momentary.push(+lufs(ms(x, x + blk)).toFixed(1));
	for (let x = 0; x + 3 * SR <= n; x += Math.round(0.5 * SR)) shortMax = Math.max(shortMax, lufs(ms(x, x + 3 * SR)));
	return {
		peakDb: db(peak),
		lufsI,
		momMax,
		shortMax,
		nan,
		dcDb: db(Math.max(Math.abs(sumL), Math.abs(sumR)) / Math.max(1, n)),
		startRmsDb: db(Math.sqrt(e / Math.max(1, 2 * head))),
		startJumpDb: db(startJump),
		jumpDb: db(jump),
		momentary,
	};
}

/** A 16-bit stereo WAV at 48 kHz. */
export function wav16(L: Float32Array, R: Float32Array): Uint8Array {
	const n = L.length;
	const v = new DataView(new ArrayBuffer(44 + n * 4));
	const str = (o: number, s: string) => {
		for (let i = 0; i < s.length; i++) v.setUint8(o + i, s.charCodeAt(i));
	};
	str(0, 'RIFF');
	v.setUint32(4, 36 + n * 4, true);
	str(8, 'WAVE');
	str(12, 'fmt ');
	v.setUint32(16, 16, true);
	v.setUint16(20, 1, true);
	v.setUint16(22, 2, true);
	v.setUint32(24, SR, true);
	v.setUint32(28, SR * 4, true);
	v.setUint16(32, 4, true);
	v.setUint16(34, 16, true);
	str(36, 'data');
	v.setUint32(40, n * 4, true);
	for (let i = 0; i < n; i++) {
		v.setInt16(44 + i * 4, Math.max(-1, Math.min(1, L[i] ?? 0)) * 32767, true);
		v.setInt16(46 + i * 4, Math.max(-1, Math.min(1, R[i] ?? 0)) * 32767, true);
	}
	return new Uint8Array(v.buffer);
}

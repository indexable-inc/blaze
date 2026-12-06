/**
 * Cuts static/sound/squirrel.wav, the home page scene's red squirrel (client/lib/hero/sound.ts `SQUIRREL_BANK`), from
 * two CC0 recordings, their Freesound HQ previews, licences and sha256s checked as squirrel-reference.json states them
 * (igniter-measure.ts `fetchSource`): the scold and the chatter from philberts's "Red_Squirrel_chatter.wav"
 * (https://freesound.org/people/philberts/sounds/111393/: a red squirrel's long rattle from 1.6 s, then single chucks), the
 * crack from rolle Andersson's "ckracking a hazelnut stereo.wav" (https://freesound.org/people/rolle%20Andersson/sounds/371544/:
 * the shell's crack, then the bits of it crunched).
 *
 *   bun scripts/squirrel-bank.ts
 *
 * The bank, 48 kHz 16-bit mono, each in its slot: cut as thorn-bank.ts `cutCall` cuts (from just before the onset in
 * its window, band-passed, faded, a peak of 0.9; the page sets the level: sound.ts `SQUIRREL_LEVEL`). The calls are
 * band-passed 2 to 12 kHz (the squirrel's rattle and chucks are 4 to 16 kHz; the morning's birds and the street under
 * 2 kHz go), the nut 700 Hz to 12 kHz.
 *
 * `readSquirrelBank` hands the renders the same bytes the page fetches.
 */
import { join } from 'node:path';
import { SQUIRREL_BANK as B } from '../client/lib/hero/sound';
import type { Source } from './igniter-measure';
import { type Cut, cutCall, load, writeMono } from './thorn-bank';

export const BANK = join(import.meta.dir, '../static/sound/squirrel.wav');
const REFERENCE = join(import.meta.dir, 'squirrel-reference.json');
type Reference = { about: string; licence: string; sources: Source[] };

/** Where each sound is looked for in its recording (s), and how it is cut. */
const CUTS: Record<keyof typeof B, Cut> = {
	scold: { id: '111393', from: 1.58, to: 1.8, pre: 0.01, fadeIn: 0.004, fadeOut: 0.12, band: [2000, 12000] },
	chatter: { id: '111393', from: 11.1, to: 11.3, pre: 0.01, fadeIn: 0.004, fadeOut: 0.1, band: [2000, 12000] },
	crack: { id: '371544', from: 0.5, to: 0.75, pre: 0.005, fadeIn: 0.002, fadeOut: 0.12, band: [700, 12000] },
};

/** static/sound/squirrel.wav as base64 (for a page.evaluate). */
export async function readSquirrelBank(): Promise<string> {
	return Buffer.from(await Bun.file(BANK).arrayBuffer()).toString('base64');
}

/** Fetches the recordings and writes the bank (and their sha256s into the reference, the first time). */
async function cut() {
	const ref: Reference = JSON.parse(await Bun.file(REFERENCE).text());
	const sr = 48000;
	const keys = Object.keys(B) as (keyof typeof B)[];
	const out = new Float32Array(Math.round(Math.max(...keys.map((k) => B[k].at + B[k].len)) * sr));
	const said: string[] = [];
	const got = new Map<string, Float32Array>();
	for (const k of keys) {
		const c = CUTS[k];
		const x = got.get(c.id) ?? (await load(c.id, ref.sources));
		got.set(c.id, x);
		const { y, at } = cutCall(x, sr, c, B[k].len);
		out.set(y, Math.round(B[k].at * sr));
		said.push(`${k} from ${c.id} at ${at.toFixed(3)} s`);
	}
	await writeMono(BANK, out, sr);
	await Bun.write(REFERENCE, `${JSON.stringify(ref, null, '\t')}\n`);
	console.log(`${BANK}: ${said.join(', ')}; ${(44 + 2 * out.length) / 1000} kB`);
}

if (import.meta.main) await cut();

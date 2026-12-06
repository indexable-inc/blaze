/**
 * The proof that the home page's picture goes above white where it should and only there (engine.ts `create`, the
 * extended-range canvas; shaders.wgsl.ts `HDR`): the frame of a near lightning stroke and an ordinary frame of the same
 * storm, each drawn with the range on and read back as it went to the canvas (engine.ts `Engine.grabNext`), and the
 * stroke's frame again with the range off. It fails (exit 1) if the canvas did not take the range, if the stroke's
 * frame does not reach past the fire's lift (the bolt's core is HDR.bolt times paper white, the fire's HDR.fire), if the
 * ordinary frame does, or if the range-off frame goes above white at all. It prints what the browser said of the
 * screen (`dynamic-range: high`, `color-gamut: p3`) and the canvas it got: headless Chrome takes the range's canvas
 * whatever the screen, so this proves the page's side, not a screen's.
 *
 *   bun scripts/hero-hdr-check.ts
 *   bun scripts/hero-hdr-check.ts --plant    the stroke's frame drawn as an ordinary one (no bolt): must FAIL
 *
 * Needs Google Chrome with WebGPU (the Mac).
 */
import { join } from 'node:path';
import '../client/lib/hero/engine';
import { HDR } from '../client/lib/hero/shaders.wgsl';
import { strikesAt } from '../client/lib/hero/sky';
import { inChrome } from './hero-chrome';

const site = join(import.meta.dir, '..');
const plant = process.argv.includes('--plant');

// The first near stroke of the held storm (seed 1), a few ms into it, and a calm moment of the same storm.
const seen = [...new Map(Array.from({ length: 50 }, (_, i) => strikesAt(i * 4, { seed: 1, origin: 0, force: 'storm' })).flat().map((s) => [s.at, s])).values()];
const near = seen.filter((s) => s.distance < 900).sort((a, b) => a.at - b.at)[0];
if (!near) throw new Error('hero-hdr-check: no near stroke in the held storm\'s first 200 s (seed 1)');
const quiet = near.at - 3;

type Arg = { name: string; time: number; hdr: 'on' | 'off' };
const args: Arg[] = [
	{ name: 'stroke, range on', time: plant ? quiet : near.at + 0.008, hdr: 'on' },
	{ name: 'ordinary, range on', time: quiet, hdr: 'on' },
	{ name: 'stroke, range off', time: near.at + 0.008, hdr: 'off' },
];
type Got = string | { max: number; over: number; space: string; format: string; high: boolean; p3: boolean };
const entry = `import { still, stillShown, stillDone } from '${join(site, 'client/lib/hero/mount.ts')}';
window.__run = async (a) => {
	const canvas = document.createElement('canvas');
	document.body.append(canvas);
	const err = await still(canvas, { phone: false, width: 1200, height: 675, time: a.time, weather: 'storm', seed: 1, hdr: a.hdr, peak: true });
	if (err) return err;
	const p = stillShown()?.peak;
	if (!p) return 'no peak read';
	const got = await p;
	await stillDone();
	canvas.remove();
	return { ...got, high: matchMedia('(dynamic-range: high)').matches, p3: matchMedia('(color-gamut: p3)').matches };
};`;

const enc = (x: number) => x ** (1 / 2.2);
const fire = enc(HDR.fire);
const rows: { name: string; max: number; over: number; space: string; format: string; ok: boolean; why: string }[] = [];
let screen = '';
await inChrome<Arg, Got>('hero-hdr-check', entry, args, (a, got) => {
	if (typeof got === 'string') throw new Error(`hero-hdr-check: ${a.name}: ${got}`);
	screen = `dynamic-range high ${got.high}, color-gamut p3 ${got.p3}`;
	const on = a.hdr === 'on';
	let ok: boolean;
	let why: string;
	if (on && got.format !== 'rgba16float') [ok, why] = [false, `the canvas is ${got.format}, not rgba16float`];
	else if (a.name.startsWith('stroke') && on) [ok, why] = [got.max > fire * 1.05, `must pass the fire's ${fire.toFixed(2)}`];
	else if (on) [ok, why] = [got.max <= fire * 1.02, `must stay at or under the fire's ${fire.toFixed(2)}`];
	else [ok, why] = [got.max <= 1.0001, 'must stay at or under 1'];
	rows.push({ name: a.name, max: got.max, over: got.over, space: got.space, format: got.format, ok, why });
});

console.log(`hero-hdr-check: near stroke at ${near.at.toFixed(3)} s, ${Math.round(near.distance)} m; ordinary frame ${quiet.toFixed(2)} s; browser: ${screen}`);
for (const r of rows) console.log(`  ${r.ok ? 'ok  ' : 'FAIL'} ${r.name}: ${r.format} ${r.space}, brightest channel ${r.max.toFixed(3)} (encoded; ${(r.max ** 2.2).toFixed(2)}x paper white), ${(r.over * 100).toFixed(3)}% of pixels above white; ${r.why}`);
const failed = rows.some((r) => !r.ok);
console.log(`hero-hdr-check: ${failed ? 'FAILED' : 'passed'}`);
process.exit(failed ? 1 : 0);

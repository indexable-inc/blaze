// Drives one chapter of the film with a scripted pointer and reports what the place answered: the reticle's state
// over time, the hint, and the `film_interact` events the page sent (client/lib/track.ts), plus two screenshots.
//
//   bun scripts/film-poke.ts --chapter 4 --to 0.5,0.38 [--url http://localhost:8799/blaze/] [--wait 9]
//                            [--down] [--out <dir>]
//
// It opens `#watch-<chapter>` at 1440x900, holds the pointer at the centre for --wait seconds (the chapter lands and
// plays), then glides it to --to (fractions of the picture, x from the left, y from the top) over 0.4 s, pressed
// with --down. Writes <out>/poke-<chapter>-hot.jpg 0.25 s after arriving and <out>/poke-<chapter>.jpg 1.5 s later,
// then prints JSON: `reticle` (each class change, ms after the glide began), `hint`, and `interact` (the
// film_interact events, flushed by a pagehide).
import { chromium } from 'playwright-core';
import { mkdir } from 'node:fs/promises';

const arg = (name: string) => {
	const i = process.argv.indexOf(`--${name}`);
	return i < 0 ? undefined : process.argv[i + 1];
};
const url = arg('url') ?? 'http://localhost:8799/blaze/';
const chapter = Number(arg('chapter') ?? 0);
const [fx, fy] = (arg('to') ?? '0.5,0.5').split(',').map(Number) as [number, number];
const wait = Number(arg('wait') ?? 9);
const press = process.argv.includes('--down');
const out = arg('out') ?? `${process.env.TMPDIR ?? '/tmp'}/film-poke`;
await mkdir(out, { recursive: true });

type W = { __beacons: string[]; __cls: string[]; __t0: number };
const b = await chromium.launch({
	executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',
	headless: true,
	args: ['--enable-unsafe-webgpu', '--enable-features=Vulkan,WebGPU', '--use-angle=metal', '--ignore-gpu-blocklist'],
});
try {
	const p = await (await b.newContext({ viewport: { width: 1440, height: 900 }, deviceScaleFactor: 1 })).newPage();
	await p.addInitScript(() => {
		const w = window as unknown as W;
		w.__beacons = [];
		const send = navigator.sendBeacon.bind(navigator);
		navigator.sendBeacon = (u, d) => {
			if (d instanceof Blob) void d.text().then((t) => w.__beacons.push(t));
			return send(u, d);
		};
	});
	await p.goto(`${url}#watch-${chapter}`, { waitUntil: 'load', timeout: 120_000 });
	await p.mouse.move(720, 450);
	await p.waitForTimeout(wait * 1000);
	await p.evaluate(() => {
		const w = window as unknown as W;
		w.__cls = [];
		w.__t0 = performance.now();
		const r = document.querySelector('.film-reticle');
		if (r) new MutationObserver(() => w.__cls.push(`${Math.round(performance.now() - w.__t0)} ${r.className}`)).observe(r, { attributes: true, attributeFilter: ['class'] });
	});
	if (press) await p.mouse.down();
	for (let i = 1; i <= 10; i++) {
		await p.mouse.move(720 + (fx * 1440 - 720) * (i / 10), 450 + (fy * 900 - 450) * (i / 10));
		await p.waitForTimeout(40);
	}
	await p.waitForTimeout(250);
	await p.screenshot({ path: `${out}/poke-${chapter}-hot.jpg`, type: 'jpeg', quality: 80 });
	await p.waitForTimeout(1500);
	await p.screenshot({ path: `${out}/poke-${chapter}.jpg`, type: 'jpeg', quality: 80 });
	if (press) await p.mouse.up();
	const hint = await p.evaluate(() => document.querySelector('.film-hint')?.textContent ?? null);
	await p.evaluate(() => dispatchEvent(new Event('pagehide')));
	await p.waitForTimeout(300);
	const w = await p.evaluate(() => {
		const w = window as unknown as W;
		return { cls: w.__cls, beacons: w.__beacons };
	});
	// A beacon is one batch: { ..., events: [{ t, n, p }] } (client/lib/track.ts).
	type Ev = { t: number; n: string; p?: Record<string, unknown> };
	const interact = w.beacons.flatMap((t) => ((JSON.parse(t) as { events?: Ev[] }).events ?? []).filter((e) => e.n === 'film_interact').map((e) => e.p));
	console.log(JSON.stringify({ chapter, to: [fx, fy], reticle: w.cls, hint, interact }, null, 1));
} finally {
	await b.close();
}

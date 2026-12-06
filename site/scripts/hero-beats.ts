/**
 * The scenes' moments (behave.ts `SceneBeat`: a yelp, a tug, a wrap ...) as the stills and bursts of hero-shot.ts will
 * draw them: the simulation walked in headless Chrome. The walk is the same to the bit in Bun (the simulation's
 * Math is client/lib/hero/dmath.ts, and hero-same-check.ts holds it so), so hero-timeline.ts gives the same seconds
 * faster; this one asks the page itself.
 *   bun scripts/hero-beats.ts --scene thorn@100 --from 100 --to 160 [--weather clear]
 * Same `--scene` text as hero-shot.ts; the first second given is where its sheet or burst should start from or after.
 */
import path from 'node:path';
import { chromium } from 'playwright-core';

const arg = (name: string) => {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
};
const scenes = arg('scene') ?? '';
const from = Number(arg('from') ?? 0);
const to = Number(arg('to') ?? from + 60);
const weather = arg('weather') ?? 'clear';
const built = await Bun.build({ entrypoints: [path.join(import.meta.dirname, 'hero-beats-page.ts')], target: 'browser', format: 'esm' });
if (!built.success) throw new AggregateError(built.logs, 'hero-beats-page.ts did not bundle');
const js = await built.outputs[0].text();
const server = Bun.serve({
	port: 0,
	fetch: (req) =>
		new URL(req.url).pathname === '/beats.js'
			? new Response(js, { headers: { 'content-type': 'text/javascript' } })
			: new Response('<!doctype html><meta charset="utf-8">', { headers: { 'content-type': 'text/html' } }),
});
const browser = await chromium.launch({ executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', headless: true });
try {
	const page = await browser.newPage();
	await page.goto(`http://localhost:${server.port}/`);
	const lines = await page.evaluate(async ([s, f, t, w]) => (await import('/beats.js' as string)).beats(s, f, t, w) as string[], [scenes, from, to, weather] as const);
	console.log(lines.length ? lines.join('\n') : `no scene moments from ${from} to ${to} s`);
} finally {
	await browser.close();
	server.stop();
}

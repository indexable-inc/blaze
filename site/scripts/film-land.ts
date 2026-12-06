// Bakes one of the film's lands in headless Chrome and writes it seen from above, to judge the bake without the film.
//
//   bun scripts/film-land.ts [--land 0] [--size 1024] [--map 0..3] [--window x,z,span] [--px 2048] [--probe "x,z;x,z"] [--out <file.png>]
//
// --land is the index in LANDS (client/lib/film-scenes.ts: 0 coast, 1 glacier valley, 2 alpine range, 3 archipelago).
// The picture is four maps of the whole square, north up (client/lib/film/land-view.ts says which), or with --map one of
// them (0 relief, 1 water and cut, 2 open sky, 3 masks) over a --window of the land (centre and span in metres), --px
// pixels a side; the JSON printed
// has the bake's time on this machine (ms, submit to done), its passes and texels, the lowest and highest ground, and
// the height at each --probe point (world x,z in metres). No server is needed. Needs Google Chrome with WebGPU.
import { chromium } from 'playwright-core';
import { join } from 'node:path';

const arg = (name: string) => {
	const i = process.argv.indexOf(`--${name}`);
	return i < 0 ? undefined : process.argv[i + 1];
};
const site = join(import.meta.dir, '..');
const index = Number(arg('land') ?? 0);
const size = Number(arg('size') ?? 1024);
const out = arg('out') ?? `${process.env.TMPDIR ?? '/tmp'}/film-land-${index}.png`;
const map = Number(arg('map') ?? -1);
const win = (arg('window') ?? '').split(',').filter(Boolean).map(Number);
const px = Number(arg('px') ?? size * 2);
const probes = (arg('probe') ?? '')
	.split(';')
	.filter(Boolean)
	.map((s) => s.split(',').map(Number));

const built = await Bun.build({ entrypoints: [join(site, 'client/lib/film/land-view.ts'), join(site, 'client/lib/film-scenes.ts')], target: 'browser', format: 'esm' });
if (!built.success) {
	console.error(built.logs.join('\n'));
	process.exit(1);
}
const js: Record<string, string> = {};
for (const o of built.outputs) js[`/${o.path.split('/').pop()}`] = await o.text();
const page = `<!doctype html><meta charset="utf-8"><canvas id="c" width="${px}" height="${px}"></canvas><script type="module">
import { landView } from '/land-view.js';
import { LANDS } from '/film-scenes.js';
window.__run = (index, size, probes, map, win) => landView(document.getElementById('c'), LANDS[index], size, probes, map, win.length === 3 ? win : undefined);
</script>`;
const server = Bun.serve({
	port: 0,
	hostname: '127.0.0.1',
	fetch: (req) => {
		const path = new URL(req.url).pathname;
		return js[path] ? new Response(js[path], { headers: { 'content-type': 'text/javascript' } }) : new Response(page, { headers: { 'content-type': 'text/html' } });
	},
});
const browser = await chromium.launch({
	executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',
	headless: true,
	args: ['--enable-unsafe-webgpu', '--enable-features=Vulkan,WebGPU', '--use-angle=metal', '--ignore-gpu-blocklist'],
});
let code = 0;
try {
	const p = await browser.newPage({ viewport: { width: px + 40, height: px + 40 } });
	p.on('console', (m) => (m.type() === 'error' || m.type() === 'warning') && console.error(`[${m.type()}] ${m.text()}`));
	p.on('pageerror', (e) => console.error(`[pageerror] ${e.message}`));
	await p.goto(`http://127.0.0.1:${server.port}/`, { timeout: 30_000 });
	await p.waitForFunction(() => '__run' in window, undefined, { timeout: 30_000 });
	const r = await p.evaluate(([i, s, pr, m, w]) => (window as unknown as { __run(i: number, s: number, pr: number[][], m: number, w: number[]): Promise<unknown> }).__run(i as number, s as number, pr as number[][], m as number, w as number[]), [index, size, probes, map, win] as const);
	if (typeof r === 'string') {
		console.error(`film-land: ${r}`);
		code = 1;
	} else {
		await p.locator('#c').screenshot({ path: out });
		console.log(JSON.stringify({ out, ...(r as object) }, null, 1));
	}
} finally {
	await browser.close();
	server.stop(true);
}
process.exit(code);

// hero-page-burst.ts (HERO_PAGE=<url of the built site's home, default http://localhost:8799/blaze/>) <outdir> <name> <query> <from s> <to s>: the page at 1440x900; every frame the page draws between the two
// seconds after it went live, its mean brightness (relative luminance, 0..1) over the whole picture, its left 55% and
// its right 40%, with the page's --scene-light / --scene-warm; and a screenshot of the brightest moment's neighbourhood.
import { chromium } from 'playwright-core';
import { mkdir } from 'node:fs/promises';
const [out, name, query, from, to] = process.argv.slice(2);
await mkdir(out, { recursive: true });
const browser = await chromium.launch({ executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', headless: true, args: ['--enable-unsafe-webgpu', '--enable-features=Vulkan,WebGPU', '--use-angle=metal', '--ignore-gpu-blocklist'] });
const ctx = await browser.newContext({ viewport: { width: 1440, height: 900 }, deviceScaleFactor: 1 });
const page = await ctx.newPage();
await page.goto((process.env.HERO_PAGE ?? 'http://localhost:8799/blaze/') + query, { waitUntil: 'load' });
await page.waitForSelector('figure[data-hero][data-live]', { timeout: 20000 });
const rows = await page.evaluate(
	([from, to]) =>
		new Promise<{ t: number; all: number; left: number; right: number; light: string; warm: string }[]>((done) => {
			const cv = document.querySelector('figure[data-hero] canvas') as HTMLCanvasElement;
			const fig = document.querySelector('figure[data-hero]') as HTMLElement;
			const host = (fig.closest('.hero') as HTMLElement | null) ?? fig;
			const c2 = document.createElement('canvas');
			c2.width = 144;
			c2.height = 90;
			const g = c2.getContext('2d', { willReadFrequently: true })!;
			const lin = (v: number) => (v <= 10.3 ? v / 3295 : ((v / 255 + 0.055) / 1.055) ** 2.4);
			const t0 = performance.now();
			const rows: { t: number; all: number; left: number; right: number; light: string; warm: string }[] = [];
			const f = () => {
				const t = (performance.now() - t0) / 1000;
				if (t >= from) {
					g.drawImage(cv, 0, 0, 144, 90);
					const d = g.getImageData(0, 0, 144, 90).data;
					let all = 0, left = 0, right = 0, nl = 0, nr = 0;
					for (let y = 0; y < 90; y++) for (let x = 0; x < 144; x++) {
						const i = (y * 144 + x) * 4;
						const l = 0.2126 * lin(d[i]) + 0.7152 * lin(d[i + 1]) + 0.0722 * lin(d[i + 2]);
						all += l;
						if (x < 79) { left += l; nl++; } else if (x >= 86) { right += l; nr++; }
					}
					rows.push({ t, all: all / 12960, left: left / nl, right: right / nr, light: host.style.getPropertyValue('--scene-light'), warm: host.style.getPropertyValue('--scene-warm') });
				}
				t < to ? requestAnimationFrame(f) : done(rows);
			};
			requestAnimationFrame(f);
		}),
	[Number(from), Number(to)],
);
await browser.close();
const peak = rows.reduce((a, b) => (b.all > a.all ? b : a));
console.log(name, query, 'frames', rows.length, 'fps', (rows.length / (Number(to) - Number(from))).toFixed(1), 'peak at', peak.t.toFixed(3));
const i0 = Math.max(0, rows.indexOf(peak) - 6);
for (const r of rows.slice(i0, i0 + 44).filter((_, i) => i < 24 || i % 4 === 0)) console.log(r.t.toFixed(3), 'all', r.all.toFixed(4), 'left', r.left.toFixed(4), 'right', r.right.toFixed(4), 'light', r.light, 'warm', r.warm);
await Bun.write(`${out}/${name}.json`, JSON.stringify(rows));

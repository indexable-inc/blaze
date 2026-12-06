// hero-page-shots.ts (HERO_PAGE=<url of the built site's home, default http://localhost:8799/blaze/>) <outdir> <name> <query> <click x,y or -> <seconds...>: the page at 1440x900; optionally a click once the
// scene is live; then a screenshot at each of the seconds after (of the page's own time, checked against its frame rate).
import { chromium } from 'playwright-core';
import { mkdir } from 'node:fs/promises';
const [out, name, query, click, ...secs] = process.argv.slice(2);
await mkdir(out, { recursive: true });
const browser = await chromium.launch({ executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', headless: true, args: ['--enable-unsafe-webgpu', '--enable-features=Vulkan,WebGPU', '--use-angle=metal', '--ignore-gpu-blocklist'] });
const ctx = await browser.newContext({ viewport: { width: 1440, height: 900 }, deviceScaleFactor: 1 });
const page = await ctx.newPage();
const errors: string[] = [];
page.on('pageerror', (e) => errors.push(String(e).slice(0, 200)));
await page.goto((process.env.HERO_PAGE ?? 'http://localhost:8799/blaze/') + query, { waitUntil: 'load' });
await page.waitForSelector('figure[data-hero][data-live]', { timeout: 20000 });
const t0 = Date.now();
let cursor = '';
if (click !== '-') {
	const [x, y] = click.split(',').map(Number);
	await page.mouse.move(x, y);
	await page.waitForTimeout(250);
	cursor = await page.evaluate(() => (document.querySelector('figure[data-hero]') as HTMLElement).style.cursor);
	await page.mouse.click(x, y);
	await page.mouse.move(1300, 120);
}
const fps = await page.evaluate(() => new Promise<number>((done) => { let n = 0; const t = performance.now(); const f = () => { n++; performance.now() - t < 1000 ? requestAnimationFrame(f) : done(n); }; requestAnimationFrame(f); }));
for (const s of secs.map(Number)) {
	await page.waitForTimeout(Math.max(0, t0 + s * 1000 - Date.now()));
	await page.screenshot({ path: `${out}/${name}-${String(s).padStart(2, '0')}.png` });
}
await browser.close();
console.log(JSON.stringify({ name, query, click, cursor, fps, errors }));

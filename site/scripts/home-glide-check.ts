/**
 * The home page's in-page glide in Chrome (client/home.ts `glideTo`): ease-out and arrival at the section for desktop and phone, the hash and focus,
 * a wheel or a key stopping it, reduced motion jumping, Enter on a choice, the rail gliding, and the events the scene's sound
 * hears (`hero-select` with the glide, `hero-tick`). Serve dist first (any static server at --url, default http://localhost:8799/blaze/).
 *
 *   bun scripts/home-glide-check.ts [--url http://localhost:8799/blaze/]
 */
import { chromium, type Page } from 'playwright-core';
const i = process.argv.indexOf('--url');
const URL = i >= 0 ? (process.argv[i + 1] ?? '') : 'http://localhost:8799/blaze/';
const browser = await chromium.launch({ executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', headless: true, args: ['--disable-features=WebGPU'] });
const fails: string[] = [];
const ok = (c: boolean, what: string) => { console.log(`${c ? 'PASS' : 'FAIL'}  ${what}`); if (!c) fails.push(what); };
async function open(w: number, h: number, reduce = false): Promise<Page> {
	const ctx = await browser.newContext({ viewport: { width: w, height: h }, reducedMotion: reduce ? 'reduce' : 'no-preference' });
	const page = await ctx.newPage();
	await page.goto(URL, { waitUntil: 'networkidle' });
	await page.evaluate(() => {
		const g = globalThis as unknown as { heard: { kind: string; glide: number | null; at: number }[] };
		g.heard = [];
		const f = document.querySelector('.hero figure.print')!;
		for (const k of ['hero-select', 'hero-tick']) f.addEventListener(k, (e) => g.heard.push({ kind: k, glide: (e as CustomEvent).detail?.glide ?? null, at: performance.now() }));
	});
	return page;
}
/** Samples scrollY each frame for `ms` from now. */
const sample = (page: Page, ms: number) => page.evaluate((ms) => new Promise<[number, number][]>((res) => {
	const out: [number, number][] = []; const t0 = performance.now();
	const f = () => { out.push([performance.now() - t0, scrollY]); if (performance.now() - t0 < ms) requestAnimationFrame(f); else res(out); };
	requestAnimationFrame(f);
}), ms);
const goal = (page: Page, id: string) => page.evaluate((id) => {
	const el = document.getElementById(id)!;
	const m = Number.parseFloat(getComputedStyle(el).scrollMarginTop) || 0;
	return Math.min(document.documentElement.scrollHeight - innerHeight, el.getBoundingClientRect().top + scrollY - m);
}, id);

for (const [w, h] of [[1440, 900], [390, 844]] as const) {
	const page = await open(w, h);
	const link = page.locator('a.path[href="#why"]');
	await link.scrollIntoViewIfNeeded();
	await page.waitForTimeout(300);
	const s = page.evaluate(() => new Promise<{ click: number; pts: [number, number][] }>((res) => {
		const pts: [number, number][] = []; const t0 = performance.now(); let click = -1;
		document.addEventListener("click", () => (click = performance.now() - t0), true);
		const f = () => { pts.push([performance.now() - t0, scrollY]); if (performance.now() - t0 < 1400) requestAnimationFrame(f); else res({ click, pts }); };
		requestAnimationFrame(f);
	}));
	await link.click();
	const { click, pts } = await s;
	const want = await goal(page, "why");
	const ys = pts.map(([, y]) => y);
	const y0 = pts.find(([t]) => t >= click)![1];
	const mono = ys.every((y, i) => i === 0 || y >= ys[i - 1]!);
	const end = pts.find(([, y]) => Math.abs(y - want) <= 1)?.[0] ?? Number.NaN;
	const length = end - click;
	const third = pts.filter(([t]) => t <= click + length / 3).map(([, y]) => y).pop() ?? 0;
	const frac = (third - y0) / (want - y0);
	const st = await page.evaluate(() => ({ hash: location.hash, active: document.activeElement?.id, y: scrollY, heard: (globalThis as unknown as { heard: unknown[] }).heard }));
	console.log(`${w}x${h}: ${ys.length} frames, from ${y0} to ${ys[ys.length - 1]} (goal ${want.toFixed(0)}), ${length.toFixed(0)} ms from the click, ${(frac * 100).toFixed(0)}% of the way at a third of the time`);
	console.log('  heard', JSON.stringify(st.heard));
	ok(mono, `${w}: scrollY never goes back`);
	ok(Math.abs(st.y - want) <= 2, `${w}: lands at the section (${st.y} vs ${want.toFixed(1)})`);
	ok(length > 560 && length < 960, `${w}: glide length ${length.toFixed(0)} ms within 0.6..0.9 s (a frame either side)`);
	ok(frac > 0.55, `${w}: ease-out (${(frac * 100).toFixed(0)}% of the way in the first third of the time)`);
	ok(st.hash === "#why" && st.active === "why", `${w}: hash ${st.hash}, focus on #${st.active}`);
	await page.context().close();
}

// A wheel mid-glide stops it at once.
{
	const page = await open(1440, 900);
	const want = await goal(page, 'why');
	const box = await page.locator('a.path[href="#why"]').boundingBox();
	await page.mouse.move(box!.x + 30, box!.y + box!.height / 2);
	await page.mouse.down(); await page.mouse.up();
	await page.waitForTimeout(180);
	await page.mouse.wheel(0, -40);
	const pts = await sample(page, 900);
	const ys = pts.map(([, y]) => y);
	console.log(`wheel: after it ${ys.filter((_, i) => i % 4 === 0).join(' ')}`);
	ok(Math.max(...ys) < want - 200 && Math.max(...ys) - Math.min(...ys) < 80, `a wheel mid-glide stops it (ends at ${ys[ys.length - 1]} of ${want.toFixed(0)})`);
	await page.context().close();
}
// A key mid-glide stops it.
{
	const page = await open(1440, 900);
	const want = await goal(page, 'why');
	await page.locator('a.path[href="#why"]').click();
	await page.waitForTimeout(150);
	await page.keyboard.press('Shift');
	const ys = (await sample(page, 900)).map(([, y]) => y);
	ok(Math.max(...ys) < want - 200 && Math.max(...ys) - Math.min(...ys) < 4, `a key mid-glide stops it (ends at ${ys[ys.length - 1]} of ${want.toFixed(0)})`);
	await page.context().close();
}
// Reduced motion: the jump itself.
{
	const page = await open(1440, 900, true);
	const want = await goal(page, 'drop-in');
	const s = sample(page, 300);
	await page.locator('a.path[href="#drop-in"]').click();
	const ys = (await s).map(([, y]) => y);
	const st = await page.evaluate(() => ({ y: scrollY, heard: (globalThis as unknown as { heard: { glide: number }[] }).heard }));
	const distinct = [...new Set(ys)];
	console.log(`reduced: ${distinct.join(' ')}; heard ${JSON.stringify(st.heard)}`);
	ok(distinct.length <= 2 && Math.abs(st.y - want) <= 2, `reduced motion jumps (values seen: ${distinct.length})`);
	ok(st.heard.some((h) => h.glide === 0), 'reduced motion: the select still told, with glide 0');
	await page.context().close();
}
// Enter on a choice, from the keyboard; Down moves the cursor (a tick).
{
	const page = await open(1440, 900);
	await page.locator('a.path[href="#drop-in"]').focus();
	await page.keyboard.press('ArrowDown');
	const want = await goal(page, 'why');
	await page.keyboard.press('Enter');
	await page.waitForTimeout(1100);
	const st = await page.evaluate(() => ({ y: scrollY, hash: location.hash, active: document.activeElement?.id, heard: (globalThis as unknown as { heard: { kind: string }[] }).heard.map((h) => h.kind) }));
	ok(Math.abs(st.y - want) <= 2 && st.hash === '#why' && st.active === 'why', `Enter glides to #why (${st.y} vs ${want.toFixed(0)})`);
	ok(st.heard.join() === 'hero-tick,hero-select', `the scene heard: ${st.heard.join(', ')}`);
	// Tab goes on from the section.
	await page.keyboard.press('Tab');
	const next = await page.evaluate(() => { const a = document.activeElement!; return { inWhy: !!a.closest('#why'), tag: a.tagName, text: a.textContent?.trim().slice(0, 40) }; });
	console.log('  Tab after landing ->', JSON.stringify(next));
	await page.context().close();
}
// The rail glides too (wide window), silently.
{
	const page = await open(1440, 900);
	const rails = await page.locator('.rail-link[data-rail]').evaluateAll((as) => as.map((a) => (a as HTMLAnchorElement).dataset.rail!));
	const id = rails[Math.min(3, rails.length - 1)]!;
	const want = await goal(page, id);
	const s = sample(page, 1200);
	await page.locator(`.rail-link[data-rail="${id}"]`).click();
	const ys = (await s).map(([, y]) => y);
	const st = await page.evaluate(() => ({ y: scrollY, hash: location.hash, heard: (globalThis as unknown as { heard: unknown[] }).heard.length }));
	const steps = new Set(ys).size;
	ok(steps > 10 && ys.every((y, i) => i === 0 || y >= ys[i - 1]!) && Math.abs(st.y - want) <= 2 && st.hash === `#${id}`, `the rail glides to #${id} (${steps} distinct positions, at ${st.y} vs ${want.toFixed(0)})`);
	ok(st.heard === 0, 'the rail tells the scene nothing');
	await page.context().close();
}
await browser.close();
console.log(fails.length ? `${fails.length} FAILED` : 'all passed');
process.exit(fails.length ? 1 : 0);

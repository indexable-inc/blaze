/**
 * Screenshots the home page film: every chapter (opened by its `#watch-N` deep link) at a few moments, at desktop and
 * phone sizes, plus one contact sheet per size and any console error the film logged. One command replaces a round
 * of hand-driven shots after a change to client/lib/film-*.ts.
 *
 *   bun scripts/film-shots.ts [--url http://localhost:8799/blaze/] [--out <dir>] [--chapters 0,3,10]
 *                             [--at 2.6,5,10] [--sizes desktop,phone] [--scheme dark|light] [--frames 300]
 *                             [--pointer 0.15,0.3] [--poster [--hover 1.5]] [--transition N]
 *                             [--render [--sub 1] [--scale 1]]
 *
 * With --pointer x,y (fractions of the viewport from its left and top) the mouse is put there when the chapter opens
 * and moved there again 1.2 s before each shot, so the film's look (client/lib/film-player.ts `Look`) has turned the
 * camera and settled; two runs with different pointers show the view shift. Give each run its own --out.
 * With --poster it shoots the home page's hero instead of the chapters: `<size>-poster-rest.jpg`, then
 * `<size>-poster-hover.jpg` after 1.5 s (--hover) under the mouse (at --pointer as fractions of the poster, 0.3,0.35
 * when absent). At the phone size nothing hovers, so the second shot is the poster under the keyboard's focus. The summary
 * says for each whether the live picture was on (`live`: the poster had `.fp-on`) and how it was reached (`by`).
 * With --transition N it shoots the cut into chapter N instead, through the deterministic renderer (`?film-render`,
 * client/lib/film-player.ts `FilmRender`): one frame every 0.2 s from 0.2 s before the cut begins to 0.2 s after it
 * lands (`<size>-tN-<t>s.jpg`, t from the cut's start), and a sheet of them, to check by eye that no frame reads as a
 * fade or a flash.
 * With --render the chapters are shot through that deterministic renderer too, by seeking its clock: --at counts
 * seconds after the chapter lands (negative: inside the flight in), the same frame every run byte for byte, so two
 * trees compare with `cmp`. --sub N (sub-frames per shot, motion blur) and --scale S (render scale) pass to it; the
 * live player's pointer and --frames do not apply.
 * With --frames N, after the last shot of each chapter it also times N animation frames (requestAnimationFrame
 * deltas) and reports their median, 95th percentile and worst, in ms, under `frames` in the summary.
 * Needs the site served (`bunx wrangler dev --port 8799 --local`) and Google Chrome (headless, WebGPU on Metal).
 * A second server beside it needs its own state (`--persist-to <dir>`): two on one .wrangler/state lock its SQLite.
 * In headless Chrome rAF runs at 60 whatever the GPU costs, so --frames also reports the renderer's own GPU time.
 * Where the cloud march spends its steps: `--url 'http://localhost:8799/blaze/?cloud-steps'` draws the clouds as
 * their step count (red rises with it, yellow past 60 steps, white past 120), which other load on the GPU cannot skew.
 * To look at a shot smaller, downscale with a Lanczos filter (Pillow); `sips -Z` adds a false screen-door pattern.
 * Prints a JSON summary: the files written and the errors seen, per chapter.
 */
import { mkdir } from 'node:fs/promises';
import { chromium, type Page } from 'playwright-core';

const CHROME = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
const SIZES = { desktop: { width: 1440, height: 900, mobile: false }, phone: { width: 390, height: 844, mobile: true } } as const;
type Size = keyof typeof SIZES;

function arg(name: string): string | undefined {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
}
const url = arg('url') ?? 'http://localhost:8799/blaze/';
const out = arg('out') ?? `${process.env.TMPDIR ?? '/tmp'}/film-shots`;
const at = (arg('at') ?? '2.6,5,10').split(',').map(Number);
const sizes = (arg('sizes') ?? 'desktop,phone').split(',').map((s) => {
	if (!(s in SIZES)) throw new Error(`--sizes: unknown size "${s}" (one of ${Object.keys(SIZES).join(', ')})`);
	return s as Size;
});
const scheme = arg('scheme') === 'light' ? 'light' : 'dark';
const frames = Number(arg('frames') ?? 0);
const pointer = arg('pointer')
	?.split(',')
	.map(Number) as [number, number] | undefined;
if (pointer && !(pointer.length === 2 && pointer.every((v) => v >= 0 && v <= 1))) throw new Error('--pointer: two fractions 0..1, as x,y');
const poster = process.argv.includes('--poster');
const transition = arg('transition') === undefined ? null : Number(arg('transition'));
const hold = Number(arg('hover') ?? 1.5);
const render = process.argv.includes('--render');
const sub = Number(arg('sub') ?? 1);
const scale = Number(arg('scale') ?? 1);
/** Seconds the look's spring is given to settle after the mouse is placed. */
const SETTLE = 1.2;

// The chapter count is the page's: the film script embedded in it (gen/film.ts).
// Ask for the page: the worker answers a bare fetch (curl, Bun) with the install script.
const html = await (await fetch(url, { headers: { accept: 'text/html' } })).text();
const json = /<script type="application\/json" id="film-script">([\s\S]*?)<\/script>/.exec(html)?.[1];
if (!json) throw new Error(`${url}: no #film-script block (is the site built and served?)`);
const CHAPTERS = (JSON.parse(json) as { chapters: unknown[] }).chapters.length;
const chapters = (arg('chapters') ?? [...Array(CHAPTERS).keys()].join(',')).split(',').map(Number);
for (const c of chapters) if (!(Number.isInteger(c) && c >= 0 && c < CHAPTERS)) throw new Error(`--chapters: ${c} is not 0..${CHAPTERS - 1}`);

await mkdir(out, { recursive: true });
const browser = await chromium.launch({
	executablePath: CHROME,
	headless: true,
	args: ['--enable-unsafe-webgpu', '--enable-features=Vulkan,WebGPU', '--use-angle=metal', '--ignore-gpu-blocklist', '--autoplay-policy=no-user-gesture-required'],
});
type Q = { median: number; p95: number; worst: number };
const summary: Record<string, { files: string[]; errors: string[]; frames?: { raf: Q; gpu: Q; scale: number }; live?: boolean; by?: string; gpu?: string }> = {};
const listen = (page: Page, errors: string[]) => {
	page.on('console', (m) => {
		if (m.type() === 'error' || m.type() === 'warning') errors.push(`[${m.type()}] ${m.text()}`);
	});
	page.on('pageerror', (e) => errors.push(`[pageerror] ${e.message}`));
	page.on('response', (r) => {
		if (r.status() >= 400) errors.push(`[http ${r.status()}] ${r.url()}`);
	});
};
/** Puts the mouse at (x, y) px, arriving by a last small move so the page is sure to hear one. */
const point = async (page: Page, x: number, y: number) => {
	await page.mouse.move(x + 2, y + 2);
	await page.mouse.move(x, y);
};
try {
	for (const size of sizes) {
		const s = SIZES[size];
		const ctx = await browser.newContext({
			viewport: { width: s.width, height: s.height },
			deviceScaleFactor: 2,
			colorScheme: scheme,
			hasTouch: s.mobile,
			isMobile: s.mobile,
		});
		if (poster) {
			// The home page's hero: the poster at rest, then 1.5 s under the mouse (or, where nothing hovers, the keyboard).
			const errors: string[] = [];
			const page = await ctx.newPage();
			listen(page, errors);
			await page.goto(url, { waitUntil: 'networkidle', timeout: 30_000 });
			const button = page.locator('button[data-film]');
			await button.evaluate((e) => e.scrollIntoView({ block: 'center' }));
			await page.mouse.move(1, 1);
			await page.waitForTimeout(400);
			const rest = `${out}/${size}-poster-rest.jpg`;
			await page.screenshot({ path: rest, type: 'jpeg', quality: 86 });
			const box = await button.boundingBox();
			if (!box) throw new Error(`${url}: the film poster is not on the page (no WebGPU in this browser?)`);
			const hovers = await page.evaluate(() => matchMedia('(hover: hover)').matches);
			if (hovers) await point(page, box.x + box.width * (pointer?.[0] ?? 0.3), box.y + box.height * (pointer?.[1] ?? 0.35));
			else {
				// A key first, so the focus that follows counts as the keyboard's (:focus-visible).
				await page.keyboard.press('Tab');
				await button.focus();
			}
			await page.waitForTimeout(hold * 1000);
			const hover = `${out}/${size}-poster-hover.jpg`;
			await page.screenshot({ path: hover, type: 'jpeg', quality: 86 });
			const live = await button.evaluate((e) => e.classList.contains('fp-on'));
			// The live picture's GPU ms per frame and render scale, as the renderer reports them (see --frames).
			const gpu = (await page.locator('canvas.fp-live').getAttribute('data-gpu-ms').catch(() => null)) ?? undefined;
			summary[`${size}-poster`] = { files: [rest, hover], errors, live, by: hovers ? 'hover' : 'focus', gpu };
			await page.close();
			await ctx.close();
			continue;
		}
		const sheet: { label: string; file: string }[] = [];
		let cols = at.length;
		if (transition !== null) {
			// The cut into chapter N, frame by frame on the film's own clock.
			const errors: string[] = [];
			const page = await ctx.newPage();
			listen(page, errors);
			await page.goto(`${url}?film-render=1`, { waitUntil: 'load', timeout: 200_000 });
			await page.waitForFunction(() => '__film' in window || document.querySelector('.film-failed') !== null, undefined, { timeout: 60_000 });
			type F = { plan: { go: number; land: number }[]; seek(c: number, s: number): Promise<void> };
			const plan = await page.evaluate(() => (window as unknown as { __film?: F }).__film?.plan);
			const cut = plan?.[transition];
			if (!plan || !cut || transition < 1) throw new Error(`--transition: ${transition} is not a cut (1..${(plan?.length ?? 1) - 1}), or the film failed: ${errors.join('; ')}`);
			const before = plan[transition - 1]!;
			const files: string[] = [];
			const len = cut.land - cut.go;
			for (let t = -0.2; t <= len + 0.2 + 1e-6; t += 0.2) {
				const r = Math.round(t * 10) / 10;
				// Before the cut the frame is the chapter before's, at its own time.
				const [c, s] = r < 0 ? [transition - 1, cut.go + r - before.go] : [transition, r];
				await page.evaluate(([c, s]) => (window as unknown as { __film: F }).__film.seek(c!, s!), [c, s]);
				const file = `${out}/${size}-t${transition}-${r.toFixed(1)}s.jpg`;
				await page.screenshot({ path: file, type: 'jpeg', quality: 85 });
				files.push(file);
				sheet.push({ label: `cut ${transition} @ ${r.toFixed(1)}s`, file });
			}
			summary[`${size}-t${transition}`] = { files, errors };
			cols = 4;
			await page.close();
		}
		if (render && transition === null) {
			// Every chapter through the deterministic renderer: one page, each shot a seek on the film's own clock.
			const errors: string[] = [];
			const page = await ctx.newPage();
			listen(page, errors);
			const q = new URLSearchParams({ 'film-render': '1', sub: String(sub), scale: String(scale), shutter: '0.5' });
			await page.goto(`${url}?${q}`, { waitUntil: 'load', timeout: 200_000 });
			await page.waitForFunction(() => '__film' in window || document.querySelector('.film-failed') !== null, undefined, { timeout: 60_000 });
			type F = { plan: { go: number; land: number }[]; seek(c: number, s: number): Promise<void> };
			const plan = await page.evaluate(() => (window as unknown as { __film?: F }).__film?.plan);
			if (!plan) throw new Error(`--render: the film failed: ${errors.join('; ')}`);
			for (const c of chapters) {
				const files: string[] = [];
				// t counts from the landing; the flight in is before it (a negative t), the cut's start at -(land - go).
				const off = plan[c]!.land - plan[c]!.go;
				for (const t of at) {
					await page.evaluate(([c, s]) => (window as unknown as { __film: F }).__film.seek(c!, s!), [c, Math.max(0, off + t)]);
					const file = `${out}/${size}-${c}-${t}s.jpg`;
					await page.screenshot({ path: file, type: 'jpeg', quality: 85 });
					files.push(file);
					sheet.push({ label: `${c} @ ${t}s`, file });
				}
				summary[`${size}-${c}`] = { files, errors: errors.splice(0) };
			}
			await page.close();
		}
		for (const c of transition === null && !render ? chapters : []) {
			const key = `${size}-${c}`;
			const errors: string[] = [];
			const files: string[] = [];
			const page = await ctx.newPage();
			listen(page, errors);
			await page.goto(`${url}#watch-${c}`, { waitUntil: 'networkidle', timeout: 30_000 });
			await page.waitForSelector('.film-canvas', { timeout: 15_000 });
			const px = pointer ? ([pointer[0] * s.width, pointer[1] * s.height] as const) : null;
			if (px) await point(page, px[0], px[1]);
			let t0 = 0;
			for (const t of at) {
				const wait = Math.max(0, t - t0);
				if (px) {
					// The mouse again shortly before the shot: a still pointer lets the view ease back after a few seconds.
					await page.waitForTimeout(Math.max(0, wait - SETTLE) * 1000);
					await point(page, px[0], px[1]);
					await page.waitForTimeout(Math.min(wait, SETTLE) * 1000);
				} else await page.waitForTimeout(wait * 1000);
				t0 = t;
				const file = `${out}/${size}-${c}-${t}s.jpg`;
				await page.screenshot({ path: file, type: 'jpeg', quality: 82 });
				files.push(file);
				sheet.push({ label: `${c} @ ${t}s`, file });
			}
			summary[key] = { files, errors };
			if (frames > 0) {
				const d = await page.evaluate(
					(n) =>
						new Promise<{ out: number[]; gpu: string[] }>((done) => {
							const out: number[] = [];
							const gpu: string[] = [];
							let last = 0;
							const tick = (t: number) => {
								if (last) out.push(t - last);
								const g = document.querySelector<HTMLCanvasElement>('.film-canvas')?.dataset.gpuMs;
								if (g && out.length % 20 === 0) gpu.push(g);
								last = t;
								if (out.length < n) requestAnimationFrame(tick);
								else done({ out, gpu });
							};
							requestAnimationFrame(tick);
						}),
					frames,
				);
				const q = (d: number[]) => {
					d.sort((a, b) => a - b);
					const r = (x: number) => Math.round(x * 100) / 100;
					return { median: r(d[d.length >> 1] ?? 0), p95: r(d[Math.floor(d.length * 0.95)] ?? 0), worst: r(d[d.length - 1] ?? 0) };
				};
				// gpu: submit-to-done per sampled frame (the renderer's own measure); scale: its render scale then.
				const g = d.gpu.map((x) => x.split(' ').map(Number) as [number, number]);
				summary[key].frames = { raf: q(d.out), gpu: q(g.map((x) => x[0])), scale: g.at(-1)?.[1] ?? 0 };
			}
			await page.close();
		}
		// The contact sheet: a grid of every shot, one row per chapter, rendered and captured by the same browser.
		const cells = await Promise.all(
			sheet.map(async ({ label, file }) => {
				const b64 = Buffer.from(await Bun.file(file).arrayBuffer()).toString('base64');
				return `<figure><img src="data:image/jpeg;base64,${b64}"><figcaption>${label}</figcaption></figure>`;
			}),
		);
		const colW = s.mobile ? 260 : 520;
		const page = await ctx.newPage();
		await page.setViewportSize({ width: colW * cols + 16 * (cols + 1), height: 600 });
		await page.setContent(
			`<style>body{margin:0;padding:16px;background:#111;color:#bbb;font:12px system-ui;display:grid;gap:16px;grid-template-columns:repeat(${cols},${colW}px)}figure{margin:0}img{width:100%;display:block}figcaption{padding-top:4px}</style>${cells.join('')}`,
		);
		const sheetFile = `${out}/${size}${transition === null ? '' : `-t${transition}`}-sheet.jpg`;
		await page.screenshot({ path: sheetFile, type: 'jpeg', quality: 80, fullPage: true });
		summary[`${size}-sheet`] = { files: [sheetFile], errors: [] };
		await ctx.close();
	}
} finally {
	await browser.close();
}
console.log(JSON.stringify(summary, null, 2));

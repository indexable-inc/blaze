/**
 * Screenshots one page of the site at named sizes, and checks what a picture cannot show: for each size the first
 * viewport (`<name>-<size>-top.png`) and the full page (`<name>-<size>-full.png`), and with --tiles the page one
 * viewport at a time as it looks scrolled there (`<name>-<size>-tile-<n>.png`: the fixed rail and anything that
 * starts when it scrolls into view are in their real state). The full page is shot after a walk down the page, so
 * what starts in view has finished; the fixed rail is in it once, where the first viewport has it. A page taller
 * than Chrome captures in one picture (16384 device px) comes in parts, `-full-1`, `-full-2`, top to bottom.
 *
 *   bun scripts/page-shot.ts [--url http://localhost:8799/blaze] [--path /charter] [--out <dir>] [--name home]
 *                            [--sizes desktop,wide,tablet,phone] [--scale 1] [--tiles] [--reduced] [--no-gpu]
 *                            [--arm a] [--wait 600] [--clip '<css selector>'] [--jpeg]
 *                            [--contrast '<css selector>'] [--cast] [--flash] [--scheme light|dark]
 *                            [--top] [--press '<css selector>' [--press-wait 250]]
 *
 * --top shoots the first viewport only (no walk, no full page): the quick look at the opening.
 * --press clicks the first element matching the selector before the shot (clipboard allowed), then waits
 * --press-wait ms: `--top --press '.hero .cmd'` shows the install line's copied state.
 * Sizes: desktop 1440x900 @2x, wide 1920x1080 @1x, tablet 1024x768 @2x, phone 390x844 @3x (touch, mobile), or any
 * window as WIDTHxHEIGHT (`--sizes 768x1024,360x740`: @1x, and touch and mobile when 820 px wide or less);
 * --scale overrides the pixel ratio of all of them (1 keeps a full page small enough to look at whole).
 * --reduced asks for reduced motion (nothing on the page but the opening scene should move).
 * --scheme is the colour scheme the page is asked for (`prefers-color-scheme`); light when absent. When given, the
 * files carry it: `<name>-<size>-dark-top.png`.
 * --no-gpu launches Chrome without WebGPU: the page as a browser without it shows it.
 * --arm names the `hero` experiment's arm (worker/experiments.ts) through the `bz_ab` cookie; `a`, the page's own
 * words, when absent, so two runs show the same page.
 * --clip shoots one element (scrolled to the middle of the viewport) instead: `<name>-<size>-clip.png`.
 * --wait is the pause in ms after the page is idle, before the first shot (the opening print's first live frame).
 * --contrast measures every piece of text inside the element against what is really painted behind it at that
 * moment (a picture, a canvas, a scrim): the page is scrolled through the element a screen at a time, the text on
 * screen is made transparent for one screenshot, and each line's colour is compared with the pixels under it (a text
 * is measured once, the first time all of it is on screen; one that never is, like a card off the side, is left out). Adds `contrast` to the summary: per text its colour, the WCAG ratio against the
 * median pixel behind it (`typical`) and against the pixel that is worst for it but for 1 in 100 (`worst`), and
 * `under` when `worst` is below 4.5. A text's own `text-shadow` is taken off for the measurement, so letters that
 * carry a ring are measured against the bare picture; --cast keeps it, and the ring and drop then count as what is
 * behind the letters (the title screen's words: every edge of a letter borders its ring). A colour is read as sRGB
 * whatever its notation (`oklab()`, `color-mix()`). The opening scene changes with its hour: `--path '/?hero-t=8'` is noon,
 * `--path '/?hero-t=45'` is night.
 *
 * --flash holds the opening scene on a stroke of lightning: every animation frame is stopped the moment the scene's
 * light (`--scene-light` on `.hero`, written by client/lib/hero/mount.ts) jumps up, so the first viewport and
 * --contrast show the words under the flash; only the first viewport is shot. Ask for a storm with a near stroke soon
 * after the start (`--path '/?hero-weather=storm&hero-seed=4&hero-t=20'`; sky.ts `strikesAt` lists a seed's strokes);
 * it gives up after 60 s without one (`flash: false` in the summary).
 *
 * Prints a JSON summary per size: the files, console warnings and errors, `overflowX` (how many CSS px the document is
 * wider than the viewport, and the elements that stick out), `smallTargets` at the phone size (links and buttons whose
 * box is under 44 px in either direction and that are not inline in running text), `heroLive` (the opening print's
 * canvas is drawing), `heroStill` (the page has an opening print and it is not drawing: a WARNING line goes to stderr
 * before the summary unless --no-gpu asked for that) and `fonts` (the families that loaded).
 * Needs the site served (`bunx wrangler dev --port 8799 --local`) and Google Chrome (headless, WebGPU on Metal).
 */
import { mkdir } from 'node:fs/promises';
import { chromium, type Page } from 'playwright-core';

const CHROME = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
type Window = { width: number; height: number; scale: number; mobile: boolean };
const SIZES: Record<string, Window> = {
	desktop: { width: 1440, height: 900, scale: 2, mobile: false },
	wide: { width: 1920, height: 1080, scale: 1, mobile: false },
	tablet: { width: 1024, height: 768, scale: 2, mobile: false },
	phone: { width: 390, height: 844, scale: 3, mobile: true },
};
/** The tallest picture Chrome captures whole, in device px (its limit is 16384). */
const MAX_CAPTURE = 16000;

function arg(name: string): string | undefined {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
}
const flag = (name: string) => process.argv.includes(`--${name}`);

const base = (arg('url') ?? 'http://localhost:8799/blaze').replace(/\/$/, '');
const pagePath = arg('path') ?? '/';
const url = base + pagePath;
const out = arg('out') ?? `${process.env.TMPDIR ?? '/tmp'}/page-shots`;
const name = arg('name') ?? (pagePath === '/' ? 'home' : pagePath.replace(/[^a-z0-9]+/gi, '-').replace(/^-|-$/g, ''));
const sizes = (arg('sizes') ?? 'desktop,wide,tablet,phone').split(',').map((s) => {
	const custom = /^(\d+)x(\d+)$/.exec(s);
	if (custom) SIZES[s] = { width: Number(custom[1]), height: Number(custom[2]), scale: 1, mobile: Number(custom[1]) <= 820 };
	if (!(s in SIZES)) throw new Error(`--sizes: unknown size "${s}" (one of ${Object.keys(SIZES).join(', ')}, or WIDTHxHEIGHT)`);
	return s;
});
const scale = arg('scale') === undefined ? undefined : Number(arg('scale'));
const wait = Number(arg('wait') ?? 600);
const clip = arg('clip');
const contrastIn = arg('contrast');
const arm = arg('arm') ?? 'a';
const scheme = arg('scheme');
if (scheme !== undefined && scheme !== 'light' && scheme !== 'dark') throw new Error('--scheme: light or dark');
/** What a file's name carries after its size: the scheme, when one was asked for. */
const tag = scheme ? `-${scheme}` : '';
const jpeg = flag('jpeg');
const ext = jpeg ? 'jpg' : 'png';
const shotOpts = jpeg ? ({ type: 'jpeg', quality: 88 } as const) : ({ type: 'png' } as const);

await mkdir(out, { recursive: true });

/**
 * Waits (at most 2 s) until every animation and transition that ends has ended: a rule or a bar that steps in when it
 * scrolls into view is then shot finished, not halfway. Loops (the cursor, the flame) are left alone.
 */
async function settled(page: Page): Promise<void> {
	await page.evaluate(() => {
		const ending = document.getAnimations().filter((a) => a.effect?.getComputedTiming().endTime !== Infinity);
		return Promise.race([Promise.allSettled(ending.map((a) => a.finished)).then(() => undefined), new Promise<void>((r) => setTimeout(r, 2000))]);
	});
}
const browser = await chromium.launch({
	executablePath: CHROME,
	headless: true,
	args: flag('no-gpu')
		? ['--disable-gpu', '--disable-features=WebGPU']
		: ['--enable-unsafe-webgpu', '--enable-features=Vulkan,WebGPU', '--use-angle=metal', '--ignore-gpu-blocklist'],
});

type Contrast = { text: string; color: string; typical: number; worst: number; under?: true };

/** sRGB bytes to WCAG relative luminance. */
function luminance(r: number, g: number, b: number): number {
	const lin = (v: number) => (v / 255 <= 0.03928 ? v / 255 / 12.92 : ((v / 255 + 0.055) / 1.055) ** 2.4);
	return 0.2126 * lin(r) + 0.7152 * lin(g) + 0.0722 * lin(b);
}

/**
 * The contrast of each text inside `root` against what is painted behind it (see --contrast above): the page is
 * scrolled through the element, and each screen is measured by `contrastHere`.
 */
async function contrastOver(page: Page, root: string): Promise<Contrast[]> {
	const span = await page.evaluate((sel) => {
		const host = document.querySelector(sel);
		if (!host) throw new Error(`--contrast: nothing matches ${sel}`);
		const r = host.getBoundingClientRect();
		return { top: r.top + scrollY, bottom: r.bottom + scrollY, view: innerHeight, was: scrollY };
	}, root);
	const out: Contrast[] = [];
	const seen: number[] = [];
	for (let y = Math.max(0, Math.round(span.top) - 24); ; y += Math.round(span.view * 0.7)) {
		// A picture that loads lazily must be there before the text over it is judged.
		await page.evaluate(async (top) => {
			scrollTo({ top, behavior: 'instant' });
			await new Promise((r) => setTimeout(r, 120));
			const near = [...document.images].filter((im) => {
				const r = im.getBoundingClientRect();
				return !im.complete && r.bottom > 0 && r.top < innerHeight;
			});
			await Promise.race([Promise.all(near.map((im) => im.decode().catch(() => undefined))), new Promise((r) => setTimeout(r, 4000))]);
		}, y);
		await page.waitForTimeout(200);
		for (const { i, ...c } of await contrastHere(page, root, seen, flag('cast'))) {
			seen.push(i);
			out.push(c);
		}
		if (y + span.view >= span.bottom) break;
	}
	await page.evaluate((top) => scrollTo({ top, behavior: 'instant' }), span.was);
	return out;
}

/**
 * One screen of `contrastOver`: the texts inside `root` that are wholly on screen now and not in `seen` (their
 * places among the element's text nodes). The text's colour is set transparent through the CSSOM for the one
 * screenshot (a strict CSP allows that) and then restored.
 */
async function contrastHere(page: Page, root: string, seen: number[], cast: boolean): Promise<(Contrast & { i: number })[]> {
	const texts = await page.evaluate(({ sel, seen, cast }) => {
		const host = document.querySelector(sel);
		if (!host) throw new Error(`--contrast: nothing matches ${sel}`);
		const done = new Set(seen);
		// Any CSS colour (rgb(), oklab(), color-mix() as computed) as sRGB bytes: painted on a canvas and read back.
		const ink = document.createElement('canvas').getContext('2d', { willReadFrequently: true });
		const bytes = (css: string): [number, number, number] => {
			if (!ink) return [0, 0, 0];
			ink.clearRect(0, 0, 1, 1);
			ink.fillStyle = '#000';
			ink.fillStyle = css;
			ink.fillRect(0, 0, 1, 1);
			const d = ink.getImageData(0, 0, 1, 1).data;
			return [d[0] ?? 0, d[1] ?? 0, d[2] ?? 0];
		};
		const out: { i: number; text: string; color: [number, number, number]; rects: [number, number, number, number][] }[] = [];
		const walk = document.createTreeWalker(host, NodeFilter.SHOW_TEXT);
		const owners = new Set<HTMLElement>();
		let i = -1;
		for (let n = walk.nextNode(); n; n = walk.nextNode()) {
			i++;
			if (done.has(i)) continue;
			const el = n.parentElement;
			const text = (n.textContent ?? '').trim();
			if (!el || !text) continue;
			const cs = getComputedStyle(el);
			if (cs.visibility === 'hidden' || cs.display === 'none' || Number(cs.opacity) === 0) continue;
			const range = document.createRange();
			range.selectNodeContents(n);
			const all = [...range.getClientRects()].filter((r) => r.width > 1 && r.height > 1);
			if (!all.length || all.some((r) => r.top < 0 || r.bottom > innerHeight)) continue;
			const rects = all.filter((r) => r.right > 0 && r.left < innerWidth).map((r): [number, number, number, number] => [r.left, r.top, r.width, r.height]);
			if (!rects.length) continue;
			out.push({ i, text: text.slice(0, 36), color: bytes(cs.color), rects });
			owners.add(el);
		}
		for (const el of owners) {
			el.dataset.wasColor = el.style.color;
			el.dataset.wasShadow = el.style.textShadow;
			el.style.color = 'transparent';
			if (!cast) el.style.textShadow = 'none';
		}
		return out;
	}, { sel: root, seen, cast });
	if (!texts.length) return [];
	const dpr = await page.evaluate(() => devicePixelRatio);
	const png = await page.screenshot({ type: 'png' });
	await page.evaluate(() => {
		for (const el of document.querySelectorAll<HTMLElement>('[data-was-color]')) {
			el.style.color = el.dataset.wasColor ?? '';
			el.style.textShadow = el.dataset.wasShadow ?? '';
			delete el.dataset.wasColor;
			delete el.dataset.wasShadow;
		}
	});
	// Decode the screenshot in a blank page (no decoder is installed here) and hand back each rect's luminances.
	const reader = await page.context().newPage();
	try {
		const lums = await reader.evaluate(
			async ({ b64, rects, dpr }) => {
				const blob = await (await fetch(`data:image/png;base64,${b64}`)).blob();
				const bmp = await createImageBitmap(blob);
				const cv = new OffscreenCanvas(bmp.width, bmp.height);
				const cx = cv.getContext('2d');
				if (!cx) throw new Error('no 2d context');
				cx.drawImage(bmp, 0, 0);
				return rects.map((list) => {
					const px: number[] = [];
					for (const [x, y, w, h] of list) {
						const x0 = Math.max(0, Math.floor(x * dpr));
						const y0 = Math.max(0, Math.floor(y * dpr));
						const w0 = Math.min(bmp.width - x0, Math.ceil(w * dpr));
						const h0 = Math.min(bmp.height - y0, Math.ceil(h * dpr));
						if (w0 <= 0 || h0 <= 0) continue;
						const d = cx.getImageData(x0, y0, w0, h0).data;
						const step = Math.max(1, Math.floor((w0 * h0) / 6000));
						for (let i = 0; i < w0 * h0; i += step) px.push(d[i * 4] ?? 0, d[i * 4 + 1] ?? 0, d[i * 4 + 2] ?? 0);
					}
					return px;
				});
			},
			{ b64: png.toString('base64'), rects: texts.map((t) => t.rects), dpr },
		);
		return texts.map((t, i) => {
			const own = luminance(...t.color);
			const behind: number[] = [];
			const px = lums[i] ?? [];
			for (let k = 0; k + 2 < px.length; k += 3) behind.push(luminance(px[k] ?? 0, px[k + 1] ?? 0, px[k + 2] ?? 0));
			behind.sort((a, b) => a - b);
			const at = (q: number) => behind[Math.min(behind.length - 1, Math.floor(q * behind.length))] ?? 0;
			const ratio = (l: number) => Math.round(((Math.max(own, l) + 0.05) / (Math.min(own, l) + 0.05)) * 100) / 100;
			// Pale text is hurt by the brightest pixels behind it, dark text by the darkest.
			const worst = ratio(own > at(0.5) ? at(0.99) : at(0.01));
			return { i: t.i, text: t.text, color: `rgb(${t.color.join(',')})`, typical: ratio(at(0.5)), worst, ...(worst < 4.5 ? { under: true as const } : {}) };
		});
	} finally {
		await reader.close();
	}
}

type Audit = {
	overflowX: number;
	sticksOut: string[];
	smallTargets: string[];
	heroLive: boolean;
	heroStill: boolean;
	fonts: string[];
	height: number;
};
const summary: Record<string, { files: string[]; errors: string[]; contrast?: Contrast[] } & Partial<Audit>> = {};

try {
	for (const size of sizes) {
		const s = SIZES[size];
		if (!s) throw new Error(`no size ${size}`);
		const ctx = await browser.newContext({
			viewport: { width: s.width, height: s.height },
			deviceScaleFactor: scale ?? s.scale,
			colorScheme: scheme ?? 'light',
			reducedMotion: flag('reduced') ? 'reduce' : 'no-preference',
			hasTouch: s.mobile,
			isMobile: s.mobile,
			// --press writes to the clipboard (the install line's copy), which headless Chrome refuses without these.
			permissions: arg('press') ? ['clipboard-read', 'clipboard-write'] : [],
		});
		const host = new URL(url);
		await ctx.addCookies([{ name: 'bz_ab', value: `hero=${arm}`, domain: host.hostname, path: '/' }]);
		const errors: string[] = [];
		const files: string[] = [];
		const page = await ctx.newPage();
		if (flag('flash')) {
			// Frames run as usual until the scene's light jumps up; from then no frame callback runs, so the canvas keeps the flash.
			await page.addInitScript(() => {
				const real = window.requestAnimationFrame.bind(window);
				const state = { held: false, was: Number.NaN };
				Object.assign(window, { bzFlash: state });
				window.requestAnimationFrame = (cb) =>
					real((t) => {
						if (state.held) return;
						cb(t);
						const now = Number(document.querySelector<HTMLElement>('.hero')?.style.getPropertyValue('--scene-light') || Number.NaN);
						if (now - state.was >= 0.2) state.held = true;
						if (Number.isFinite(now)) state.was = now;
					});
			});
		}
		page.on('console', (m) => {
			if (m.type() === 'error' || m.type() === 'warning') errors.push(`[${m.type()}] ${m.text()}`);
		});
		page.on('pageerror', (e) => errors.push(`[pageerror] ${e.message}`));
		await page.goto(url, { waitUntil: 'networkidle', timeout: 30_000 });
		await page.evaluate(() => document.fonts.ready.then(() => undefined));
		await page.mouse.move(1, 1);
		await page.waitForTimeout(wait);
		const flash = flag('flash')
			? await page
					.waitForFunction(() => (window as unknown as { bzFlash?: { held: boolean } }).bzFlash?.held === true, undefined, { timeout: 60_000, polling: 50 })
					.then(() => true, () => false)
			: undefined;
		const contrast = contrastIn ? await contrastOver(page, contrastIn) : undefined;
		const press = arg('press');
		if (press) {
			await page.locator(press).first().click();
			await page.waitForTimeout(Number(arg('press-wait') ?? 250));
		}

		if (flash !== undefined || flag('top')) {
			const top = `${out}/${name}-${size}${tag}-top.${ext}`;
			await page.screenshot({ path: top, ...shotOpts });
			files.push(top);
		} else if (clip) {
			const el = page.locator(clip).first();
			await el.evaluate((e) => e.scrollIntoView({ block: 'center' }));
			await page.waitForTimeout(300);
			await settled(page);
			const file = `${out}/${name}-${size}${tag}-clip.${ext}`;
			await el.screenshot({ path: file, ...shotOpts });
			files.push(file);
		} else {
			const top = `${out}/${name}-${size}${tag}-top.${ext}`;
			await page.screenshot({ path: top, ...shotOpts });
			files.push(top);
			// Down the page a viewport at a time, shooting each with --tiles. Without it the walk still happens: what
			// starts when it scrolls into view (a seal's press, a lazy image) is then in its end state in the full page.
			const total = await page.evaluate(() => document.documentElement.scrollHeight);
			for (let n = 1, y = s.height; y < total; n++, y += s.height) {
				await page.evaluate((to) => scrollTo(0, to), y);
				await page.waitForTimeout(flag('tiles') ? 350 : 120);
				if (!flag('tiles')) continue;
				await settled(page);
				const file = `${out}/${name}-${size}${tag}-tile-${String(n).padStart(2, '0')}.${ext}`;
				await page.screenshot({ path: file, ...shotOpts });
				files.push(file);
			}
			await page.evaluate(() => scrollTo(0, 0));
			await page.waitForTimeout(700);
			// The scoreboard replays one rebuild at its real length when it first comes into view: the picture waits for it.
			await page.waitForFunction(() => !document.querySelector('[data-run="on"]'), undefined, { timeout: 40_000 });
			// Chrome captures at most 16384 device px in one picture and repeats the page's top below that, so a taller
			// page is shot in parts, top to bottom.
			const dpr = scale ?? s.scale;
			const part = Math.floor(MAX_CAPTURE / dpr);
			if (total <= part) {
				const full = `${out}/${name}-${size}${tag}-full.${ext}`;
				await page.screenshot({ path: full, fullPage: true, ...shotOpts });
				files.push(full);
			} else {
				for (let n = 1, y = 0; y < total; n++, y += part) {
					const file = `${out}/${name}-${size}${tag}-full-${n}.${ext}`;
					await page.screenshot({ path: file, fullPage: true, clip: { x: 0, y, width: s.width, height: Math.min(part, total - y) }, ...shotOpts });
					files.push(file);
				}
			}
		}

		const audit = await page.evaluate((mobile): Audit => {
			const vw = document.documentElement.clientWidth;
			const label = (e: Element) => {
				const cls = typeof e.className === 'string' && e.className ? `.${e.className.trim().split(/\s+/).join('.')}` : '';
				return `${e.tagName.toLowerCase()}${e.id ? `#${e.id}` : ''}${cls}`;
			};
			// What sticks out of the viewport sideways, unless an ancestor clips or scrolls it.
			const clipped = (e: Element): boolean => {
				for (let p = e.parentElement; p && p !== document.body; p = p.parentElement) {
					const o = getComputedStyle(p).overflowX;
					if (o !== 'visible') return true;
				}
				return false;
			};
			const sticksOut: string[] = [];
			for (const e of document.querySelectorAll('body *')) {
				const r = e.getBoundingClientRect();
				if (r.width === 0 || r.height === 0) continue;
				if ((r.right > vw + 1 || r.left < -1) && !clipped(e) && getComputedStyle(e).position !== 'fixed') sticksOut.push(`${label(e)} ${Math.round(r.left)}..${Math.round(r.right)}`);
			}
			const smallTargets: string[] = [];
			if (mobile) {
				for (const e of document.querySelectorAll<HTMLElement>('a[href], button')) {
					const r = e.getBoundingClientRect();
					if (r.width === 0 || r.height === 0 || e.closest('[aria-hidden="true"], [hidden]')) continue;
					// A link inside a sentence is text, and is exempt (WCAG 2.5.8, "inline").
					const inline = getComputedStyle(e).display === 'inline' && !!e.parentElement && (e.parentElement.textContent ?? '').trim().length > (e.textContent ?? '').trim().length + 12;
					if (!inline && (r.width < 44 || r.height < 44)) smallTargets.push(`${label(e)} ${Math.round(r.width)}x${Math.round(r.height)}`);
				}
			}
			return {
				overflowX: document.documentElement.scrollWidth - vw,
				sticksOut: sticksOut.slice(0, 12),
				smallTargets,
				heroLive: document.querySelector('[data-hero]')?.hasAttribute('data-live') ?? false,
				heroStill: document.querySelector('[data-hero]:not([data-live])') !== null,
				fonts: [...new Set([...document.fonts].filter((f) => f.status === 'loaded').map((f) => `${f.family.replace(/["']/g, '')} ${f.weight}`))],
				height: document.documentElement.scrollHeight,
			};
		}, s.mobile);
		summary[size] = { files, errors, ...audit, ...(flash !== undefined ? { flash } : {}), ...(contrast ? { contrast } : {}) };
		await ctx.close();
	}
} finally {
	await browser.close();
}
// A scene that should be live and is a still: say so first and loudly (the usual cause is a hero bundle built from
// another lane's half-edited tree; every picture and contrast figure of the opening is then the still's).
const stills = Object.entries(summary).filter(([, v]) => v.heroStill).map(([k]) => k);
if (stills.length && !flag('no-gpu')) console.error(`WARNING: the opening scene did not start at ${stills.join(', ')}: these are pictures of the still (see "errors").`);
console.log(JSON.stringify(summary, null, 2));

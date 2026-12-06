/**
 * Renders the pictures the home page takes from the scene "First fire" besides the scene lane's own stills (the
 * opening's pair, `bun scripts/hero-shot.ts --brand`, and the ending's night pair, static/brand/first-fire-night*.webp):
 *
 *   static/brand/world/<name>-day.webp, <name>-night.webp   the manual's art (gen/home.ts renderArt), 1480x520: a
 *                                                           closer look at one thing in the scene, by day for the
 *                                                           light page and by firelight for the dark one
 *   static/og.png                                           the link preview, 1200x630: the ending's night still
 *                                                           (static/brand/first-fire-night.webp) with the logo and
 *                                                           the page's headline over it, in the page's faces
 *
 *   bun scripts/world-art.ts                    # all of them
 *   bun scripts/world-art.ts --only tapes,og    # some: an art (both halves), one half (`tapes-night`), or `og`
 *   bun scripts/world-art.ts --sheet <dir>      # also writes <dir>/world-day.png and world-night.png to judge them
 *
 * The recipes (each art's frame point, zoom and second of the scene's clock; og's still and fonts) are in
 * scripts/pictures.ts, and each picture made is recorded in scripts/pictures.json with its inputs: `bun
 * scripts/pictures.ts` says which are stale, and site-ship re-renders those from the commit it ships. The arts are one
 * run of scripts/hero-shot.ts --plan (Google Chrome with WebGPU, no dev server), each a 16:9 frame (where --zoom's
 * centre is the frame point it names) cut to its strip here; og.png needs only Chrome and ImageMagick. The headline on
 * og.png is scripts/og-card.ts's (og.mp4 sets the same card).
 */
import { mkdir, mkdtemp, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { chromium } from 'playwright-core';
import { flameSvg } from '../gen/home';
import type { Shot } from './hero-shot';
import { cardHtml } from './og-card';
import { type Art, type Og, PICTURES, record, snapshot } from './pictures';

const CHROME = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
const root = path.join(import.meta.dirname, '..');

const ARTS = Object.fromEntries(Object.entries(PICTURES).filter((e): e is [string, Art] => e[1].kind === 'art'));
const OG = PICTURES.og as Og;

function arg(name: string): string | undefined {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
}
const only = arg('only')?.split(',');
/** An art's picture is named `<art>-<day|night>`; `--only tapes` takes both halves. */
const wants = (name: string) => !only || only.includes(name) || only.includes(name.replace(/-(day|night)$/, ''));
for (const n of only ?? []) if (!(n in PICTURES && PICTURES[n]!.kind !== 'still') && !Object.keys(ARTS).some((a) => a.startsWith(`${n}-`))) throw new Error(`--only: no art or og named "${n}"`);

const tmp = await mkdtemp(path.join(tmpdir(), 'world-art-'));

/** One run of hero-shot for every frame of a plan, in one browser. A render can fail while the scene's files are mid-edit: it throws. */
async function shots(plan: Shot[]): Promise<void> {
	const file = path.join(tmp, 'plan.json');
	await Bun.write(file, JSON.stringify(plan));
	const args = ['--plan', file];
	const p = Bun.spawn(['bun', path.join(root, 'scripts/hero-shot.ts'), ...args], { cwd: root, stdout: 'pipe', stderr: 'pipe' });
	const timer = setTimeout(() => p.kill(), 60_000 + plan.length * 20_000);
	const code = await p.exited;
	clearTimeout(timer);
	if (code !== 0) throw new Error(`hero-shot ${args.join(' ')}: ${(await new Response(p.stderr).text()).trim().split('\n').slice(-3).join(' | ')}`);
}

const server = Bun.serve({
	port: 0,
	async fetch(req) {
		const u = new URL(req.url);
		if (u.pathname === '/') return new Response('<!doctype html><meta charset="utf-8"><body></body>', { headers: { 'content-type': 'text/html' } });
		const file = u.pathname.startsWith('/tmp/') ? path.join(tmp, u.pathname.slice(5)) : path.join(root, 'static', u.pathname);
		const f = Bun.file(file);
		return (await f.exists()) ? new Response(f) : new Response('not found', { status: 404 });
	},
});
const base = `http://localhost:${server.port}`;
// No GPU in this browser (the scene is drawn by hero-shot's): the strips' cuts and og's scaled still and type are then
// rasterised on the CPU, the same bytes every run (with the GPU, one og.png of six renders differed in one pixel).
const browser = await chromium.launch({ executablePath: CHROME, headless: true, args: ['--disable-gpu'] });

try {
	const page = await (await browser.newContext({ viewport: { width: OG.size[0], height: OG.size[1] }, deviceScaleFactor: 1 })).newPage();
	await page.goto(`${base}/`, { waitUntil: 'load', timeout: 30_000 });

	/** Cuts the middle strip out of a rendered frame and returns it as WebP bytes (Chrome's encoder; ImageMagick here has none). */
	const strip = async (png: string, [w, h]: [number, number], quality: number): Promise<Buffer> => {
		const b64 = await page.evaluate(
			async ([src, w, h, q]) => {
				const img = new Image();
				img.src = src;
				await img.decode();
				const c = new OffscreenCanvas(w, h);
				c.getContext('2d')!.drawImage(img, 0, Math.round((img.naturalHeight - h) / 2), w, h, 0, 0, w, h);
				const bytes = new Uint8Array(await (await c.convertToBlob({ type: 'image/webp', quality: q })).arrayBuffer());
				let bin = '';
				for (let i = 0; i < bytes.length; i += 0x8000) bin += String.fromCharCode(...bytes.subarray(i, i + 0x8000));
				return btoa(bin);
			},
			[`${base}/tmp/${path.basename(png)}`, w, h, quality] as const,
		);
		return Buffer.from(b64, 'base64');
	};

	await mkdir(path.join(root, 'static/brand/world'), { recursive: true });
	const arts = Object.keys(ARTS).filter(wants);
	if (arts.length) {
		// The inputs as they were before the render: pictures.ts `record` refuses if they moved meanwhile.
		const before = await snapshot(root, arts);
		const png = (name: string) => path.join(tmp, `${name}.png`);
		await shots(arts.map((n) => ({ out: png(n), phone: false, time: ARTS[n]!.time, width: ARTS[n]!.frame[0], height: ARTS[n]!.frame[1], zoom: [ARTS[n]!.at[0], ARTS[n]!.at[1], ARTS[n]!.zoom], quality: 1 })));
		for (const n of arts) {
			const a = ARTS[n]!;
			const out = path.join(root, a.file);
			const bytes = await strip(png(n), a.strip, a.quality);
			await Bun.write(out, bytes);
			console.log(JSON.stringify({ file: out, bytes: bytes.length, size: a.strip, time: a.time }));
		}
		await record(root, before);
	}

	const sheetDir = arg('sheet');
	if (sheetDir) {
		await mkdir(sheetDir, { recursive: true });
		for (const when of ['day', 'night']) {
			const names = Object.keys(ARTS).filter((n) => n.endsWith(`-${when}`) && Bun.file(path.join(tmp, `${n}.png`)).size > 0);
			if (!names.length) continue;
			const [sw, sh] = ARTS[names[0]!]!.strip;
			const p = Bun.spawn(['magick', ...names.map((n) => path.join(tmp, `${n}.png`)), '-gravity', 'center', '-crop', `${sw}x${sh}+0+0`, '+repage', '-append', '-resize', '50%', path.join(sheetDir, `world-${when}.png`)], { stderr: 'pipe' });
			if ((await p.exited) !== 0) throw new Error(`magick: ${await new Response(p.stderr).text()}`);
		}
	}

	if (wants('og')) {
		const before = await snapshot(root, ['og']);
		const fonts = OG.fonts.map((f) => `${base}/${path.relative('static', f)}`);
		// The link preview: the ending's night still under the card (scripts/og-card.ts, which og.mp4 shares).
		await page.setContent(cardHtml({ size: OG.size, fonts, flame: flameSvg(), still: `${base}/${path.relative('static', OG.still)}` }), { waitUntil: 'load' });
		await page.evaluate(async () => {
			await document.fonts.ready;
			await (document.querySelector('img') as HTMLImageElement).decode();
		});
		const raw = path.join(tmp, 'og-raw.png');
		await page.screenshot({ path: raw, type: 'png' });
		// The scene has many colours; 255 of them, undithered, keep its pixels crisp and the file a third the size.
		const out = path.join(root, OG.file);
		const p = Bun.spawn(['magick', raw, '-dither', 'None', '-colors', '255', '-strip', `PNG8:${out}`], { stderr: 'pipe' });
		if ((await p.exited) !== 0) throw new Error(`magick: ${await new Response(p.stderr).text()}`);
		console.log(JSON.stringify({ file: out, bytes: Bun.file(out).size, size: OG.size }));
		await record(root, before);
	}
} finally {
	await browser.close();
	server.stop(true);
	await rm(tmp, { recursive: true, force: true });
}

/**
 * How soon the home page's opening scene ("First fire") shows and plays, measured in headless Chrome (WebGPU on
 * Metal), and held to budgets. Each run is one navigation; times are ms from its start:
 *
 *   still     the hero's still (`figure.print .print-still img`) painted: its largest-contentful-paint entry
 *   fcp       the first contentful paint of anything
 *   heroJs    dist/js/hero.js requested and received (resource timing)
 *   adapter   navigator.gpu.requestAdapter called / resolved; `device` likewise requestDevice
 *   pipes     the first render or compute pipeline asked for / the last one ready
 *   model     the meshes built (mount.ts's `hero:model` mark, where the page sets it)
 *   frame     the first frame encoded (the first getCurrentTexture on the canvas)
 *   live      `data-live` set on the figure: the first frame is on the canvas and it starts to show over the still
 *   moving    the first frame submitted after `live`: the scene is moving on screen
 *
 * It measures through an init script that wraps the WebGPU entry points and observes the paints (no change to the
 * page), so it measures the deployed page the same way as a local build.
 *
 *   bun scripts/hero-startup-check.ts                       # the check: this site's dist/ (bun run build first), budgets
 *   bun scripts/hero-startup-check.ts --measure --runs 5    # the table only, no budgets
 *   bun scripts/hero-startup-check.ts --url https://ix.dev/blaze/ --measure   # the live page (its real network)
 *   bun scripts/hero-startup-check.ts --dir <site dir>      # another tree's dist/ (an archive of a commit: the before)
 *   bun scripts/hero-startup-check.ts --film <dir>          # also a filmstrip of each config's first 2 s (first run)
 *   bun scripts/hero-startup-check.ts --trace <dir>         # also a Chrome trace of each config's first run
 *   bun scripts/hero-startup-check.ts --measure --swap      # also the swap's pixel diff (below)
 *   bun scripts/hero-startup-check.ts --plant nopreload|serial|floor|slow   # a planted fault: the check must fail
 *   bun scripts/hero-startup-check.ts --base <site dir>     # the check against a built base tree, timed alternately (below)
 *   bun scripts/hero-startup-check.ts --rev <commit> --base-rev <commit> --profiles phone --cache cold --runs 5   # two commits, each archived and built, timed alternately
 *
 * Profiles: `desktop` is 1440x900 at 2x, unthrottled; `phone` is 390x844 at 3x, touch, with Lighthouse's mobile
 * throttling (150 ms round trip, 1.6 Mbit/s down, 750 kbit/s up, the main thread 4x slower; the GPU is not slowed).
 * `cold` is a fresh browser profile each run (no HTTP cache, no compiled-shader cache); `warm` is a second visit in
 * the same profile. --profiles desktop,phone and --cache cold,warm choose (the check runs desktop cold and warm and
 * phone cold).
 *
 * The local server stands in for the worker: dist/ under /blaze/ over HTTP/2 and TLS (one connection, as Cloudflare
 * serves it), the worker's own asset headers (worker/http.ts `assetHeaders`, which sets the caching), ETags with 304s,
 * brotli for text, the home page `private, no-cache`. DevTools' throttling shares the phone's bandwidth evenly among
 * the requests in flight, whatever their priority, so on the phone cold the still arrives later here than a real
 * network that honours `fetchpriority` would bring it; the check holds it to a time there, not to the first paint.
 *
 * What the check holds (`BUDGET`, the medians of measured runs with a margin), and why each part is there:
 *   - the still is painted at the first contentful paint (`still - fcp` under `STILL_LAG`; the phone cold by
 *     `BUDGET`'s `still`): the picture is there before any script runs;
 *   - the swap shows nothing (`swap`): the page is loaded with the live scene's first frame held, then the figure is
 *     shot once with the still shown and once with the canvas, and the two compared in 16 px boxes; at most
 *     `SWAP_OVER` of the boxes may differ. The live clock starts on the still's second and step and the wind's swing on the
 *     still's way (sky.ts `Spell.turn`), so the two are one picture; a still left stale by a change to the scene fails here too (pictures.ts re-renders it);
 *   - live and moving within budget per profile and cache;
 *   - the causes, directly (rule test-the-cause): hero.js is asked for before home.js has arrived (the page
 *     preloads it, so the scene's script never waits on the page's), and the adapter is asked for before the meshes
 *     are built (`adapter[0] < model`: the GPU's start-up overlaps the model's making). A run that breaks either fails
 *     whatever its times.
 * The plants, each of which must fail the check: --plant nopreload serves the page without its modulepreload of
 * hero.js; --plant serial bundles hero.js with the GPU's start and the story's walk waiting for the model (the start
 * one after another, as it was); --plant floor takes the live clock's step down instead of to the nearest (the first
 * frame a step behind the still: the swap jumps).
 */
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync } from 'node:fs';
import { createSecureServer } from 'node:http2';
import type { AddressInfo } from 'node:net';
import { tmpdir } from 'node:os';
import { mkdir, writeFile } from 'node:fs/promises';
import { join, resolve } from 'node:path';
import { brotliCompressSync, constants as zlib } from 'node:zlib';
import { archiveSite } from './archive-site';
import { type Browser, type BrowserContext, type CDPSession, chromium, type Page } from 'playwright-core';

const CHROME = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
const SITE = join(import.meta.dir, '..');

const argv = process.argv.slice(2);
const arg = (name: string) => {
	const i = argv.indexOf(`--${name}`);
	return i >= 0 ? argv[i + 1] : undefined;
};
const has = (name: string) => argv.includes(`--${name}`);

type Profile = 'desktop' | 'phone';
type Cache = 'cold' | 'warm';
const PROFILES: Record<Profile, { width: number; height: number; scale: number; mobile: boolean; throttle: boolean }> = {
	desktop: { width: 1440, height: 900, scale: 2, mobile: false, throttle: false },
	phone: { width: 390, height: 844, scale: 3, mobile: true, throttle: true },
};
/** Lighthouse's mobile throttling (slow 4G and a 4x slower main thread). */
const SLOW4G = { latency: 150, downloadThroughput: (1638.4 * 1024) / 8, uploadThroughput: (750 * 1024) / 8 };
const CPU_SLOWDOWN = 4;

/**
 * Budgets in ms from navigation start, by profile and cache: the medians measured on 2026-12-06 after the opening's
 * simulation was restored from its record (story.ts `opening`), its files named by their bytes and the model's
 * worker started by the page's script, with about a quarter's margin (desktop cold: live 814, moving 830; warm 739,
 * 755; phone cold 5395, 5406, the still 2336; warm 2903, 2916; before the record: desktop cold 998, 1015; warm 1011,
 * 1027; phone cold 6521, 6533; warm 3983, 3993; the serial start-up: desktop cold 1812, 1829; phone cold 8246, 8268).
 * The desktop's are wider: its time is the model's worker and the walk, all CPU, and with the Mac at a load of 40 to
 * 60 (other lanes' builds) the same commit measured live 1080, moving 1095 cold and 953, 969 warm.
 * `STILL_LAG`: how long after the first contentful paint the still may be painted (not the phone cold, whose
 * throttled bandwidth is shared: see above).
 */
const BUDGET: Record<`${Profile}-${Cache}`, { live: number; moving: number; still?: number }> = {
	'desktop-cold': { live: 1150, moving: 1175 },
	'desktop-warm': { live: 1050, moving: 1075 },
	'phone-cold': { live: 6800, moving: 6900, still: 2900 },
	'phone-warm': { live: 3650, moving: 3700 },
};
const STILL_LAG = 50;
/**
 * `--base <site dir>` (or STARTUP_BASE, as site-ship sets it to the last shipped commit, built): each run of this tree
 * is followed by one of the base in the same minute, and a median over `BUDGET` fails only when it is also more than
 * `LOAD_MARGIN` over the base's median. On a Mac busy with other lanes' runs both go over together (the same tree
 * measured live 945 to 1117 ms desktop cold within ten minutes, 2026-12-06), so the absolute budget alone is load, not
 * the change; against the base it is the change. The run's own failures (never live, no preload, start-up in series,
 * the still) hold either way.
 */
const LOAD_MARGIN: Record<Profile, number> = { desktop: 100, phone: 400 };
/**
 * The share of the picture's 16 px boxes that may change when the live scene takes over from the still (`swap`).
 * Measured: 0.16 to 0.18% on the desktop (the art pixels' lattice) and none on the phone; the floor plant, its first
 * frame a step behind, 0.37 to 0.41% and 0.44%; a random wind (before `Spell.turn`) up to 1.3%.
 */
const SWAP_OVER: Record<Profile, number> = { desktop: 0.0027, phone: 0.0015 };

/** What the init script gathers on the page: named times (ms from navigation start) and counts. */
const INIT = `(() => {
	const T = (window.__hs = { t: {}, n: { shader: 0, pipe: 0, pipeDone: 0, submit: 0 } });
	const at = () => performance.now();
	const once = (k, v = at()) => { if (!(k in T.t)) T.t[k] = v; };
	try {
		new PerformanceObserver((l) => {
			for (const e of l.getEntries()) {
				const t = e.renderTime || e.loadTime || e.startTime;
				if (e.element && e.element.closest && e.element.closest('.print-still')) once('still', t);
				else once('lcpOther', t);
			}
		}).observe({ type: 'largest-contentful-paint', buffered: true });
		new PerformanceObserver((l) => {
			for (const e of l.getEntries()) if (e.name === 'first-contentful-paint') once('fcp', e.startTime);
		}).observe({ type: 'paint', buffered: true });
		new PerformanceObserver((l) => {
			for (const e of l.getEntries()) if (e.name.startsWith('hero:')) once(e.name.slice(5), e.startTime);
		}).observe({ type: 'mark', buffered: true });
	} catch {}
	// (Largest-contentful-paint leaves out an image that fills the viewport, as the still does: Element Timing names it.)
	new MutationObserver((ms) => {
		for (const m of ms) for (const n of m.addedNodes) if (n.nodeName === 'IMG' && n.closest && n.closest('.print-still')) n.setAttribute('elementtiming', 'hero-still');
	}).observe(document, { childList: true, subtree: true });
	try {
		new PerformanceObserver((l) => {
			for (const e of l.getEntries()) if (e.identifier === 'hero-still') once('still', e.renderTime || e.loadTime);
		}).observe({ type: 'element', buffered: true });
	} catch {}
	new MutationObserver((ms) => {
		for (const m of ms) if (m.attributeName === 'data-live' && m.target.hasAttribute('data-live')) once('live');
	}).observe(document, { attributes: true, subtree: true, attributeFilter: ['data-live'] });
	// (--swap: no animation frame runs after the first frame is drawn, so the canvas holds it to be compared.)
	const freeze = location.search.includes('startup-swap');
	if (freeze) {
		const raf = window.requestAnimationFrame.bind(window);
		window.requestAnimationFrame = (cb) => (T.frozen ? 0 : raf(cb));
	}
	if (!('gpu' in navigator) || !self.GPU) return;
	const wrap = (proto, name, before, after) => {
		const f = proto[name];
		if (!f) return;
		proto[name] = function (...a) {
			before && before();
			const r = f.apply(this, a);
			if (after && r && typeof r.then === 'function') r.then(() => after(), () => {});
			return r;
		};
	};
	wrap(GPU.prototype, 'requestAdapter', () => once('adapter0'), () => once('adapter1'));
	wrap(GPUAdapter.prototype, 'requestDevice', () => once('device0'), () => once('device1'));
	wrap(GPUDevice.prototype, 'createShaderModule', () => { once('shader0'); T.n.shader++; });
	const pipe = () => { once('pipe0'); T.n.pipe++; };
	const ready = () => { T.n.pipeDone++; T.t.pipe1 = at(); };
	wrap(GPUDevice.prototype, 'createRenderPipelineAsync', pipe, ready);
	wrap(GPUDevice.prototype, 'createComputePipelineAsync', pipe, ready);
	wrap(GPUCanvasContext.prototype, 'getCurrentTexture', () => {
		once('frame');
		if (freeze) T.frozen = true;
	});
	wrap(GPUQueue.prototype, 'submit', () => {
		T.n.submit++;
		if ('live' in T.t) once('moving');
	});
})();`;

type Run = Record<string, number>;

/** One page load: the named times, and the resources' request and arrival. */
async function collect(page: Page, waitMs: number): Promise<Run> {
	await page.waitForFunction(() => 'moving' in ((window as unknown as { __hs: { t: Record<string, number> } }).__hs?.t ?? {}), undefined, { timeout: waitMs }).catch(() => {});
	// (The still's paint entry can come a frame after it is painted.)
	await page.waitForTimeout(100);
	return page.evaluate(() => {
		const hs = (window as unknown as { __hs: { t: Record<string, number>; n: Record<string, number> } }).__hs;
		const out: Record<string, number> = { ...hs.t };
		const nav = performance.getEntriesByType('navigation')[0] as PerformanceNavigationTiming | undefined;
		if (nav) {
			out.ttfb = nav.responseStart;
			out.html = nav.responseEnd;
			out.dcl = nav.domContentLoadedEventEnd;
		}
		// The opening's files are named by their bytes (gen/build.ts `immutable`): which is which, the page says.
		const fig = document.querySelector<HTMLElement>('figure[data-hero]');
		const abs = (u: string | null | undefined) => (u ? new URL(u, location.href).href : '-');
		const names = new Map([
			[abs(fig?.dataset.hero), 'heroJs'],
			[abs(document.querySelector('script[type="module"][src]')?.getAttribute('src')), 'homeJs'],
			[abs(fig?.querySelector('img')?.getAttribute('src')), 'stillImg'],
			[abs(fig?.querySelector('source')?.getAttribute('srcset')), 'stillImg'],
		]);
		for (const r of performance.getEntriesByType('resource') as PerformanceResourceTiming[]) {
			const key = names.get(r.name) ?? (/blaze-home\.css/.test(r.name) ? 'css' : '');
			if (key && !(`${key}0` in out)) {
				out[`${key}0`] = r.startTime;
				out[`${key}1`] = r.responseEnd;
			}
		}
		for (const [k, v] of Object.entries(hs.n)) out[`n_${k}`] = v;
		return out;
	});
}

/** The page served as the worker serves it: dist/ under /blaze/. `plant` edits what is served. */
function serve(dir: string, plant: string | undefined, heroJs: string | undefined) {
	const dist = join(dir, 'dist');
	if (!existsSync(join(dist, 'index.html'))) throw new Error(`hero-startup-check: ${dist}/index.html is missing: run \`bun run build\` in ${dir} first`);
	const http = import(join(dir, 'worker/http.ts')) as Promise<{ assetHeaders(res: Response, path?: string): Response }>;
	const packed = new Map<string, { body: Uint8Array; br: Uint8Array | null; etag: string; type: string }>();
	// The scene's script as the page names it (by its bytes, gen/build.ts `immutable`), in dist/: what a plant replaces.
	const heroRel = Bun.file(join(dist, 'index.html'))
		.text()
		.then((html) => {
			const named = /data-hero="\/blaze\/([^"]+)"/.exec(html)?.[1];
			if (!named) throw new Error(`hero-startup-check: ${dist}/index.html names no scene script (data-hero) under /blaze/`);
			return named;
		});
	const text = /^(text\/|application\/(javascript|json|wasm)|image\/svg)/;
	const load = async (rel: string) => {
		let hit = packed.get(rel);
		if (hit) return hit;
		const f = Bun.file(join(dist, rel));
		if (!(await f.exists())) return null;
		let body: Uint8Array = new Uint8Array(await f.arrayBuffer());
		if (rel === 'index.html' && plant === 'nopreload') {
			const html = new TextDecoder().decode(body);
			const cut = html.replace(/<link rel="modulepreload"[^>]*>\n?/, '');
			if (cut === html) throw new Error('hero-startup-check: --plant nopreload: the page has no modulepreload of hero.js to take out');
			body = new TextEncoder().encode(cut);
		}
		if (rel === (await heroRel) && heroJs) body = new TextEncoder().encode(heroJs);
		const type = f.type.replace(/;.*/, '');
		hit = { body, br: text.test(type) ? brotliCompressSync(body, { params: { [zlib.BROTLI_PARAM_QUALITY]: 9 } }) : null, etag: `"${createHash('sha256').update(body).digest('hex').slice(0, 20)}"`, type: f.type };
		packed.set(rel, hit);
		return hit;
	};
	const answer = async (path: string, accept: string, ifNoneMatch: string | undefined): Promise<{ status: number; headers: Headers; body: Uint8Array | null }> => {
		if (!path.startsWith('/blaze/')) return { status: 404, headers: new Headers(), body: null };
		const p = path.slice('/blaze'.length);
		const rel = p === '/' ? 'index.html' : p.slice(1);
		const hit = await load(rel);
		if (!hit) return { status: 404, headers: new Headers(), body: null };
		const headers = new Headers({ 'content-type': hit.type, etag: hit.etag, 'cache-control': 'public, max-age=0, must-revalidate' });
		const useBr = !!hit.br && accept.includes('br');
		if (useBr) headers.set('content-encoding', 'br');
		const res = (await http).assetHeaders(new Response(null, { headers }), p === '/' ? '/' : p);
		if (p === '/') res.headers.set('cache-control', 'private, no-cache');
		if (ifNoneMatch === hit.etag) return { status: 304, headers: res.headers, body: null };
		return { status: 200, headers: res.headers, body: useBr ? hit.br : hit.body };
	};
	// HTTP/2 over TLS, as Cloudflare serves the site: one connection, the browser's priorities (HTTP/1.1's six
	// connections would share the phone's bandwidth evenly and hide what fetchpriority does). The certificate is made
	// here and trusted by its key (`--ignore-certificate-errors-spki-list`), so Chrome caches what it fetches.
	const server = createSecureServer({ ...TLS, allowHTTP1: true }, (req, res) => {
		void answer(new URL(req.url, 'https://127.0.0.1').pathname, String(req.headers['accept-encoding'] ?? ''), req.headers['if-none-match'] as string | undefined).then(({ status, headers, body }) => {
			const h: Record<string, string> = {};
			headers.forEach((v, k) => (h[k] = v));
			res.writeHead(status, h);
			res.end(body ?? undefined);
		});
	});
	const port = new Promise<number>((ok) => server.listen(0, '127.0.0.1', () => ok((server.address() as AddressInfo).port)));
	return { url: port.then((n) => `https://127.0.0.1:${n}/blaze/`), stop: () => server.close() };
}

/** A self-signed certificate for 127.0.0.1 (openssl), and its key's SPKI digest, which Chrome is told to trust. */
function makeTls(): { key: Buffer; cert: Buffer; spki: string } {
	const dir = mkdtempSync(join(tmpdir(), 'hero-startup-'));
	const run = (cmd: string[], input?: Buffer) => {
		const r = Bun.spawnSync(cmd, { stdin: input ?? 'ignore', stdout: 'pipe', stderr: 'pipe' });
		if (r.exitCode !== 0) throw new Error(`hero-startup-check: ${cmd.join(' ')}: ${r.stderr.toString()}`);
		return r.stdout;
	};
	run(['openssl', 'req', '-x509', '-newkey', 'rsa:2048', '-nodes', '-keyout', join(dir, 'key.pem'), '-out', join(dir, 'cert.pem'), '-days', '2', '-subj', '/CN=127.0.0.1', '-addext', 'subjectAltName=IP:127.0.0.1']);
	const cert = readFileSync(join(dir, 'cert.pem'));
	const pub = run(['openssl', 'x509', '-pubkey', '-noout'], cert);
	const der = run(['openssl', 'pkey', '-pubin', '-outform', 'der'], pub);
	const spki = createHash('sha256').update(der).digest('base64');
	return { key: readFileSync(join(dir, 'key.pem')), cert, spki };
}
const TLS = makeTls();

/**
 * The plants in mount.ts, each one text made into another: `serial` starts the GPU and the story's walk only once the
 * model is made (the start one after another); `floor` takes the live clock's step down instead of to the nearest, so
 * the first frame is a step behind the still.
 */
const PLANTS = {
	serial: ['const made = Engine.create(canvas, model, false, hdr).then(', 'const made = model.then(() => Engine.create(canvas, model, false, hdr)).then('],
	floor: ['const s = Math.round(clock * FPS);', 'const s = Math.floor(clock * FPS);'],
	slow: ['const made = Engine.create(canvas, model, false, hdr).then(', 'const made = new Promise((r) => setTimeout(r, 1500)).then(() => Engine.create(canvas, model, false, hdr)).then('],
} as const;
type Plant = keyof typeof PLANTS | 'nopreload';

/** hero.js bundled from `dir`'s client with a plant in mount.ts. */
async function plantedHero(dir: string, plant: keyof typeof PLANTS): Promise<string> {
	const mountTs = join(dir, 'client/lib/hero/mount.ts');
	const src = await Bun.file(mountTs).text();
	const [MARK, planted] = PLANTS[plant];
	if (src.split(MARK).length !== 2) throw new Error(`hero-startup-check: --plant ${plant}: mount.ts has no single \`${MARK}\` to change`);
	const built = await Bun.build({
		entrypoints: [join(dir, 'client/hero.ts')],
		target: 'browser',
		format: 'esm',
		minify: true,
		plugins: [
			{
				name: `plant-${plant}`,
				setup(b) {
					b.onLoad({ filter: /client\/lib\/hero\/mount\.ts$/ }, () => ({
						contents: src.replace(MARK, planted),
						loader: 'ts',
					}));
				},
			},
		],
	});
	if (!built.success) throw new Error(built.logs.join('\n'));
	return built.outputs[0]!.text();
}

async function launch(): Promise<Browser> {
	return chromium.launch({ executablePath: CHROME, headless: true, args: ['--enable-unsafe-webgpu', '--enable-features=Vulkan,WebGPU', '--use-angle=metal', '--ignore-gpu-blocklist', `--ignore-certificate-errors-spki-list=${TLS.spki}`] });
}

async function context(browser: Browser, profile: Profile): Promise<BrowserContext> {
	const p = PROFILES[profile];
	return browser.newContext({ viewport: { width: p.width, height: p.height }, deviceScaleFactor: p.scale, isMobile: p.mobile, hasTouch: p.mobile });
}

async function throttle(page: Page, profile: Profile): Promise<CDPSession> {
	const cdp = await page.context().newCDPSession(page);
	if (PROFILES[profile].throttle) {
		await cdp.send('Network.enable');
		await cdp.send('Network.emulateNetworkConditions', { offline: false, ...SLOW4G });
		await cdp.send('Emulation.setCPUThrottlingRate', { rate: CPU_SLOWDOWN });
	}
	return cdp;
}

/** The screencast's frames of one load, each at its time from navigation start. */
type Shot = { t: number; data: string };
async function screencast(cdp: CDPSession, frames: Shot[], origin: () => number) {
	cdp.on('Page.screencastFrame', (f) => {
		frames.push({ t: f.metadata.timestamp! * 1000 - origin(), data: f.data });
		void cdp.send('Page.screencastFrameAck', { sessionId: f.sessionId }).catch(() => {});
	});
	await cdp.send('Page.startScreencast', { format: 'jpeg', quality: 70, maxWidth: 720, maxHeight: 720, everyNthFrame: 1 });
}

/** A filmstrip of 0..2 s every 100 ms (the frame on screen at each), laid out in Chrome and saved as a PNG. */
async function filmstrip(browser: Browser, frames: Shot[], file: string, title: string, profile: Profile) {
	const { width, height } = PROFILES[profile];
	const cols = width > height ? 7 : 11;
	frames.sort((a, b) => a.t - b.t);
	const cells: string[] = [];
	for (let t = 0; t <= 2000; t += 100) {
		const f = [...frames].reverse().find((x) => x.t <= t);
		cells.push(`<figure><div class="f">${f ? `<img src="data:image/jpeg;base64,${f.data}">` : '<div class="blank">nothing painted</div>'}</div><figcaption>${t} ms</figcaption></figure>`);
	}
	const page = await browser.newPage({ viewport: { width: 1800, height: 900 } });
	await page.setContent(
		`<style>body{margin:12px;background:#222;color:#eee;font:13px system-ui}h1{font-size:15px;margin:0 0 8px}main{display:grid;grid-template-columns:repeat(${cols},1fr);gap:6px}figure{margin:0}.f{background:#000;aspect-ratio:${width}/${height};display:flex;align-items:center;justify-content:center;overflow:hidden}.f img{width:100%;height:100%;object-fit:contain}.blank{color:#777}figcaption{text-align:center;padding:2px}</style><h1>${title}</h1><main>${cells.join('')}</main>`,
	);
	await page.screenshot({ path: file, fullPage: true });
	await page.close();
}

/**
 * The swap, compared: the page loaded with `startup-swap` (the init script lets no animation frame run after the
 * first frame is drawn), then the figure shot twice, once with the canvas shown over the still and once with the
 * still alone, and the two compared in boxes of `SWAP_CELL` device pixels (the live picture's art pixel is not the
 * still's on a desktop, 3 device pixels against the still's 2.67, so pixel for pixel they never agree; in 16 px boxes
 * they should). `mean`: the mean difference of a box's
 * channel (0..255); `over`: the share of boxes where a channel is off by more than `SWAP_OFF`.
 */
const SWAP_CELL = 16;
const SWAP_OFF = 24;
async function swap(url: string, profile: Profile, save?: string): Promise<{ mean: number; over: number }> {
	const browser = await launch();
	try {
		const ctx = await context(browser, profile);
		const page = await ctx.newPage();
		await page.addInitScript(INIT);
		await page.goto(`${url}?startup-swap=${Date.now()}`, { waitUntil: 'load', timeout: 60_000 });
		await page.waitForFunction(() => 'frame' in ((window as unknown as { __hs?: { t: Record<string, number> } }).__hs?.t ?? {}), undefined, { timeout: 30_000 });
		await page.waitForTimeout(500);
		const show = (live: boolean) =>
			page.evaluate((live) => {
				const fig = document.querySelector<HTMLElement>('figure.print')!;
				const cv = fig.querySelector<HTMLElement>('canvas.print-live')!;
				const pic = fig.querySelector<HTMLElement>('.print-still')!;
				for (const el of [cv, pic]) el.style.transition = 'none';
				cv.style.opacity = live ? '1' : '0';
				pic.style.visibility = live ? 'hidden' : 'visible';
				const r = fig.getBoundingClientRect();
				const x = Math.max(0, r.left);
				const y = Math.max(0, r.top);
				return { x, y, width: Math.min(innerWidth, r.right) - x, height: Math.min(innerHeight, r.bottom) - y };
			}, live);
		const clip = await show(true);
		await page.waitForTimeout(150);
		const live = (await page.screenshot({ clip })).toString('base64');
		await show(false);
		await page.waitForTimeout(150);
		const still = (await page.screenshot({ clip })).toString('base64');
		// (Compared in a page of its own: the site's policy lets no data: picture load.)
		const cmp = await browser.newPage();
		const got = await cmp.evaluate(
			async ([a, b, cell, off]) => {
				const load = (d: string) => new Promise<HTMLImageElement>((ok, no) => Object.assign(new Image(), { onload() { ok(this as HTMLImageElement); }, onerror: no, src: `data:image/png;base64,${d}` }));
				const [ia, ib] = await Promise.all([load(a), load(b)]);
				const w = Math.max(1, Math.floor(ia.naturalWidth / cell));
				const h = Math.max(1, Math.floor(ia.naturalHeight / cell));
				const px = (img: HTMLImageElement) => {
					const c = new OffscreenCanvas(w, h).getContext('2d')!;
					c.imageSmoothingQuality = 'high';
					c.drawImage(img, 0, 0, w, h);
					return c.getImageData(0, 0, w, h).data;
				};
				const [pa, pb] = [px(ia), px(ib)];
				let sum = 0;
				let over = 0;
				const diff = new OffscreenCanvas(w, h).getContext('2d')!;
				const out = diff.createImageData(w, h);
				for (let i = 0; i < w * h; i++) {
					let worst = 0;
					for (let c = 0; c < 3; c++) {
						const d = Math.abs(pa[i * 4 + c]! - pb[i * 4 + c]!);
						sum += d;
						worst = Math.max(worst, d);
					}
					if (worst > off) over++;
					out.data[i * 4] = out.data[i * 4 + 1] = out.data[i * 4 + 2] = Math.min(255, worst * 4);
					out.data[i * 4 + 3] = 255;
				}
				diff.putImageData(out, 0, 0);
				const png = await (diff.canvas as OffscreenCanvas).convertToBlob({ type: 'image/png' });
				const bytes = new Uint8Array(await png.arrayBuffer());
				let bin = '';
				for (const x of bytes) bin += String.fromCharCode(x);
				return { mean: sum / (w * h * 3), over: over / (w * h), diff: btoa(bin) };
			},
			[live, still, SWAP_CELL, SWAP_OFF] as const,
		);
		if (save) {
			await mkdir(save, { recursive: true });
			for (const [k, v] of [['live', live], ['still', still], ['diff', got.diff]] as const) await writeFile(join(save, `swap-${profile}-${k}.png`), Buffer.from(v, 'base64'));
		}
		return { mean: got.mean, over: got.over };
	} finally {
		await browser.close();
	}
}

const median = (xs: number[]) => {
	const s = xs.filter((x) => Number.isFinite(x)).sort((a, b) => a - b);
	if (!s.length) return Number.NaN;
	const m = s.length >> 1;
	return s.length % 2 ? s[m]! : (s[m - 1]! + s[m]!) / 2;
};

async function measure(url: string, profile: Profile, cache: Cache, runs: number, opts: { film?: string; trace?: string; label: string }): Promise<Run[]> {
	const out: Run[] = [];
	const waitMs = profile === 'phone' ? 30_000 : 15_000;
	const one = async (page: Page, cdp: CDPSession, i: number) => {
		const frames: Shot[] = [];
		let origin = 0;
		const film = opts.film && i === 0;
		if (film) await screencast(cdp, frames, () => origin);
		const go = page.goto(`${url}?startup=${Date.now()}`, { waitUntil: 'commit', timeout: 60_000 });
		await go;
		origin = await page.evaluate(() => performance.timeOrigin);
		const run = await collect(page, waitMs);
		if (film) {
			await page.waitForTimeout(Math.max(0, 2100 - (await page.evaluate(() => performance.now()))));
			await cdp.send('Page.stopScreencast');
			await mkdir(opts.film!, { recursive: true });
			await filmstrip(page.context().browser()!, frames, join(opts.film!, `${opts.label}-${profile}-${cache}.png`), `${opts.label}: ${profile} ${cache}, first 2 s`, profile);
		}
		out.push(run);
	};
	if (cache === 'cold') {
		for (let i = 0; i < runs; i++) {
			const browser = await launch();
			try {
				const ctx = await context(browser, profile);
				const page = await ctx.newPage();
				await page.addInitScript(INIT);
				const cdp = await throttle(page, profile);
				const tracing = opts.trace && i === 0;
				if (tracing) await browser.startTracing(page, { path: join(opts.trace!, `${opts.label}-${profile}-${cache}.json`), screenshots: true, categories: ['devtools.timeline', 'disabled-by-default-devtools.timeline', 'blink.user_timing', 'v8.execute', 'disabled-by-default-v8.cpu_profiler', 'gpu', 'loading', 'netlog'] });
				await one(page, cdp, i);
				if (tracing) await browser.stopTracing();
			} finally {
				await browser.close();
			}
		}
	} else {
		const browser = await launch();
		try {
			const ctx = await context(browser, profile);
			const page = await ctx.newPage();
			await page.addInitScript(INIT);
			const cdp = await throttle(page, profile);
			// The first visit fills the caches; each run after is a later visit.
			await page.goto(url, { waitUntil: 'load', timeout: 60_000 });
			await collect(page, waitMs);
			await page.goto('about:blank');
			for (let i = 0; i < runs; i++) {
				if (opts.trace && i === 0) await browser.startTracing(page, { path: join(opts.trace, `${opts.label}-${profile}-${cache}.json`), screenshots: true, categories: ['devtools.timeline', 'blink.user_timing', 'gpu', 'loading'] });
				await one(page, cdp, i);
				if (opts.trace && i === 0) await browser.stopTracing();
				await page.goto('about:blank');
			}
		} finally {
			await browser.close();
		}
	}
	return out;
}

/** What the start reads that pictures.ts makes: the still under the canvas and the state record the story resumes from. */
const START_PICTURES = ['first-fire', 'first-fire-phone', 'first-fire-state'];
/**
 * `rev`'s site, archived past the shared checkout's half-written files and built: for --rev and --base-rev. The start's
 * pictures are re-rendered first when the commit's are stale (a later layout change refuses its state record, and the
 * page then walks the story from its start: a measure of the stale record, not the commit), as site-ship does.
 */
async function builtAt(rev: string): Promise<string> {
	const { site } = await archiveSite(rev);
	const sh = (what: string, cmd: string[], ms: number, mayFail = false) => {
		const r = Bun.spawnSync(cmd, { cwd: site, stdout: 'pipe', stderr: 'pipe', timeout: ms });
		if (r.exitCode !== 0 && !mayFail) throw new Error(`hero-startup-check: ${what} (${rev}, in ${site}) exited ${r.exitCode}:\n${`${r.stdout}${r.stderr}`.trim().split('\n').slice(-8).join('\n')}`);
		return r.stdout.toString();
	};
	sh('build', ['bun', 'run', 'build'], 300_000);
	const startStale = () => sh('pictures.ts --json', ['bun', 'scripts/pictures.ts', '--json'], 120_000).trim().split('\n').filter(Boolean).map((l) => (JSON.parse(l) as { name: string }).name).filter((n) => START_PICTURES.includes(n));
	const names = startStale();
	if (names.length) {
		console.log(`hero-startup-check: ${rev}'s ${names.join(', ')} stale: re-rendering them`);
		// (It exits 1 while pictures it was not asked for stay stale: whether the start's are made is asked of it again.)
		sh('pictures.ts --render', ['bun', 'scripts/pictures.ts', '--render', '--only', names.join(',')], 900_000, true);
		const left = startStale();
		if (left.length) throw new Error(`hero-startup-check: ${rev}'s ${left.join(', ')} still stale after re-rendering, in ${site}`);
		sh('build', ['bun', 'run', 'build'], 300_000);
	}
	console.log(`hero-startup-check: ${rev} built in ${site}`);
	return site;
}

const COLUMNS = ['ttfb', 'stillImg1', 'fcp', 'still', 'css1', 'homeJs1', 'heroJs0', 'heroJs1', 'adapter0', 'adapter1', 'device1', 'model', 'pipe0', 'pipe1', 'frame', 'live', 'moving'] as const;

async function main() {
	const measureOnly = has('measure') || !!arg('url');
	const runs = Number(arg('runs') ?? (measureOnly ? 5 : 3));
	const plant = arg('plant') as Plant | undefined;
	if (plant && plant !== 'nopreload' && !(plant in PLANTS)) throw new Error(`hero-startup-check: --plant ${plant}: nopreload, ${Object.keys(PLANTS).join(' or ')}`);
	const dir = resolve(arg('rev') ? await builtAt(arg('rev')!) : (arg('dir') ?? SITE));
	const label = arg('label') ?? (arg('url') ? 'live' : 'local');
	const profiles = (arg('profiles') ?? 'desktop,phone').split(',') as Profile[];
	const caches = (arg('cache') ?? 'cold,warm').split(',') as Cache[];
	const configs: [Profile, Cache][] = [];
	for (const p of profiles) for (const c of caches) if (measureOnly || has('profiles') || has('cache') || !(p === 'phone' && c === 'warm')) configs.push([p, c]);
	const served = arg('url') ? null : serve(dir, plant, plant && plant !== 'nopreload' ? await plantedHero(dir, plant) : undefined);
	const url = arg('url') ?? (await served!.url);
	const baseDir = measureOnly ? undefined : arg('base-rev') ? await builtAt(arg('base-rev')!) : (arg('base') ?? process.env.STARTUP_BASE);
	const baseServed = baseDir ? serve(resolve(baseDir), undefined, undefined) : null;
	const baseUrl = baseServed ? await baseServed.url : null;
	const fails: string[] = [];
	const table: Record<string, Record<string, number>> = {};
	try {
		if (!measureOnly || has('swap'))
			for (const profile of profiles) {
				const got = await swap(url, profile, arg('film'));
				console.log(`${label} swap ${profile}: mean ${got.mean.toFixed(2)}, over ${(100 * got.over).toFixed(2)}% (boxes of ${SWAP_CELL} px off by more than ${SWAP_OFF})`);
				if (!measureOnly && got.over > SWAP_OVER[profile]) fails.push(`swap ${profile}: ${(100 * got.over).toFixed(2)}% of the picture changes when the live scene takes over from the still (budget ${(100 * SWAP_OVER[profile]).toFixed(2)}%)`);
			}
		if (plant === 'floor') configs.length = 0;
		for (const [profile, cache] of configs) {
			let got: Run[] = [];
			const baseGot: Run[] = [];
			if (baseUrl) {
				for (let i = 0; i < runs; i++) {
					got.push(...(await measure(url, profile, cache, 1, { film: i ? undefined : arg('film'), trace: i ? undefined : arg('trace'), label })));
					baseGot.push(...(await measure(baseUrl, profile, cache, 1, { label: 'base' })));
				}
			} else got = await measure(url, profile, cache, runs, { film: arg('film'), trace: arg('trace'), label });
			const key = `${profile}-${cache}` as const;
			const med: Record<string, number> = {};
			for (const c of COLUMNS) med[c] = Math.round(median(got.map((r) => r[c] ?? Number.NaN)));
			table[key] = med;
			console.log(`${label} ${key} (median of ${got.length}): ${COLUMNS.map((c) => `${c} ${Number.isNaN(med[c]) ? '-' : med[c]}`).join(', ')}`);
			if (has('json')) for (const r of got) console.log(JSON.stringify({ label, key, ...r }));
			if (measureOnly) continue;
			const b = BUDGET[key];
			for (const [i, r] of got.entries()) {
				const where = `${key} run ${i + 1}`;
				if (!(r.live >= 0)) fails.push(`${where}: the scene never went live`);
				if (!(r.moving >= 0)) fails.push(`${where}: the scene never moved`);
				if (!(r.still >= 0)) fails.push(`${where}: the still was never painted`);
				else if (b.still !== undefined) {
					if (r.still > b.still) fails.push(`${where}: the still was painted at ${Math.round(r.still)} ms (budget ${b.still})`);
				} else if (!(r.fcp >= 0) || r.still - r.fcp > STILL_LAG) fails.push(`${where}: the still was painted ${Math.round(r.still - r.fcp)} ms after the first paint (budget ${STILL_LAG})`);
				if (cache === 'cold' && !(r.heroJs0 < r.homeJs1)) fails.push(`${where}: hero.js was asked for at ${Math.round(r.heroJs0)} ms, after home.js arrived at ${Math.round(r.homeJs1)} ms (no preload: the scene waits on the page's script)`);
				if (!(r.adapter0 < r.model)) fails.push(`${where}: the GPU adapter was asked for at ${Math.round(r.adapter0)} ms, after the meshes were built at ${Math.round(r.model)} ms (start-up in series)`);
			}
			const baseMed = baseGot.length ? { live: Math.round(median(baseGot.map((r) => r.live))), moving: Math.round(median(baseGot.map((r) => r.moving))) } : null;
			// Every column of the base, as of this commit: which step a slower start grew in is read off the two lines.
			if (baseMed) console.log(`base ${key} (median of ${baseGot.length}, alternating with these): ${COLUMNS.map((c) => { const v = Math.round(median(baseGot.map((r) => r[c] ?? Number.NaN))); return `${c} ${Number.isNaN(v) ? '-' : v}`; }).join(', ')}`);
			for (const m of ['live', 'moving'] as const) {
				if (med[m] <= b[m]) continue;
				if (baseMed && med[m] <= baseMed[m] + LOAD_MARGIN[profile]) console.log(`${key}: ${m} at ${med[m]} ms is over its budget ${b[m]}, but within ${LOAD_MARGIN[profile]} ms of the base's ${baseMed[m]} timed alongside: the machine's load, not the change`);
				else fails.push(`${key}: ${m} at ${med[m]} ms (median), budget ${b[m]}${baseMed ? `; the base timed alongside ${baseMed[m]}` : ''}`);
			}
		}
	} finally {
		served?.stop();
		baseServed?.stop();
	}
	if (has('table-json')) console.log(JSON.stringify(table));
	if (measureOnly) return;
	if (fails.length) {
		console.error(`hero-startup-check: FAIL${plant ? ` (planted: ${plant})` : ''}\n  ${fails.join('\n  ')}`);
		process.exit(1);
	}
	console.log(`hero-startup-check: ok${plant ? ` (planted: ${plant}, which should have failed)` : ''}`);
	if (plant) process.exit(2);
}

await main();

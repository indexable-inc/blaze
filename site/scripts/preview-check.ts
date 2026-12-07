/**
 * Checks what a link preview gets from the built site (dist/, `bun gen/build.ts`), served by this worker in `wrangler
 * dev` on this Mac: the page's og:video for iMessage, Discord and Facebook (static/og.mp4, scripts/og-video.ts), og.png
 * for the rest, install.sh for a shell.
 *
 *   bun scripts/preview-check.ts    # site-ship runs it before it deploys; about 10 s
 *
 * In dist/index.html, as built: og:video and og:video:secure_url name https://ix.dev/blaze/og.mp4?v= the first 12 hex
 * digits of dist/og.mp4's sha256, with og:video:type, og:image, and twitter:card before og:type (Discord takes the last
 * layout tag, and only og:type's `video.other` gets its player). Then, from the worker:
 *
 *   crawler:<name>     each preview fetcher's user agent, asking for anything (`Accept: *\/*`, as Meta's and LinkedIn's
 *                      do), gets the page with the og:video tags and the same `?v=`
 *   shell:<name>       curl and wget get install.sh
 *   range              og.mp4 is a 200 with `accept-ranges: bytes`, a range of it a 206 with those bytes, a range past
 *                      its end a 416 (Safari, and Messages with it, plays a video only from a server that answers ranges)
 *   linkpresentation   Apple's LinkPresentation (scripts/lp-probe.swift, compiled with swiftc), what Messages builds its
 *                      preview with, downloads the whole video
 *
 * The page names its media at https://ix.dev, so the served copy of index.html names them on this server instead. Then
 * the same checks again on two planted bugs, each of which must fail them: `range-off` (worker/index.ts serves files
 * without `ranged`: range and linkpresentation fail) and `crawler-off` (worker/index.ts without the preview-fetcher rule:
 * every crawler gets install.sh). A control that passes, or a patch whose text is no longer in worker/index.ts, fails
 * the check. Each run is a scratch folder with a copy of dist/ and worker/, so the tree is not touched.
 */
import { createHash } from 'node:crypto';
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { chromium } from 'playwright-core';

const SITE = path.join(import.meta.dir, '..');
const DIST = path.join(SITE, 'dist');
const ORIGIN = 'https://ix.dev/blaze';

/** Preview fetchers' user agents, as they send them (iMessage's borrows Meta's and X's tokens). */
const CRAWLERS: Record<string, string> = {
	imessage: 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_11_1) AppleWebKit/601.2.4 (KHTML, like Gecko) Version/9.0.1 Safari/601.2.4 facebookexternalhit/1.1 Facebot Twitterbot/1.0',
	facebook: 'facebookexternalhit/1.1 (+http://www.facebook.com/externalhit_uatext.php)',
	x: 'Twitterbot/1.0',
	discord: 'Mozilla/5.0 (compatible; Discordbot/2.0; +https://discordapp.com)',
	slack: 'Slackbot-LinkExpanding 1.0 (+https://api.slack.com/robots)',
	whatsapp: 'WhatsApp/2.23.20.0 A',
	telegram: 'TelegramBot (like TwitterBot)',
	linkedin: 'LinkedInBot/1.0 (compatible; Mozilla/5.0; Apache-HttpClient +http://www.linkedin.com)',
};
const SHELLS: Record<string, string> = { curl: 'curl/8.7.1', wget: 'Wget/1.21.4' };

/** A planted bug: worker/index.ts with `from` replaced by `to`, and the checks it must fail. */
type Control = { name: string; from: string; to: string; fails: (name: string) => boolean };
const CONTROLS: Control[] = [
	{
		name: 'range-off',
		from: 'return ranged(request, assetHeaders(await env.ASSETS.fetch(request), p));',
		to: 'return assetHeaders(await env.ASSETS.fetch(request), p);',
		fails: (n) => n === 'range' || n === 'linkpresentation',
	},
	{
		name: 'crawler-off',
		from: "if (p === '/' && !acceptsHtml(request) && !previewer(request)) return installer(request, env, url);",
		to: "if (p === '/' && !acceptsHtml(request)) return installer(request, env, url);",
		fails: (n) => n.startsWith('crawler:'),
	},
];

type Result = { name: string; ok: boolean; detail: string };

for (const f of ['index.html', 'og.mp4', 'og.png', 'install.sh', 'install.ps1']) {
	if (!existsSync(path.join(DIST, f))) throw new Error(`preview-check: dist/${f} is missing: build first (bun gen/build.ts)`);
}
const mp4 = readFileSync(path.join(DIST, 'og.mp4'));
const v = createHash('sha256').update(mp4).digest('hex').slice(0, 12);
const page = readFileSync(path.join(DIST, 'index.html'), 'utf8');

/** The og:video tags a page must hold for `origin` (the site's base URL), or what is wrong with them. */
function tagsWrong(html: string, origin: string): string | null {
	const video = `${origin}/og.mp4?v=${v}`;
	const want = [
		`<meta property="og:video" content="${video}" />`,
		`<meta property="og:video:secure_url" content="${video}" />`,
		'<meta property="og:video:type" content="video/mp4" />',
		'<meta property="og:video:width" content="1200" />',
		'<meta property="og:video:height" content="630" />',
		`<meta property="og:image" content="${origin}/og.png" />`,
	];
	const missing = want.filter((t) => !html.includes(t));
	if (missing.length) return `missing ${missing.join(' ')} (og.mp4 is ?v=${v}; the page has ${html.match(/og\.mp4\?v=[0-9a-f]+/)?.[0] ?? 'no og.mp4'})`;
	const card = html.indexOf('name="twitter:card"');
	const type = html.indexOf('<meta property="og:type" content="video.other" />');
	if (type < 0) return 'no og:type video.other';
	if (card > type) return 'twitter:card after og:type: Discord would take summary_large_image and show no player';
	return null;
}

const built = tagsWrong(page, ORIGIN);
if (built) throw new Error(`preview-check: dist/index.html: ${built}`);

const scratch = mkdtempSync(path.join(tmpdir(), 'preview-check-'));

/** Runs a command to its end under a timeout; throws naming it when it fails. */
async function run(cmd: string[], timeoutMs: number): Promise<string> {
	const p = Bun.spawn(cmd, { stdout: 'pipe', stderr: 'pipe' });
	const timer = setTimeout(() => p.kill('SIGKILL'), timeoutMs);
	const [out, err, code] = await Promise.all([new Response(p.stdout).text(), new Response(p.stderr).text(), p.exited]);
	clearTimeout(timer);
	if (code !== 0) throw new Error(`preview-check: ${cmd.join(' ')} exited ${code}${p.signalCode ? ` (killed after ${timeoutMs} ms)` : ''}: ${(out + err).trim().split('\n').slice(-5).join(' | ')}`);
	return out;
}

const probe = path.join(scratch, 'lp-probe');
await run(['swiftc', '-O', '-parse-as-library', path.join(SITE, 'scripts/lp-probe.swift'), '-o', probe], 300_000);

function freePort(): number {
	const s = Bun.serve({ port: 0, hostname: '127.0.0.1', fetch: () => new Response() });
	const port = s.port!;
	s.stop(true);
	return port;
}

/** The site in `wrangler dev` from a scratch copy (worker/index.ts patched by `control`), until `stop`. */
async function serve(name: string, control?: Control): Promise<{ base: string; stop: () => Promise<void> }> {
	const dir = path.join(scratch, name);
	const port = freePort();
	const base = `http://127.0.0.1:${port}/blaze`;
	// A clone on APFS (macOS cp -c; GNU cp may come first on PATH): no bytes copied.
	mkdirSync(dir);
	await run(['/bin/cp', '-cR', DIST, path.join(dir, 'dist')], 60_000);
	writeFileSync(path.join(dir, 'dist/index.html'), page.replaceAll(`${ORIGIN}/og.`, `${base}/og.`));
	cpSync(path.join(SITE, 'worker'), path.join(dir, 'worker'), { recursive: true });
	if (control) {
		const file = path.join(dir, 'worker/index.ts');
		const src = readFileSync(file, 'utf8');
		if (src.split(control.from).length !== 2) throw new Error(`preview-check: control ${control.name}: worker/index.ts no longer holds \`${control.from}\` once; update CONTROLS`);
		writeFileSync(file, src.replace(control.from, control.to));
	}
	for (const l of ['.gen', 'node_modules']) symlinkSync(path.join(SITE, l), path.join(dir, l));
	// Without its build step: dist/ is what was built, and wrangler would rebuild it in the scratch folder.
	const config = readFileSync(path.join(SITE, 'wrangler.jsonc'), 'utf8');
	const noBuild = config.replace(/^\s*"build": \{[^\n]*\},\n/m, '');
	if (noBuild === config) throw new Error('preview-check: wrangler.jsonc has no one-line "build" entry to drop');
	writeFileSync(path.join(dir, 'wrangler.jsonc'), noBuild);

	const p = Bun.spawn([path.join(SITE, 'node_modules/.bin/wrangler'), 'dev', '--port', String(port), '--ip', '127.0.0.1', '--log-level', 'warn'], { cwd: dir, stdout: 'ignore', stderr: 'pipe' });
	const stop = async () => {
		p.kill('SIGTERM');
		const t = setTimeout(() => p.kill('SIGKILL'), 10_000);
		await p.exited;
		clearTimeout(t);
	};
	const until = Date.now() + 90_000;
	for (;;) {
		const res = await fetch(`${base}/og.png`, { signal: AbortSignal.timeout(2_000) }).catch(() => null);
		if (res?.status === 200 && res.headers.get('content-type') === 'image/png') break;
		if (p.exitCode !== null || Date.now() > until) {
			await stop();
			throw new Error(`preview-check: wrangler dev (${name}) did not serve og.png within 90 s: ${(await new Response(p.stderr).text()).trim().split('\n').slice(-5).join(' | ')}`);
		}
		await Bun.sleep(300);
	}
	return { base, stop };
}

async function get(url: string, headers: Record<string, string>): Promise<Response> {
	return fetch(url, { headers, redirect: 'manual', signal: AbortSignal.timeout(15_000) });
}

/** Every check against the site at `base`. */
async function checks(base: string): Promise<Result[]> {
	const out: Result[] = [];
	const add = (name: string, wrong: string | null, ok: string) => out.push({ name, ok: wrong === null, detail: wrong ?? ok });
	for (const [name, ua] of Object.entries(CRAWLERS)) {
		const res = await get(`${base}/`, { 'user-agent': ua, accept: '*/*' });
		const body = await res.text();
		const type = res.headers.get('content-type') ?? '';
		add(`crawler:${name}`, res.status !== 200 || !type.startsWith('text/html') ? `${res.status} ${type}: ${body.slice(0, 30).replace(/\n/g, ' ')}` : tagsWrong(body, base), `page, og.mp4?v=${v}`);
	}
	for (const [name, ua] of Object.entries(SHELLS)) {
		const res = await get(`${base}/`, { 'user-agent': ua, accept: '*/*' });
		const body = await res.text();
		add(`shell:${name}`, res.status === 200 && body.startsWith('#!/bin/sh') ? null : `${res.status} ${res.headers.get('content-type')}: ${body.slice(0, 30).replace(/\n/g, ' ')}`, 'install.sh');
	}
	{
		const res = await get(`${base}/install.ps1`, {
			'user-agent': 'Mozilla/5.0 (Windows NT; Windows NT 10.0; en-US) WindowsPowerShell/5.1.19041.1',
			accept: '*/*',
		});
		const body = await res.text();
		const type = res.headers.get('content-type') ?? '';
		const want = readFileSync(path.join(SITE, 'install.ps1'), 'utf8');
		const wrong =
			res.status !== 200
				? `HTTP ${res.status} ${type}`
				: !type.startsWith('text/plain')
					? `unexpected content-type ${type}`
					: !body.startsWith('#Requires -Version 5.1')
						? `unexpected body: ${body.slice(0, 40).replace(/\n/g, ' ')}`
						: body !== want
							? `body differs from site/install.ps1 (${body.length} vs ${want.length} bytes)`
							: null;
		add('installer:ps1', wrong, `200 ${type}, ${body.length} bytes`);
	}
	{
		const url = `${base}/og.mp4?v=${v}`;
		const whole = await get(url, {});
		const wholeBytes = new Uint8Array(await whole.arrayBuffer());
		const part = await get(url, { range: 'bytes=1000-1999' });
		const partBytes = new Uint8Array(await part.arrayBuffer());
		const past = await get(url, { range: `bytes=${mp4.length}-` });
		await past.arrayBuffer();
		const wrong =
			whole.status !== 200 || whole.headers.get('accept-ranges') !== 'bytes' || whole.headers.get('content-type') !== 'video/mp4' || !Buffer.from(wholeBytes).equals(mp4)
				? `whole file: ${whole.status}, accept-ranges ${whole.headers.get('accept-ranges')}, ${whole.headers.get('content-type')}, ${wholeBytes.length} bytes`
				: part.status !== 206 || part.headers.get('content-range') !== `bytes 1000-1999/${mp4.length}` || !Buffer.from(partBytes).equals(mp4.subarray(1000, 2000))
					? `bytes=1000-1999: ${part.status}, content-range ${part.headers.get('content-range')}, ${partBytes.length} bytes`
					: past.status !== 416 || past.headers.get('content-range') !== `bytes */${mp4.length}`
						? `bytes=${mp4.length}-: ${past.status}, content-range ${past.headers.get('content-range')}`
						: null;
		add('range', wrong, `200 with accept-ranges, 206 with the bytes, 416 past the end (${mp4.length} bytes)`);
	}
	{
		// A fresh query each time: LinkPresentation keeps what it made of a URL.
		const lp = JSON.parse(await run([probe, `${base}/?preview-check=${Date.now()}`], 120_000)) as { title?: string | null; video?: { bytes?: number; types?: string[] } | null; image?: { bytes?: number } | null; error?: string };
		const wrong = lp.error ? lp.error : !lp.title ? 'no title' : !lp.image ? 'no image' : lp.video?.bytes !== mp4.length ? `video ${JSON.stringify(lp.video ?? null)}, want ${mp4.length} bytes` : null;
		add('linkpresentation', wrong, `video ${lp.video?.bytes} bytes (${lp.video?.types?.join(', ')}), image, title`);
	}
	return out;
}

/**
 * Loads the served production-hashed home page in headless Chrome against `wrangler dev`, clicks `.piano-toggle`
 * to exercise the lazy-loaded hashed `piano.js` bundle, and fails on any HTTP >= 400 or uncaught pageerror.
 */
async function checkBrowserHome(base: string): Promise<Result> {
	const browser = await chromium.launch({
		executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',
		headless: true,
	});
	try {
		const page = await browser.newPage({ viewport: { width: 1280, height: 800 } });
		const failures: string[] = [];
		const pianoHits: string[] = [];
		page.on('pageerror', (e) => failures.push(`pageerror: ${e.message}`));
		page.on('response', (r) => {
			if (r.url().startsWith(base) && r.status() >= 400) failures.push(`HTTP ${r.status()} ${r.url()}`);
		});
		await page.goto(`${base}/`, { waitUntil: 'domcontentloaded', timeout: 20_000 });
		// Verify no install command text overlaps or clips into its Copy button (on both hero and ending blocks)
		// at both standard 1280px and wide 1920px (`--cmd-size: 22px`) desktop viewports, for BOTH macOS / Linux
		// (default) and Windows PowerShell tabs, and that Copy writes whichever command is active.
		await page.evaluate(() => {
			const copied: string[] = [];
			(window as unknown as { __copied: string[] }).__copied = copied;
			Object.defineProperty(navigator, 'clipboard', {
				configurable: true,
				value: { writeText: async (text: string) => { copied.push(text); } },
			});
		});
		await page.evaluate(() => document.fonts.ready);
		const checkCmdBoxes = async (osLabel: string, wantCmd: string) => {
			for (const vp of [{ width: 1280, height: 800 }, { width: 1920, height: 1080 }] as const) {
				await page.setViewportSize(vp);
				const issues = await page.evaluate(
					({ w, os, expected }) => {
						const bad: string[] = [];
						const cmds = [...document.querySelectorAll<HTMLElement>('.install .cmd')];
						if (cmds.length < 2) bad.push(`@${w}px [${os}] expected >=2 install blocks, got ${cmds.length}`);
						for (const cmd of cmds) {
							const gotCopy = cmd.dataset.copy ?? '';
							if (gotCopy !== expected) bad.push(`@${w}px [${os}] data-copy=${JSON.stringify(gotCopy)}, want ${JSON.stringify(expected)}`);
							const text = cmd.querySelector<HTMLElement>('.cmd-text');
							const hint = cmd.querySelector<HTMLElement>('.cmd-hint');
							if (!text || !hint || hint.hidden) continue;
							const tr = text.getBoundingClientRect();
							const hr = hint.getBoundingClientRect();
							if (tr.width === 0 || hr.width === 0) continue;
							if (tr.right > hr.left - 4) bad.push(`@${w}px [${os}] cmd-text overlaps cmd-hint (${tr.right.toFixed(1)} > ${(hr.left - 4).toFixed(1)})`);
							if (text.scrollWidth > text.clientWidth + 1) bad.push(`@${w}px [${os}] cmd-text clipped (${text.scrollWidth} > ${text.clientWidth})`);
						}
						return bad;
					},
					{ w: vp.width, os: osLabel, expected: wantCmd },
				);
				for (const issue of issues) failures.push(issue);
			}
		};
		const UNIX_CMD = 'curl -fsSL https://ix.dev/blaze | sh';
		const WIN_CMD = 'irm https://ix.dev/blaze/install.ps1 | iex';
		await checkCmdBoxes('unix', UNIX_CMD);
		await page.click('.hero .install .cmd', { force: true });
		await page.click('.hero .os-tab[data-os-pick="windows"]', { force: true });
		await checkCmdBoxes('windows', WIN_CMD);
		await page.click('.hero .install .cmd', { force: true });
		await page.click('.hero .os-tab[data-os-pick="unix"]', { force: true });
		await checkCmdBoxes('unix-back', UNIX_CMD);
		const copied = await page.evaluate(() => (window as unknown as { __copied: string[] }).__copied);
		if (copied[0] !== UNIX_CMD || copied[1] !== WIN_CMD) {
			failures.push(`install copy mismatch: got ${JSON.stringify(copied)}, want ${JSON.stringify([UNIX_CMD, WIN_CMD])}`);
		}
		await page.setViewportSize({ width: 1280, height: 800 });
		const pianoUrl = await page.$eval('[data-piano]', (el) => el.getAttribute('data-piano')).catch(() => null);
		if (!pianoUrl || !pianoUrl.includes('/_/')) {
			failures.push(`missing hashed [data-piano] attribute (got ${JSON.stringify(pianoUrl)})`);
		} else {
			page.on('response', (r) => {
				if (r.url().endsWith(pianoUrl) && r.status() === 200) pianoHits.push(pianoUrl);
			});
		}
		await page.click('button.piano-toggle', { force: true });
		const playing = await page
			.waitForSelector('button.piano-toggle[data-piano-state="playing"][aria-pressed="true"]', { timeout: 6_000 })
			.then(
				() => true,
				() => false,
			);
		if (!playing) failures.push('button.piano-toggle never transitioned to data-piano-state="playing" after click');
		if (pianoUrl && pianoHits.length === 0) failures.push(`hashed piano module ${pianoUrl} was never fetched with HTTP 200`);
		return {
			name: 'browser:home',
			ok: failures.length === 0,
			detail: failures.length ? failures.join('; ') : `0 404s, 0 pageerrors, lazy ${pianoUrl} loaded and playing`,
		};
	} finally {
		await browser.close();
	}
}

const failures: string[] = [];
const report: Record<string, unknown> = { mp4: { bytes: mp4.length, v } };
try {
	for (const control of [undefined, ...CONTROLS]) {
		const name = control?.name ?? 'site';
		const site = await serve(name, control);
		let results: Result[];
		try {
			results = await checks(site.base);
			if (!control) results.push(await checkBrowserHome(site.base));
		} finally {
			await site.stop();
		}
		if (!control) {
			for (const r of results) if (!r.ok) failures.push(`${r.name}: ${r.detail}`);
			report.site = Object.fromEntries(results.map((r) => [r.name, r.ok ? `ok: ${r.detail}` : `FAIL: ${r.detail}`]));
		} else {
			const caught = results.filter((r) => control.fails(r.name));
			const missed = caught.filter((r) => r.ok).map((r) => r.name);
			const stray = results.filter((r) => !control.fails(r.name) && !r.ok).map((r) => `${r.name}: ${r.detail}`);
			if (!caught.length) failures.push(`control ${name}: no check is meant to fail`);
			if (missed.length) failures.push(`control ${name}: the planted bug went unseen by ${missed.join(', ')}`);
			if (stray.length) failures.push(`control ${name}: other checks failed too: ${stray.join('; ')}`);
			report[name] = Object.fromEntries(caught.map((r) => [r.name, r.ok ? 'MISSED (passed)' : `caught: ${r.detail}`]));
		}
	}
} finally {
	rmSync(scratch, { recursive: true, force: true });
}
console.log(JSON.stringify(report, null, '\t'));
if (failures.length) {
	console.error(`preview-check: ${failures.length} failed:\n  ${failures.join('\n  ')}`);
	process.exit(1);
}
console.error(`preview-check: ok (${Object.keys(CRAWLERS).length} crawlers, ${Object.keys(SHELLS).length} shells, range, LinkPresentation; ${CONTROLS.length} planted bugs caught)`);

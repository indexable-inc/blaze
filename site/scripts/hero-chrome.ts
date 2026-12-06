/**
 * Runs a module of the home page's picture in headless Chrome (WebGPU on Metal) and hands back what it returns: the
 * checks that ask the shader itself (hero-rain-check.ts, hero-air-check.ts) go through here. `entry` is the
 * source of a module that sets `window.__run(arg)`; it is bundled with Bun (imports by absolute path) and served
 * from a local port. Needs Google Chrome.
 */
import { rm } from 'node:fs/promises';
import { join } from 'node:path';
import { chromium } from 'playwright-core';

/**
 * The client a check measures: this site's, or with `--src <dir>` the one in `<dir>/client` (a pinned copy, such as
 * `git archive HEAD site/client`: the before of a change, or the tree past another lane's half-written files).
 */
export function clientDir(): string {
	const i = process.argv.indexOf('--src');
	return i >= 0 && process.argv[i + 1] ? join(process.argv[i + 1], 'client') : join(import.meta.dir, '..', 'client');
}

const site = join(import.meta.dir, '..');

export async function inChrome<A, R>(name: string, entry: string, args: A[], each: (arg: A, got: R) => void, timeout = 600_000): Promise<void> {
	// (Its own file, by process: lanes run the checks in one tree at once, and with one file a name another check's
	// write landed between this one's write and its build, and this check measured that one's client.)
	const file = join(site, `node_modules/.${name}-${process.pid}-entry.ts`);
	await Bun.write(file, entry);
	const built = await Bun.build({ entrypoints: [file], target: 'browser', format: 'esm' });
	await rm(file, { force: true });
	if (!built.success) throw new Error(built.logs.join('\n'));
	const js = await built.outputs[0]!.text();
	const server = Bun.serve({
		port: 0,
		hostname: '127.0.0.1',
		fetch: (req) =>
			new URL(req.url).pathname === '/run.js'
				? new Response(js, { headers: { 'content-type': 'text/javascript' } })
				: new Response('<!doctype html><meta charset="utf-8"><script type="module" src="/run.js"></script>', { headers: { 'content-type': 'text/html' } }),
	});
	const browser = await chromium.launch({
		executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',
		headless: true,
		args: ['--enable-unsafe-webgpu', '--enable-features=Vulkan,WebGPU', '--use-angle=metal', '--ignore-gpu-blocklist'],
	});
	try {
		const page = await browser.newPage();
		page.setDefaultTimeout(timeout);
		const logs: string[] = [];
		page.on('console', (m) => {
			if (m.type() === 'error') logs.push(m.text());
		});
		page.on('pageerror', (e) => logs.push(e.message));
		await page.goto(`http://127.0.0.1:${server.port}/`, { timeout: 30_000 });
		await page.waitForFunction(() => '__run' in window, undefined, { timeout: 30_000 });
		for (const a of args) {
			const got = await page.evaluate((x) => (window as unknown as { __run(x: unknown): Promise<unknown> }).__run(x), a as unknown);
			if (logs.length) throw new Error(logs.join('\n'));
			each(a, got as R);
		}
	} finally {
		await browser.close();
		server.stop(true);
	}
}

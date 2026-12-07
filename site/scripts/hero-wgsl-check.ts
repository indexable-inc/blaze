// Compiles the five WGSL modules of the home page's picture (client/lib/hero/shaders.wgsl.ts: shadow, scene, compose,
// present, trample) in headless Chrome and fails with each error's module, line, message, the line itself and where that line
// is in the source file. A pipeline error from the page only says "invalid due to a previous error"; this says which.
// Then it fails on any `break;` in a block that sets a variable (wgsl-break.ts: Apple's GPUs ran that shape wrong).
//
//   bun scripts/hero-wgsl-check.ts [--dump <dir>]      (also `bun run check:wgsl`, after the film's)
//
// --dump writes each module's assembled source to <dir>/hero-<module>.wgsl. Needs Google Chrome with WebGPU (the Mac).
import { chromium } from 'playwright-core';
import { mkdir } from 'node:fs/promises';
import { join } from 'node:path';
import { assignThenBreak } from './wgsl-break';

const site = join(import.meta.dir, '..');
const i = process.argv.indexOf('--dump');
const dump = i < 0 ? undefined : process.argv[i + 1];
const t0 = performance.now();

// (engine.ts first: world.ts, engine.ts and shaders.wgsl.ts import one another, and only that order starts cleanly.)
const entry = `import '${join(site, 'client/lib/hero/engine.ts')}';
import { SHADOW, SCENE, COMPOSE, PRESENT, TRAMPLE } from '${join(site, 'client/lib/hero/shaders.wgsl.ts')}';
window.__run = async () => {
	const adapter = await navigator.gpu?.requestAdapter();
	if (!adapter) return { fatal: 'no WebGPU adapter' };
	const device = await adapter.requestDevice();
	const sources = { shadow: SHADOW, scene: SCENE, compose: COMPOSE, present: PRESENT, trample: TRAMPLE };
	const errors = [];
	for (const [module, code] of Object.entries(sources)) {
		const info = await device.createShaderModule({ label: module, code }).getCompilationInfo();
		const lines = code.split('\\n');
		for (const m of info.messages) if (m.type === 'error') errors.push({ module, line: m.lineNum, col: m.linePos, message: m.message, code: lines[m.lineNum - 1] ?? '' });
	}
	return { errors, sources };
};`;
const entryFile = join(site, 'node_modules/.hero-wgsl-check-entry.ts');
await Bun.write(entryFile, entry);
const built = await Bun.build({ entrypoints: [entryFile], target: 'browser', format: 'esm' });
if (!built.success) {
	console.error(built.logs.join('\n'));
	process.exit(1);
}
const js = await built.outputs[0]!.text();
const server = Bun.serve({
	port: 0,
	hostname: '127.0.0.1',
	fetch: (req) =>
		new URL(req.url).pathname === '/hero.js'
			? new Response(js, { headers: { 'content-type': 'text/javascript' } })
			: new Response('<!doctype html><meta charset="utf-8"><script type="module" src="/hero.js"></script>', { headers: { 'content-type': 'text/html' } }),
});

type Err = { module: string; line: number; col: number; message: string; code: string };
type Result = { fatal?: string; errors?: Err[]; sources?: Record<string, string> };
const browser = await chromium.launch({
	executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',
	headless: true,
	args: ['--enable-unsafe-webgpu', '--enable-features=Vulkan,WebGPU', '--use-angle=metal', '--ignore-gpu-blocklist'],
});
let r: Result;
try {
	const p = await browser.newPage();
	await p.goto(`http://127.0.0.1:${server.port}/`, { timeout: 30_000 });
	await p.waitForFunction(() => '__run' in window, undefined, { timeout: 30_000 });
	r = await p.evaluate(() => (window as unknown as { __run(): Promise<Result> }).__run());
} finally {
	await browser.close();
	server.stop(true);
}
if (r.fatal) {
	console.error(`hero-wgsl-check: ${r.fatal}`);
	process.exit(1);
}
if (dump && r.sources) {
	await mkdir(dump, { recursive: true });
	for (const [m, code] of Object.entries(r.sources)) await Bun.write(join(dump, `hero-${m}.wgsl`), code);
}
const file = join(site, 'client/lib/hero/shaders.wgsl.ts');
const src = (await Bun.file(file).text()).split('\n');
const home = (code: string) => {
	const t = code.trim();
	if (t.length < 8) return '';
	const hits = src.flatMap((l, n) => (l.trim() === t ? [n + 1] : []));
	return hits.length === 1 ? `shaders.wgsl.ts:${hits[0]}` : hits.length > 1 ? `${hits.length} places` : '';
};
const errors = r.errors ?? [];
for (const e of errors) {
	console.error(`${e.module}:${e.line}:${e.col} ${e.message}`);
	if (e.code) console.error(`    ${e.code.trim().slice(0, 200)}${home(e.code) ? `    (${home(e.code)})` : ''}`);
}
const breaks = Object.entries(r.sources ?? {}).flatMap(([module, code]) => assignThenBreak(code).map((h) => ({ module, ...h })));
for (const b of breaks) console.error(`${b.module}:${b.line} sets ${b.assign} in the block it breaks out of (scripts/wgsl-break.ts: a flag, not a break)\n    ${b.code.slice(0, 200)}${home(b.code) ? `    (${home(b.code)})` : ''}`);
const bad = errors.length + breaks.length;
console.log(bad ? `hero-wgsl-check: ${errors.length} error(s), ${breaks.length} set-then-break loop(s)` : `hero-wgsl-check: 5 modules compiled, no set-then-break loop (${Math.round(performance.now() - t0)} ms)`);
process.exit(bad ? 1 : 0);

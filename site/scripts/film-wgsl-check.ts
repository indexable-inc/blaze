// Compiles every WGSL module of the film's renderer and builds every pipeline, in headless Chrome, and fails with each
// error's module, line, message and the line itself (and where that line lives under client/lib/film/). Then it fails
// on any `break;` in a block that sets a variable (wgsl-break.ts: Apple's GPUs ran that shape wrong), but the three
// in KNOWN_BREAKS.
//
//   bun scripts/film-wgsl-check.ts [--dump <dir>]
//
// No server is needed: the renderer is bundled with Bun.build and served from a throwaway local port. --dump also
// writes each module's assembled source to <dir>/<variant>-<module>.wgsl (to compare two trees byte for byte).
// Needs Google Chrome with WebGPU (the Mac); `bun run check:wgsl` runs it. Exit code 1 on any error.
import { chromium } from 'playwright-core';
import { mkdir, readdir } from 'node:fs/promises';
import { join } from 'node:path';
import { assignThenBreak } from './wgsl-break';

const arg = (name: string) => {
	const i = process.argv.indexOf(`--${name}`);
	return i < 0 ? undefined : process.argv[i + 1];
};
const dump = arg('dump');
const site = join(import.meta.dir, '..');
const t0 = performance.now();

const built = await Bun.build({ entrypoints: [join(site, 'client/lib/film-gpu.ts')], target: 'browser', format: 'esm' });
if (!built.success) {
	console.error(built.logs.join('\n'));
	process.exit(1);
}
const js = await built.outputs[0]!.text();
const page = `<!doctype html><meta charset="utf-8"><script type="module">
import { Gpu, shaderSources } from '/film-gpu.js';
window.__run = async () => {
	const adapter = await navigator.gpu?.requestAdapter();
	if (!adapter) return { fatal: 'no WebGPU adapter' };
	const filtered = adapter.features.has('float32-filterable');
	const device = await adapter.requestDevice({ requiredFeatures: filtered ? ['float32-filterable'] : [] });
	return { errors: await Gpu.compileAll(device), sources: { filtered: shaderSources(true), manual: shaderSources(false) } };
};
</script>`;
const server = Bun.serve({
	port: 0,
	hostname: '127.0.0.1',
	fetch: (req) => (new URL(req.url).pathname === '/film-gpu.js' ? new Response(js, { headers: { 'content-type': 'text/javascript' } }) : new Response(page, { headers: { 'content-type': 'text/html' } })),
});

type Err = { variant: string; module: string; line: number; col: number; message: string; code: string };
type Result = { fatal?: string; errors?: Err[]; sources?: Record<string, Record<string, string>> };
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
	console.error(`film-wgsl-check: ${r.fatal}`);
	process.exit(1);
}
if (dump && r.sources) {
	await mkdir(dump, { recursive: true });
	for (const [variant, mods] of Object.entries(r.sources)) for (const [m, code] of Object.entries(mods)) await Bun.write(join(dump, `${variant}-${m}.wgsl`), code);
}

// Where a failing line lives in the source tree: the files under client/lib/film/ (and film-gpu.ts) holding it once.
const files = [join(site, 'client/lib/film-gpu.ts'), ...(await readdir(join(site, 'client/lib/film')).catch(() => [])).map((f) => join(site, 'client/lib/film', f))];
const texts = await Promise.all(files.map(async (f) => [f, (await Bun.file(f).text()).split('\n')] as const));
const home = (code: string) => {
	const t = code.trim();
	if (t.length < 8) return '';
	const hits = texts.flatMap(([f, lines]) => lines.flatMap((l, i) => (l.trim() === t ? [`${f.slice(site.length + 1)}:${i + 1}`] : [])));
	return hits.length === 1 ? hits[0]! : hits.length > 1 ? `${hits.length} places` : '';
};
const errors = r.errors ?? [];
for (const e of errors) {
	console.error(`${e.variant} ${e.module}:${e.line}:${e.col} ${e.message}`);
	if (e.code) console.error(`    ${e.code.trim()}${home(e.code) ? `    (${home(e.code)})` : ''}`);
}
// The film's set-then-break loops there were when the check came, each a march for one pixel, worked out again every
// frame and kept nowhere: wrong for a lane, it is one pixel for one frame, not a state that stays (the trample's was).
// Left as they are until a frame shows one; a new one fails.
const KNOWN_BREAKS = new Set([
	'if (d < 0.0004 * t + 0.00002) { if (t * b.y < best.x) { best = vec2f(t * b.y, f32(i)); } break; }', // objects: a device's march
	'if (d < 0.0006 * t + 0.002) { if (t < best.x) { best = vec2f(t, f32(i)); } break; }', // objects: an object's march
	'if (terr(q.xz).x > q.y) { lit = 0.0; break; }', // sky: the ground's shadow on a sample
]);
const seen = new Set<string>();
const breaks = Object.entries(r.sources ?? {}).flatMap(([variant, mods]) =>
	Object.entries(mods).flatMap(([module, code]) => assignThenBreak(code).map((h) => ({ variant, module, ...h }))),
).filter((b) => !KNOWN_BREAKS.has(b.code) && !seen.has(b.code) && seen.add(b.code));
for (const b of breaks) console.error(`${b.variant} ${b.module}:${b.line} sets ${b.assign} in the block it breaks out of (scripts/wgsl-break.ts: a flag, not a break)\n    ${b.code}${home(b.code) ? `    (${home(b.code)})` : ''}`);
const n = Object.keys(r.sources?.filtered ?? {}).length;
const bad = errors.length + breaks.length;
console.log(bad ? `film-wgsl-check: ${errors.length} error(s), ${breaks.length} new set-then-break loop(s)` : `film-wgsl-check: ${n} modules x 2 variants compiled, all pipelines built, no new set-then-break loop (${Math.round(performance.now() - t0)} ms)`);
process.exit(bad ? 1 : 0);

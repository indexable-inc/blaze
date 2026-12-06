/**
 * The simulation is the same in Bun and in Chrome: every check walks it in Bun (JavaScriptCore), a visitor in Chrome
 * (V8), and the opening's record (first-fire.sim) is written in Bun and read in Chrome, so a step that comes out apart
 * in the two means the checks test a scene no visitor sees. Each engine's own Math.sin, atan2, hypot, exp ... round
 * apart in the last bit, so the simulation's modules take theirs from client/lib/hero/dmath.ts; this holds them to it.
 *
 * It bundles scripts/hero-same-page.ts once, runs that one bundle in both (another lane's edit between the two runs
 * cannot part them), and compares the hash of the whole state (every value of its graph, state.ts `order`) at each
 * whole second. On a difference it narrows to the first step apart and prints the first values that differ there.
 * It also refuses, in the simulation's modules, a global `Math` (no dmath import) and a `**` whose exponent is not a
 * whole number (the operator is the engine's own pow: write `Math.pow`).
 * And its walk of the state refuses a function under a key the opening's record cannot hold (state.ts `unheldFn`),
 * so such a field fails here, early, and not only at hero-state-check once the record is made again.
 *
 *   bun scripts/hero-same-check.ts                       # 'clear' and 'rain' with the thorn at 150 s, to 300 s
 *   bun scripts/hero-same-check.ts --to 600 --scene thorn@150 --weather clear
 */
import { mkdtemp, rm } from 'node:fs/promises';
import os from 'node:os';
import path from 'node:path';
import { chromium } from 'playwright-core';
import { heavyProcess } from './heavy';
import type * as Page from './hero-same-page';

const HERO = path.join(import.meta.dirname, '../client/lib/hero');
/**
 * What the simulation's modules (all that story.ts and behave.ts import, but not `import type`) may leave to the
 * engine's Math: drawing and sound only, whose numbers never reach the state. A mesh is not one of these: hull.ts
 * takes the robot's collision shape from mesh.ts's lathes.
 */
const DRAWN = new Set(['engine.ts', 'shaders.wgsl.ts', 'trample.wgsl.ts', 'plants.ts', 'mount.ts', 'sound.ts', 'ear.ts', 'dmath.ts']);
const SIM: string[] = [];
const reach = async (f: string) => {
	if (SIM.includes(f)) return;
	SIM.push(f);
	const text = await Bun.file(path.join(HERO, f)).text();
	for (const m of text.matchAll(/^import\s+(?!type\b)[^'"]*?from\s+'\.\/([\w.-]+)'|^import\s+'\.\/([\w.-]+)'/gm)) await reach(`${(m[1] ?? m[2])!.replace(/\.ts$/, '')}.ts`);
};
for (const root of ['story.ts', 'behave.ts']) await reach(root);

// The cheap half first: the source rules, in milliseconds.
const rules: string[] = [];
for (const m of SIM.filter((f) => !DRAWN.has(f))) {
	const text = await Bun.file(path.join(HERO, m)).text();
	const uses = /\bMath\.(sin|cos|tan|asin|acos|atan2?|exp|expm1|log\w*|pow|hypot|cbrt|sinh|cosh|tanh|random)\(/.test(text);
	if (uses && !/^import \{ Math \} from '\.\/dmath';$/m.test(text)) rules.push(`${m}: no \`import { Math } from './dmath'\`: its Math.* would be the engine's own`);
	text.split('\n').forEach((line, i) => {
		const code = line.replace(/\/\*.*?\*\//g, '').replace(/\/\/.*$/, '');
		if (/^\s*\*/.test(code)) return;
		// A whole literal exponent is exact multiplication; 2 ** n an exact power of two: both the same in every engine.
		for (const x of code.matchAll(/(\b2\s*)?(?<![/*])\*\*(?![/*])\s*([^\s;,)\]}]+)/g))
			if (!/^\d+$/.test(x[2]!) && !x[1]) rules.push(`${m}:${i + 1}: \`** ${x[2]}\`: an exponent not a whole literal is the engine's pow; write Math.pow(.., ${x[2]})`);
	});
}
if (rules.length) {
	for (const r of rules) console.log(`FAIL ${r}`);
	process.exit(1);
}

await heavyProcess('hero-same-check');

const arg = (name: string) => {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
};
const TO = Number(arg('to') ?? 300);
const RUNS: Page.Walk[] =
	arg('weather') || arg('scene')
		? [{ to: TO, weather: (arg('weather') ?? 'clear') as Page.Walk['weather'], scenes: arg('scene') ?? '' }]
		: [
				{ to: TO, weather: 'clear', scenes: '' },
				{ to: TO, weather: 'rain', scenes: 'thorn@150' },
			];

const built = await Bun.build({ entrypoints: [path.join(import.meta.dirname, 'hero-same-page.ts')], target: 'browser', format: 'esm' });
if (!built.success) throw new AggregateError(built.logs, 'hero-same-page.ts did not bundle');
const js = await built.outputs[0]!.text();
// In a directory made now: Bun 1.4.2 cannot import a file written after start into a directory it has already
// listed (as TMPDIR is when the checkout is under it, as commit-check's is).
const dir = await mkdtemp(path.join(os.tmpdir(), 'hero-same-'));
const file = path.join(dir, 'same.js');
await Bun.write(file, js);
const bun = (await import(file)) as typeof Page;
const server = Bun.serve({
	port: 0,
	fetch: (req) =>
		new URL(req.url).pathname === '/same.js'
			? new Response(js, { headers: { 'content-type': 'text/javascript' } })
			: new Response('<!doctype html><meta charset="utf-8">', { headers: { 'content-type': 'text/html' } }),
});
const browser = await chromium.launch({ executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', headless: true });
let bad = 0;
try {
	const page = await browser.newPage();
	await page.goto(`http://localhost:${server.port}/`);
	type Call = { fn: 'hashes'; o: Parameters<typeof Page.hashes>[0] } | { fn: 'fields'; o: Page.Walk; tick: number };
	const chrome = (c: Call) =>
		page.evaluate(async (c) => {
			const m = await import('/same.js' as string);
			return (c.fn === 'hashes' ? m.hashes(c.o) : m.fields(c.o, c.tick)) as string[];
		}, c);
	for (const r of RUNS) {
		const t0 = performance.now();
		const name = `${r.weather}${r.scenes ? ` ${r.scenes}` : ''}`;
		const [c, b] = [await chrome({ fn: 'hashes', o: r }), bun.hashes(r)];
		const first = b.findIndex((h, i) => h !== c[i]);
		if (first < 0 && b.length === c.length) {
			console.log(`ok   ${name}: the same state in Bun and Chrome at every second to ${r.to} s (${b.length} hashes, ${Math.round(performance.now() - t0)} ms)`);
			continue;
		}
		bad++;
		// The steps of the first second apart, one hash each; then that step's values, place by place.
		const from = first * 60;
		const probe = { ...r, to: first + 1, from };
		const [cs, bs] = [await chrome({ fn: 'hashes', o: probe }), bun.hashes(probe)];
		const step = from + 1 + bs.findIndex((h, i) => h !== cs[i]);
		const [cf, bf] = [await chrome({ fn: 'fields', o: r, tick: step }), bun.fields(r, step)];
		const apart = bf.flatMap((x, i) => (x !== cf[i] ? [`Bun ${x}  Chrome ${cf[i]}`] : []));
		console.log(`FAIL ${name}: apart from second ${first + 1}; the first step apart is ${step} (${(step / 60).toFixed(3)} s), with ${apart.length} of ${bf.length} values apart (${cf.length} in Chrome):`);
		for (const a of apart.slice(0, 12)) console.log(`       ${a}`);
	}
} finally {
	await browser.close();
	server.stop();
	await rm(dir, { recursive: true });
}
if (bad) {
	console.log('A value apart from the first step is an engine difference: a Math.* not from dmath.ts, a `**`, or a source outside SIM.');
	process.exit(1);
}

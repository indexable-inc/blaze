/**
 * The opening's record (static/brand/first-fire.sim, client/lib/hero/story.ts `opening`) against the walk it stands
 * for, in headless Chrome (the engine the page runs; another engine's Math may round otherwise). Each run is a page
 * of its own, so nothing one simulation left in a module reaches the other:
 *
 *   1. the shipped record is the one this code makes (its bytes, made again here), and the page's restore takes it;
 *   2. a simulation restored from it and walked on to the opening, as the page does, and one walked there from the
 *      start, are one state at the opening (a digest of every own field, in the record's order) and give the same
 *      frame, and the same state at the end, for `SECONDS` after it, with presses, pokes, the pointer and a
 *      changing weather on the way (the same in both);
 *   3. plants that must fail it: `omit` writes one field (the fox's random source) as the reference has it, and the
 *      restored simulation must part from the walked one; `closure` gives the simulation a field that keeps state
 *      where no key shows it (a closure), and the record must refuse to be written; `short` writes it as code whose
 *      array of an arm's points is a point shorter would (state.ts `WriteOpts.short`), and the page's restore must
 *      refuse it by its layout stamp, before reading it, and say so (the page then walks from the start), not throw.
 *
 * Why a field another lane adds cannot rot the record: the record lists no fields (state.ts walks every own key), a
 * function or a running routine it cannot see into is refused or dropped by name, and what still hides (a module's
 * own state, a routine run again) parts the two simulations here.
 *
 *   bun scripts/hero-state-check.ts                 # the check (in check:hero)
 *   bun scripts/hero-state-check.ts --plant omit    # the planted omission alone: exit 1 when it is caught (it must be)
 *   bun scripts/hero-state-check.ts --plant short   # the record of other code alone: exit 1 when it is refused (it must be)
 *   bun scripts/hero-state-check.ts --seconds 60    # a longer after
 */
import { mkdtemp, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { chromium } from 'playwright-core';
import { PICTURES } from './pictures';

const CHROME = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
const root = path.join(import.meta.dirname, '..');
const argv = process.argv.slice(2);
const arg = (k: string) => {
	const i = argv.indexOf(`--${k}`);
	return i >= 0 ? argv[i + 1] : undefined;
};
const SECONDS = Number(arg('seconds') ?? 20);
const plantOnly = arg('plant');
if (plantOnly && plantOnly !== 'omit' && plantOnly !== 'closure' && plantOnly !== 'short') throw new Error('--plant omit|closure|short');
/** The array the planted record of other code holds a point fewer of: the robot's left arm's points, which every step's solve walks. */
const SHORT = 'sim.robot.arms.0.pts';
/** The field the planted omission leaves out: the fox's random source, which every choice it makes draws on. */
const OMIT = 'sim.fox.r.st.a';
const recipe = PICTURES['first-fire-state'];
if (recipe?.kind !== 'state') throw new Error('hero-state-check: scripts/pictures.ts has no record "first-fire-state"');

// The page's code, minified as the site ships it (its classes then have other names than the bake's: the record
// names them by place, state.ts), with what the check asks of it.
const tmp = await mkdtemp(path.join(tmpdir(), 'hero-state-'));
const entry = path.join(tmp, 'entry.ts');
await Bun.write(
	entry,
	`import '${path.join(root, 'client/hero.ts')}';
import { Sim } from '${path.join(root, 'client/lib/hero/behave.ts')}';
import { OPENING, OPENING_TICK, frameOf, opening, openingSim, restore, type Input } from '${path.join(root, 'client/lib/hero/story.ts')}';
import { DT } from '${path.join(root, 'client/lib/hero/behave.ts')}';
import { weatherAt } from '${path.join(root, 'client/lib/hero/sky.ts')}';
import { order } from '${path.join(root, 'client/lib/hero/state.ts')}';
const f64 = new Float64Array(1);
const u32 = new Uint32Array(f64.buffer);
/** Every own field of \`root\`'s graph, in the record's order, as two 32-bit hashes (numbers by their bits). */
function digest(root: object): string {
	let a = 0x811c9dc5;
	let b = 0x9e3779b9;
	const mix = (x: number) => {
		a = Math.imul(a ^ x, 16777619) >>> 0;
		b = Math.imul(b ^ x, 2246822519) >>> 0;
	};
	const objs = order(root);
	const id = new Map(objs.map((o, i) => [o, i]));
	const val = (v: unknown) => {
		if (typeof v === 'number') {
			f64[0] = v;
			mix(u32[0]!);
			mix(u32[1]!);
		} else if (typeof v === 'string') {
			for (let i = 0; i < v.length; i++) mix(v.charCodeAt(i));
			mix(0xfffe);
		} else if (v !== null && (typeof v === 'object' || typeof v === 'function')) mix(0x10000 + id.get(v)!);
		else mix(v === undefined ? 1 : v === null ? 2 : v ? 3 : 4);
	};
	for (const o of objs) {
		if (ArrayBuffer.isView(o)) {
			const by = new Uint8Array(o.buffer, o.byteOffset, o.byteLength);
			for (let i = 0; i < by.length; i++) mix(by[i]!);
			continue;
		}
		if (o instanceof Map) for (const [k, x] of o) (val(k), val(x));
		else if (o instanceof Set) for (const x of o) val(x);
		else for (const k of Object.keys(o)) (val(k), val((o as Record<string, unknown>)[k]));
	}
	return a.toString(16).padStart(8, '0') + b.toString(16).padStart(8, '0');
}
const b64 = (x: Uint8Array) => {
	let s = '';
	for (let i = 0; i < x.length; i += 0x8000) s += String.fromCharCode(...x.subarray(i, i + 0x8000));
	return btoa(s);
};
const unb64 = (s: string) => Uint8Array.from(atob(s), (c) => c.charCodeAt(0));
export function bake(plant: string): string {
	if (plant === 'closure') {
		const step = Sim.prototype.step;
		Sim.prototype.step = function (this: Sim & { counted?: () => number }, input) {
			// (A counter kept in a closure: state no key shows.)
			this.counted ??= (() => {
				let n = 0;
				return () => ++n;
			})();
			this.counted();
			return step.call(this, input);
		};
	}
	return b64(opening(plant === 'omit' ? { omit: '${OMIT}' } : plant === 'short' ? { short: '${SHORT}' } : {}));
}
/** Whether the page's restore takes the record, and what it said on the console when it did not (it must not throw). */
export function restores(rec: string): [boolean, string] {
	const said: string[] = [];
	const warn = console.warn;
	console.warn = (...a: unknown[]) => void said.push(a.map(String).join(' '));
	try {
		return [restore(unb64(rec), OPENING_TICK * DT), said.join(' | ')];
	} finally {
		console.warn = warn;
	}
}
/** The digests of a simulation at the opening, of each frame (every fifth step) for \`seconds\`, and at the end. */
export function run(rec: string | null, seconds: number): string[] {
	const s = openingSim(rec === null ? null : unb64(rec));
	const out = [digest(s)];
	const t0 = s.time;
	const spell = { seed: 7, origin: t0, turn: 0, calm: false };
	for (let i = 1; i <= seconds * 60; i++) {
		const t = t0 + i / 60;
		// The same visit on both sides: the pointer swept across, the fox poked at 2 s, the terminal pressed at 5 s,
		// the robot poked at 9 s, open ground pressed at 12 s; the weather of a seed's visit from the opening.
		const input: Input = {
			...OPENING,
			pointer: [Math.sin(t) * 3, 0.5, Math.cos(t * 0.7) * 2],
			push: (i % 120) / 120,
			pressed: t >= t0 + 5 ? t0 + 5 : -1e9,
			poked: [t >= t0 + 2 ? t0 + 2 : -1e9, t >= t0 + 9 ? t0 + 9 : -1e9],
			weather: weatherAt(t, spell),
		};
		if (t >= t0 + 12) input.sent = [1.2, -0.8, t0 + 12];
		s.step(input);
		if (i % 5 === 0) out.push(digest(frameOf(s, s.time, input)));
	}
	out.push(digest(s));
	return out;
}
`,
);
const built = await Bun.build({ entrypoints: [entry], target: 'browser', format: 'esm', minify: true });
await rm(tmp, { recursive: true });
if (!built.success) throw new AggregateError(built.logs, 'hero-state-check: the bundle failed');
const js = await built.outputs[0]!.text();
const server = Bun.serve({
	port: 0,
	fetch: (req) =>
		new URL(req.url).pathname === '/check.js'
			? new Response(js, { headers: { 'content-type': 'text/javascript' } })
			: new Response('<!doctype html><meta charset="utf-8"><title>state</title>', { headers: { 'content-type': 'text/html' } }),
});
const browser = await chromium.launch({ executablePath: CHROME, headless: true });
/** One fresh page (its own modules) calling the check's `fn`. */
async function inPage<T>(fn: 'bake' | 'run' | 'restores', ...args: unknown[]): Promise<T | { err: string }> {
	const ctx = await browser.newContext();
	try {
		const page = await ctx.newPage();
		await page.goto(`http://localhost:${server.port}/`);
		return await page.evaluate(
			async ([fn, args]) => {
				const m = await import('/check.js' as string);
				try {
					return await m[fn as string](...(args as unknown[]));
				} catch (e) {
					return { err: String(e) };
				}
			},
			[fn, args] as const,
		);
	} finally {
		await ctx.close();
	}
}
const isErr = (x: unknown): x is { err: string } => typeof x === 'object' && x !== null && 'err' in x;
const firstDiff = (a: string[], b: string[]) => a.findIndex((x, i) => x !== b[i]);
const where = (i: number, n: number) => (i === 0 ? 'at the opening' : i === n - 1 ? `at the end (${SECONDS} s on)` : `at frame ${i} (${((i * 5) / 60).toFixed(2)} s on)`);

/** The page's restore of a record written as code with one array a point shorter would (`SHORT`): what it said refusing it, or null when it took it. */
async function shortRefused(): Promise<string | null> {
	const baked = await inPage<string>('bake', 'short');
	if (isErr(baked)) throw new Error(baked.err);
	const r = await inPage<[boolean, string]>('restores', baked);
	if (isErr(r)) throw new Error(`plant short: the page's restore threw on it (it must refuse, not throw): ${r.err}`);
	return r[0] ? null : r[1] || '(refused, and said nothing)';
}
let failed = 0;
const fail = (why: string) => {
	failed++;
	console.error(`hero-state-check: FAIL: ${why}`);
};
try {
	const t0 = performance.now();
	const shipped = Bun.gunzipSync(new Uint8Array(await Bun.file(path.join(root, recipe.file)).arrayBuffer()));
	const shippedB64 = Buffer.from(shipped).toString('base64');
	if (!plantOnly) {
		const [fresh, walked, restored, takes] = await Promise.all([inPage<string>('bake', ''), inPage<string[]>('run', null, SECONDS), inPage<string[]>('run', shippedB64, SECONDS), inPage<[boolean, string]>('restores', shippedB64)]);
		for (const x of [fresh, walked, takes]) if (isErr(x)) throw new Error(x.err);
		const freshB = Buffer.from(fresh as string, 'base64');
		const stale = `\`bun scripts/site-ship.ts --pictures-only\` makes it again`;
		if (!freshB.equals(Buffer.from(shipped))) fail(`${recipe.file} is not the record this code makes (${shipped.length} bytes shipped, ${freshB.length} made): ${stale}`);
		const [took, said] = takes as [boolean, string];
		if (!took) fail(`the page's restore refuses ${recipe.file} (${said}): ${stale}`);
		const w = walked as string[];
		const r = isErr(restored) ? null : (restored as string[]);
		const d = r ? firstDiff(w, r) : -1;
		if (!r) fail(`${recipe.file} cannot be read into this code's simulation (${(restored as { err: string }).err.slice(0, 240)})`);
		else if (d >= 0) fail(`the restored simulation parts from the walked one ${where(d, w.length)}`);
		else console.log(`hero-state-check: restored = walked: the state at the opening, ${w.length - 2} frames over ${SECONDS} s, and the state at the end (${shipped.length} bytes, ${(await Bun.file(path.join(root, recipe.file)).arrayBuffer()).byteLength} gzipped)`);
		// The plants, each of which must fail.
		const [omitted, closure] = await Promise.all([inPage<string>('bake', 'omit'), inPage<string>('bake', 'closure')]);
		if (isErr(omitted)) throw new Error(omitted.err);
		const p = await inPage<string[]>('run', omitted, SECONDS);
		if (isErr(p)) throw new Error(p.err);
		const pd = firstDiff(w, p);
		if (pd < 0) fail(`the planted omission (${OMIT}) was not caught: the restored simulation stayed the walked one`);
		else console.log(`hero-state-check: plant omit (${OMIT}): caught, the two part ${where(pd, w.length)}`);
		if (!isErr(closure)) fail('the planted closure (a field keeping state no key shows) was written into a record');
		else console.log(`hero-state-check: plant closure: refused (${closure.err.slice(0, 160)})`);
		const sr = await shortRefused();
		if (sr) console.log(`hero-state-check: plant short (${SHORT}): refused (${sr.slice(0, 200)})`);
		else fail(`the planted record of other code (${SHORT} a point shorter) was taken by the page's restore`);
	} else if (plantOnly === 'short') {
		const sr = await shortRefused();
		if (sr) fail(`plant short: refused (${sr.slice(0, 200)})`);
		else console.log('hero-state-check: plant short was NOT refused');
	} else {
		// One plant alone: exit 1 when it is caught, as a planted fault in a check must make it.
		const baked = await inPage<string>('bake', plantOnly);
		if (isErr(baked)) fail(`plant ${plantOnly}: refused: ${baked.err.slice(0, 200)}`);
		else {
			const [w, p] = await Promise.all([inPage<string[]>('run', null, SECONDS), inPage<string[]>('run', baked, SECONDS)]);
			if (isErr(w) || isErr(p)) throw new Error(isErr(w) ? w.err : (p as { err: string }).err);
			const d = firstDiff(w, p);
			if (d >= 0) fail(`plant ${plantOnly}: the restored simulation parts from the walked one ${where(d, w.length)}`);
			else console.log(`hero-state-check: plant ${plantOnly} was NOT caught`);
		}
	}
	console.log(`hero-state-check: ${failed ? 'FAILED' : 'ok'} (${Math.round(performance.now() - t0)} ms)`);
} finally {
	await browser.close();
	server.stop(true);
}
process.exit(failed ? 1 : 0);

/**
 * Renders the home page's opening picture, the pixel-art scene "First fire" (client/hero.ts), to a file: the same renderer
 * the page runs, at a chosen second of its loop, at any size. Bundles client/hero.ts itself and serves it to a
 * headless Chrome on a local port, so it needs no dev server and no built site.
 *
 *   bun scripts/hero-shot.ts --out shot.png [--phone] [--time 37.9] [--size 2400x1350] [--zoom u,v,k]
 *                            [--quality 0.9] [--hover terminal|fox|robot|firebox|dial] [--weather rain|storm|clearing|fog]
 *   bun scripts/hero-shot.ts --out f.png --times 0,8,16,24   # f-00.png, f-01.png ...: one frame per second named
 *   bun scripts/hero-shot.ts --out sheet.png --times 0,12,24,36,42:rain,16:clearing,60:fog --sheet 4
 *                            # a second may name its weather; --sheet n also joins the frames, n to a row (magick)
 *   bun scripts/hero-shot.ts --brand [first-fire,first-fire-night-phone]   # the stills the page ships (all four, or
 *                            # those named): static/brand/first-fire*.webp, from scripts/pictures.ts's recipes, recorded
 *                            # in scripts/pictures.json (`bun scripts/pictures.ts` says which are stale)
 *   bun scripts/hero-shot.ts --plan shots.json  # the stills a JSON list of Shot (below) names, in one browser
 *   bun scripts/hero-shot.ts --film film.json --frames dir   # a run of frames (mount.ts FilmOpts), dir/00000.png on:
 *                            # what scripts/og-video.ts makes the link preview's loop from
 *   bun scripts/hero-shot.ts --bench [--phone] [--size 2880x1800] [--dpr 2] [--frames 120]
 *   bun scripts/hero-shot.ts --burst 20,2,60 --out flips.png [--size 1200x675]   # motion check, see below
 *
 * --size defaults to the frame's own (2400x1350, or 1200x1500 with --phone). The file's type follows --out's
 * extension (.png or .webp). --time is a second of the scene's clock (story.ts: a day is `DAY` seconds, the fire
 * story starts at `STORY_AT`). --zoom looks closer: centre on the frame point u,v
 * (fractions from its left and top) at k times the size, to judge detail. --bench draws frames the way the page does
 * and prints the GPU time of a frame (timestamp queries) and the script time to issue it, in ms.
 * --follow fox|robot|robin|tit|squirrel centres --zoom's look on that one at each frame's own second (`--zoom 0,0,8 --follow fox`): a
 * contact sheet of a walk stays on the walker (a bird: on its eye, at the exact second). In a --burst the look is held
 * where it was at `from`, unless --track: then it follows frame by frame (`--burst 20,2.4,60 --zoom 0,0,10 --follow
 * robin --track --strip 40`: a bird's takeoff and flight, a frame a sixtieth). --at x,y,z centres it on a point of the world instead (metres; the
 * pad's top is y 0.1), e.g. `--at -1.7,0.1,0.15 --zoom 0,0,5` is the water before the firebox door.
 * --beside <git rev> makes each still twice, at that commit and as the tree is now, joined side by side into --out.
 * --rev <git rev> renders the client as it is at that commit (`--rev HEAD`: the before of an uncommitted change, or
 * past another lane's half-written files); --src <dir> renders <dir>/client instead.
 * --mirror draws the water's mirror image in a --phone still too (the phone's live scene has none).
 * --fire keeps the firebox lit in a still at any hour (the page's `?hero-fire=1`).
 * --rehearse "6=stretch:2.2@gauge;wave:2@edge" puts the robot through acts of its own from second 0, for a still of
 * one the day does not bring to a known second (behave.ts `rehearsal`: `[second=]act:seconds[@spot[:facing]]`, `;` between).
 * --scene pet@330,sleep@400 starts those scenes of the two (behave.ts `SceneName`) at the first free moment from each
 * second on, in a still or a --burst, as `hero-timeline.ts --scene` does: aim with `hero-timeline.ts --scenes --scene ..`.
 * --hdr map|sim shows what goes above white on a screen with the range: `map` marks it magenta (brighter, more), `sim`
 * dims the rest so that white is the brightest lift (the page's `?hero-hdr=map|sim`). A capture cannot show the range itself.
 * --no-walkers leaves the robot and the fox out of a still (--no-birds the birds, of a still or a burst); --art n sets a still's art pixel too (the page at
 * 1440x900 is `--size 1440x900 --art 2`).
 * --where grass|fern|stem|flower|crown|ivy|falling|dripper|ivy-dripper [--near x,y,z] [--time t] prints the six
 * plants of that kind nearest the point (for drippers also the second each next dumps), to aim `--at` with.
 * --prints adds to each still's JSON line the footprints its frame holds that are under twenty seconds old (who,
 * x, z, age), newest first: where to point --at to see them.
 * --leaf-dump x,y,z [--time t] prints the dripping leaf nearest that point and the second it next dumps its water
 * (`at`), from the CPU twin of the shader's leaf clock: then `--at` its place with `--times` round that second.
 * --burst from,seconds,fps draws consecutive frames from second `from` and counts, in each named part of the picture
 * (PARTS below), the pixels that change per frame, the pixels that flip A, B, A (something shaking between two places:
 * should stay near nothing) and the mean brightness (a shadow crossing moves it one way, evenly). --out gets a map of
 * where pixels flipped. Prints mean and worst per part; --series prints every frame's numbers. With --drift k the view
 * drifts as the page's does, k times as fast, and `viewMoved` says how far the picture as a whole (the cabinets, which
 * stand still) moved between frames: worst must be 1 pixel or less, a glide. With --drift, --pan also sends the pointer
 * to one corner, then the far one, then away, and --resize makes the canvas smaller halfway. --art n sets the art pixel's side in
 * picture pixels (3 on a desk screen at 2x; the default follows --size). --zoom u,v,k with --follow fox|robot or --at x,y,z
 * holds a closer look (placed at `from`) for the whole burst, and the parts are then `all` and `middle`; --strip k also
 * writes the first k frames as `<out>-strip-00.png` on: the ink on a walker, frame by frame (--strip-from i: from frame i on;
 * a long burst starts early so what the plants remember builds, and keeps only the stretch to look at). --ink draws each frame
 * again without its lines (Engine.inkOff) and adds `inkMean` (ink pixels per thousand) and `inkFlickerMean`/`Worst`
 * (of the ink, per thousand, what went on-off-on over three frames where the picture without ink held still).
 * Needs Google Chrome (headless, WebGPU on Metal). Prints a JSON line per file.
 */
import { mkdir, mkdtemp } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { chromium } from 'playwright-core';
import { PICTURES, record, snapshot, type Snap, type Still } from './pictures';
import { heavyProcess } from './heavy';

// One of the Mac's heavy slots while this runs (none more when a run that holds one started it): scripts/heavy.ts.
await heavyProcess('hero-shot');

const CHROME = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
const root = path.join(import.meta.dirname, '..');

function arg(name: string): string | undefined {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
}
const has = (name: string) => process.argv.includes(`--${name}`);

// --beside <git rev>: each still twice, as at that commit (left) and as the tree is now (right), joined into --out's
// name (f-00.png ... with --times): a before|after of a change in one call. The two halves are kept beside it as
// <out>.before* and <out>.after*.
const beside = arg('beside');
if (beside) {
	const out = arg('out');
	if (!out || has('burst') || has('sheet')) throw new Error('--beside needs --out, and makes stills only (no --burst, no --sheet)');
	const at = path.resolve(out);
	const ext = path.extname(at);
	const stem = at.slice(0, -ext.length);
	const rest = process.argv.slice(2).filter((_, i, a) => a[i] !== '--beside' && a[i - 1] !== '--beside' && a[i] !== '--out' && a[i - 1] !== '--out');
	for (const [half, more] of [['before', ['--rev', beside]], ['after', []]] as const) {
		const p = Bun.spawn(['bun', import.meta.filename, ...rest, ...more, '--out', `${stem}.${half}${ext}`], { stdout: 'inherit', stderr: 'inherit' });
		if ((await p.exited) !== 0) throw new Error(`hero-shot --beside: the ${half} half failed`);
	}
	const dir = path.dirname(at);
	const base = path.basename(stem);
	for (const f of (await Array.fromAsync(new Bun.Glob(`${base}.before*${ext}`).scan(dir))).sort()) {
		const tail = f.slice(`${base}.before`.length);
		const p = Bun.spawn(['magick', path.join(dir, f), path.join(dir, `${base}.after${tail}`), '+append', '+repage', path.join(dir, `${base}${tail}`)], { stderr: 'pipe' });
		if ((await p.exited) !== 0) throw new Error(`magick: ${await new Response(p.stderr).text()}`);
		console.log(JSON.stringify({ beside: path.join(dir, `${base}${tail}`) }));
	}
	process.exit(0);
}

/** One still (`--plan` takes a JSON list of these). `fire` and `mirror` default to the flags. */
export type Shot = { out: string; phone: boolean; time: number; width: number; height: number; zoom?: [number, number, number]; quality: number; weather?: string; fire?: boolean; mirror?: boolean };

const TIME = 37.9;
const sizeOf = (phone: boolean): [number, number] => {
	const s = arg('size');
	if (s) {
		const [w, h] = s.split('x').map(Number);
		if (!(w > 0 && h > 0)) throw new Error(`--size: "${s}" is not WIDTHxHEIGHT`);
		return [w, h];
	}
	return phone ? [1200, 1500] : [2400, 1350];
};
const shots: Shot[] = [];
const quality = Number(arg('quality') ?? 0.9);
const hover = arg('hover');
// --at x,y,z: centre the closer look on that point of the world (with --zoom 0,0,k for how close; 6 if not given).
const lookAt = arg('at')?.split(',').map(Number) as [number, number, number] | undefined;
if (lookAt && lookAt.length !== 3) throw new Error('--at: x,y,z');
// --follow fox|robot|robin|tit|squirrel: centre --zoom's closer look on that one, wherever it is at each frame's second (u,v are then unused).
const FOLLOW = ['fox', 'robot', 'robin', 'tit', 'squirrel'] as const;
const follow = arg('follow') as (typeof FOLLOW)[number] | undefined;
if (follow && !FOLLOW.includes(follow)) throw new Error(`--follow: ${FOLLOW.join(', ')}`);
// --weather rain|storm|clearing|fog|clear: hold that weather (stills, bursts and the bench); fair when left out.
const weather = arg('weather');
// --brand: the stills the page ships, as scripts/pictures.ts's recipes say, recorded there with their inputs as they
// were before the bundle (pictures.ts `record` refuses if they moved meanwhile).
let brand: Record<string, Snap> | undefined;
// The opening's records to write (pictures.ts `State`): story.ts `opening`, made in Chrome as the page runs it, gzipped.
const states: { out: string; time: number }[] = [];
if (has('brand')) {
	if (arg('rev') || arg('src')) throw new Error('--brand renders the pictures of this tree, from this tree: no --rev or --src');
	const named = arg('brand');
	const all = Object.keys(PICTURES).filter((n) => PICTURES[n]!.kind === 'still' || PICTURES[n]!.kind === 'state');
	const names = named && !named.startsWith('--') ? named.split(',') : all;
	for (const n of names) if (!all.includes(n)) throw new Error(`--brand: "${n}" is not a still or the opening's record (${all.join(', ')})`);
	brand = await snapshot(root, names);
	for (const n of names) {
		const r = PICTURES[n]!;
		if (r.kind === 'state') {
			states.push({ out: path.join(root, r.file), time: r.time });
			continue;
		}
		if (r.kind !== 'still') continue;
		shots.push({ out: path.join(root, r.file), phone: r.phone ?? false, time: r.time, width: r.size[0], height: r.size[1], quality: r.quality, weather: r.weather, fire: r.fire ?? false, mirror: r.mirror ?? false });
	}
} else if (arg('plan')) {
	shots.push(...((await Bun.file(arg('plan')!).json()) as Shot[]));
} else if (!has('bench') && !has('burst') && !arg('leaf-dump') && !arg('where') && !arg('film')) {
	const out = arg('out');
	if (!out) throw new Error('give --out <file.png|file.webp>, --brand or --bench');
	const phone = has('phone');
	const [width, height] = sizeOf(phone);
	const zoom = arg('zoom')?.split(',').map(Number) as [number, number, number] | undefined;
	if (zoom && zoom.length !== 3) throw new Error('--zoom: u,v,k');
	const times = arg('times')?.split(',');
	if (times) {
		// One file per second named, `<out>-00.png` on: frames to lay side by side and judge motion by.
		const ext = path.extname(out);
		times.forEach((entry, i) => {
			const [time, wx] = entry.split(':');
			shots.push({ out: path.resolve(`${out.slice(0, -ext.length)}-${String(i).padStart(2, '0')}${ext}`), phone, time: Number(time), width, height, zoom, quality, weather: wx });
		});
	} else shots.push({ out: path.resolve(out), phone, time: Number(arg('time') ?? TIME), width, height, zoom, quality });
}

// --src <dir>: bundle <dir>/client/hero.ts, a pinned copy of the client (to measure while files here are mid-edit).
// --rev <git rev>: the client as it is at that commit (git archive into a temporary folder): `--rev HEAD` for the
// "before" of a change, or to render past another lane's half-written files; `--rev HEAD~3` further back.
let src = arg('src');
const rev = arg('rev');
if (rev) {
	src = await mkdtemp(path.join(tmpdir(), 'hero-rev-'));
	const top = (await Bun.$`git -C ${root} rev-parse --show-toplevel`.text()).trim();
	const sub = path.relative(top, root);
	await Bun.$`git -C ${top} archive ${rev} ${sub}/client | tar -x -C ${src}`;
	src = path.join(src, sub);
}
const built = await Bun.build({ entrypoints: [path.join(src ?? root, 'client/hero.ts')], target: 'browser', format: 'esm', minify: false });
if (!built.success) throw new AggregateError(built.logs, 'client/hero.ts did not bundle');
const js = await built.outputs[0].text();
const page_html = '<!doctype html><meta charset="utf-8"><style>html,body{margin:0;background:#f4ecd8}canvas{display:block}</style><canvas id="c"></canvas>';
const server = Bun.serve({
	port: 0,
	fetch(req) {
		const u = new URL(req.url);
		if (u.pathname === '/hero.js') return new Response(js, { headers: { 'content-type': 'text/javascript' } });
		return new Response(page_html, { headers: { 'content-type': 'text/html' } });
	},
});
const base = `http://localhost:${server.port}/`;
const browser = await chromium.launch({
	executablePath: CHROME,
	headless: true,
	args: ['--enable-unsafe-webgpu', '--enable-features=Vulkan,WebGPU', '--use-angle=metal', '--ignore-gpu-blocklist'],
});
try {
	const errors: string[] = [];
	const open = async (w: number, h: number, dpr: number) => {
		const ctx = await browser.newContext({ viewport: { width: Math.min(w, 4000), height: Math.min(h, 4000) }, deviceScaleFactor: dpr });
		const page = await ctx.newPage();
		page.on('console', (m) => {
			if (m.type() === 'error' || m.type() === 'warning') errors.push(`[${m.type()}] ${m.text()}`);
		});
		page.on('pageerror', (e) => errors.push(`[pageerror] ${e.message}`));
		await page.goto(base, { waitUntil: 'load', timeout: 30_000 });
		return { ctx, page };
	};
	if (has('burst')) {
		const [from, seconds, fps] = (arg('burst') ?? '').split(',').map(Number);
		if (!(seconds > 0 && fps > 0)) throw new Error('--burst: from,seconds,fps');
		const phone = has('phone');
		const [width, height] = arg('size') ? sizeOf(phone) : phone ? [600, 750] : [1200, 675];
		// Parts of the wide frame, as left, top, right, bottom shares: what should sway slowly or hold still.
		// With --zoom (and --follow or --at) the closer look is held still: then the parts are the whole and its middle.
		const burstZoom = arg('zoom')?.split(',').map(Number) as [number, number, number] | undefined;
		const PARTS: Record<string, [number, number, number, number]> = burstZoom ? { all: [0, 0, 1, 1], middle: [0.3, 0.2, 0.7, 0.8] } : {
			all: [0, 0, 1, 1],
			crowns: [0.62, 0.02, 1, 0.78],
			backwood: [0, 0, 0.28, 0.3],
			ivy: [0.3, 0.1, 0.56, 0.45],
			slabs: [0.1, 0.56, 0.46, 0.8],
			grass: [0, 0.82, 0.4, 1],
		};
		const { ctx, page } = await open(width, height, 1);
		const res = await page.evaluate(
			async ([o, scenes]) => {
				const m = await import('/hero.js' as string);
				const canvas = document.getElementById('c') as HTMLCanvasElement;
				// (--scene: story.ts reads this.)
				(globalThis as { __heroScenes?: string }).__heroScenes = scenes;
				const got = await m.burst(canvas, o);
				if (typeof got === 'string') return { err: got as string };
				return { parts: { ...got.parts, ...(got.shift ? { shift: got.shift } : {}) }, frames: got.frames as string[], png: canvas.toDataURL('image/png').split(',')[1] };
			},
			[{ phone, width, height, from, n: Math.round(seconds * fps) + 1, fps, parts: PARTS, weather, zoom: burstZoom, follow, track: has('track'), noBirds: has('no-birds'), at: lookAt, keep: Number(arg('strip') ?? 0), keepFrom: Number(arg('strip-from') ?? 0), ink: has('ink'), ...(arg('seed') ? { seed: Number(arg('seed')) } : {}), calm: has('calm'), ...(arg('art') ? { art: Number(arg('art')) } : {}), ...(arg('drift') ? { drift: Number(arg('drift')), still: [0.375, 0.37, 0.465, 0.6] as [number, number, number, number], pan: process.argv.includes('--pan'), resize: process.argv.includes('--resize') } : {}) }, arg('scene') ?? ''] as const,
		);
		await ctx.close();
		if ('err' in res) throw new Error(`burst: ${res.err}; ${errors.join('; ')}`);
		const out = arg('out');
		if (out) await Bun.write(path.resolve(out), Buffer.from(res.png, 'base64'));
		// --strip k [--strip-from i]: k frames from frame i, `<out>-strip-00.png` on.
		if (out)
			for (const [i, f] of res.frames.entries()) await Bun.write(path.resolve(`${out.slice(0, -path.extname(out).length)}-strip-${String(i).padStart(2, '0')}.png`), Buffer.from(f.split(',')[1], 'base64'));
		const sum = (xs: number[]) => xs.reduce((a, b) => a + b, 0);
		const r2 = (x: number) => Math.round(x * 100) / 100;
		const rows: Record<string, unknown> = {};
		const { shift, ...parts } = res.parts as Record<string, { changed: number[]; flips: number[]; lum: number[]; ink?: number[]; inkFlicker?: number[] }> & { shift?: { moved: [number, number][]; resizedAt?: number } };
		if (shift) {
			// How far the cabinets (which stand still in the world) moved from each frame to the next, in pixels.
			const tally: Record<string, number> = {};
			for (const [dx, dy] of shift.moved) tally[`${dx},${dy}`] = (tally[`${dx},${dy}`] ?? 0) + 1;
			// (The one pair across a --resize is a new layout, not a glide: named, and left out of the worst.)
			const glide = shift.moved.filter((_, k) => k !== shift.resizedAt);
			rows.viewMoved = { worst: Math.max(...glide.map(([dx, dy]) => Math.max(Math.abs(dx), Math.abs(dy)))), ...(shift.resizedAt === undefined ? {} : { atResize: shift.moved[shift.resizedAt] }), total: shift.moved.reduce((a, m) => [a[0] + m[0], a[1] + m[1]], [0, 0]), tally };
		}
		for (const [k, p] of Object.entries(parts)) {
			const d = p.lum.slice(1).map((v, i) => v - p.lum[i]);
			rows[k] = {
				// per thousand pixels, per frame
				changedMean: r2(sum(p.changed) / p.changed.length),
				changedWorst: Math.max(...p.changed),
				flipsMean: r2(sum(p.flips) / p.flips.length),
				flipsWorst: Math.max(...p.flips),
				// brightness: the net move over the burst, and how much of all movement went against it or beyond it
				lumNet: r2(p.lum[p.lum.length - 1] - p.lum[0]),
				lumPath: r2(sum(d.map(Math.abs))),
				lumWorstStep: r2(Math.max(...d.map(Math.abs))),
				// --ink: how much of the part is ink, and of the ink, per thousand, what flickered where nothing moved
				...(p.ink && p.inkFlicker ? { inkMean: r2(sum(p.ink) / p.ink.length), inkFlickerMean: r2(sum(p.inkFlicker) / p.inkFlicker.length), inkFlickerWorst: Math.max(...p.inkFlicker) } : {}),
				...(has('series') ? { changed: p.changed, flips: p.flips, lum: p.lum } : {}),
			};
		}
		console.log(JSON.stringify({ burst: { from, seconds, fps, size: [width, height] }, parts: rows, errors }));
	} else if (arg('film')) {
		// --film film.json --frames dir: each frame of the run as it is drawn, a PNG a frame (lossless), dir/00000.png on.
		const o = (await Bun.file(arg('film')!).json()) as { width: number; height: number; n: number };
		const dir = arg('frames');
		if (!dir) throw new Error('--film needs --frames <dir>');
		await mkdir(dir, { recursive: true });
		const { ctx, page } = await open(o.width, o.height, 1);
		const written: Promise<number>[] = [];
		await page.exposeFunction('__filmFrame', (i: number, b64: string) => {
			written.push(Bun.write(path.join(dir, `${String(i).padStart(5, '0')}.png`), Buffer.from(b64, 'base64')));
		});
		const t0 = performance.now();
		const err = await page.evaluate(async (o) => {
			const m = await import('/hero.js' as string);
			const canvas = document.getElementById('c') as HTMLCanvasElement;
			const send = (globalThis as unknown as { __filmFrame: (i: number, b64: string) => Promise<void> }).__filmFrame;
			return (await m.film(canvas, o, async (i: number) => {
				const blob = await new Promise<Blob | null>((r) => canvas.toBlob(r, 'image/png'));
				if (!blob) throw new Error(`frame ${i}: the canvas gave no picture`);
				const bytes = new Uint8Array(await blob.arrayBuffer());
				let bin = '';
				for (let k = 0; k < bytes.length; k += 0x8000) bin += String.fromCharCode(...bytes.subarray(k, k + 0x8000));
				await send(i, btoa(bin));
			})) as string | null;
		}, o);
		await ctx.close();
		if (err) throw new Error(`film: ${err}; ${errors.join('; ')}`);
		await Promise.all(written);
		console.log(JSON.stringify({ film: dir, frames: written.length, ms: Math.round(performance.now() - t0), errors: errors.splice(0) }));
	} else if (arg('where')) {
		// --where kind [--near x,y,z] [--time t]: the six plants of that kind nearest the point (and, for drippers, when each dumps).
		const { ctx, page } = await open(64, 64, 1);
		const res = await page.evaluate(
			async ([kind, near, after]) => {
				const m = await import('/hero.js' as string);
				return m.where(kind, near ?? undefined, after);
			},
			[arg('where')!, arg('near')?.split(',').map(Number) ?? null, Number(arg('time') ?? TIME)] as const,
		);
		await ctx.close();
		console.log(JSON.stringify({ where: res, errors }));
	} else if (arg('leaf-dump')) {
		// --leaf-dump x,y,z [--time t]: the dripping leaf nearest that point and when it next dumps its water (then
		// look at it: --at its place, --times round `at`, --weather rain).
		const p = arg('leaf-dump')!.split(',').map(Number);
		const { ctx, page } = await open(64, 64, 1);
		const res = await page.evaluate(
			async ([p, after]) => {
				const m = await import('/hero.js' as string);
				return m.leafNear(p, after);
			},
			[p, Number(arg('time') ?? TIME)] as const,
		);
		await ctx.close();
		console.log(JSON.stringify({ leaf: res, errors }));
	} else if (has('bench')) {
		const phone = has('phone');
		const dpr = Number(arg('dpr') ?? 2);
		const [width, height] = arg('size') ? sizeOf(phone) : phone ? [780, 910] : [2880, 1800];
		const frames = Number(arg('frames') ?? 120);
		const { ctx, page } = await open(Math.round(width / dpr), Math.round(height / dpr), dpr);
		const res = await page.evaluate(
			async ([phone, width, height, dpr, frames, weather]) => {
				const m = await import('/hero.js' as string);
				return m.bench(document.getElementById('c'), { phone, width, height, dpr, frames, weather });
			},
			[phone, width, height, dpr, frames, weather] as const,
		);
		await ctx.close();
		if (typeof res === 'string') throw new Error(`bench: ${res}; ${errors.join('; ')}`);
		const q = (xs: number[]) => {
			const s = xs.slice().sort((a, b) => a - b);
			const at = (p: number) => Math.round(s[Math.min(s.length - 1, Math.floor(s.length * p))] * 100) / 100;
			return s.length ? { median: at(0.5), p95: at(0.95), worst: at(1), n: s.length } : null;
		};
		// The first frames compile and upload: leave them out. (ropeFirstMs: the strands settling into the wind on the first frame.)
		console.log(JSON.stringify({ bench: { phone, canvas: [width, height], dpr, internal: res.internal, gpuMs: q(res.gpu.slice(10)), scriptMs: q(res.cpu.slice(10)), ropeMs: q(res.rope.slice(10)), ropeFirstMs: Math.round(res.rope[0] * 100) / 100 }, errors }));
	}
	for (const s of shots) {
		await mkdir(path.dirname(s.out), { recursive: true });
		const { ctx, page } = await open(s.width, s.height, 1);
		const type = s.out.endsWith('.webp') ? 'image/webp' : 'image/png';
		const t0 = performance.now();
		const data = await page.evaluate(
			async ([o, type, quality, rehearse, scenes]) => {
				const m = await import('/hero.js' as string);
				const canvas = document.getElementById('c') as HTMLCanvasElement;
				const t0 = performance.now();
				// (--rehearse: the robot is put through acts of its own from second 0; story.ts reads this.)
				(globalThis as { __heroRehearse?: string }).__heroRehearse = rehearse;
				(globalThis as { __heroScenes?: string }).__heroScenes = scenes;
				const err = await m.still(canvas, o);
				if (err) return { err: err as string };
				// (A tree from before --prints, as --rev may build, has none to give.)
				const prints = (m.stillPrints?.() ?? []) as { who: string; x: number; z: number; age: number }[];
				// The canvas holds the frame only until it is presented: read it now.
				const blob = await new Promise<Blob | null>((r) => canvas.toBlob(r, type, quality));
				await m.stillDone();
				if (!blob) return { err: 'the canvas gave no picture' };
				const bytes = new Uint8Array(await blob.arrayBuffer());
				let bin = '';
				for (let i = 0; i < bytes.length; i += 0x8000) bin += String.fromCharCode(...bytes.subarray(i, i + 0x8000));
				return { b64: btoa(bin), ms: performance.now() - t0, prints };
			},
			[{ phone: s.phone, time: s.time, width: s.width, height: s.height, zoom: s.zoom ?? (lookAt ? [0, 0, 6] : undefined), follow, at: lookAt, noWalkers: has('no-walkers'), noBirds: has('no-birds'), fire: s.fire ?? has('fire'), mirror: s.mirror ?? has('mirror'), ...(arg('hdr') ? { hdr: arg('hdr') } : {}), ...(arg('art') ? { art: Number(arg('art')) } : {}), hover, weather: s.weather ?? weather, ...(arg('seed') ? { seed: Number(arg('seed')) } : {}), calm: has('calm') }, type, s.quality, arg('rehearse') ?? '', arg('scene') ?? ''] as const,
		);
		await ctx.close();
		if ('err' in data) throw new Error(`${s.out}: ${data.err}; ${errors.join('; ')}`);
		const bytes = Buffer.from(data.b64, 'base64');
		await Bun.write(s.out, bytes);
		console.log(JSON.stringify({ file: s.out, bytes: bytes.length, size: [s.width, s.height], time: s.time, phone: s.phone, ms: Math.round(performance.now() - t0), ...(has('prints') ? { prints: data.prints } : {}), errors: errors.splice(0) }));
	}
	for (const s of states) {
		const { ctx, page } = await open(320, 200, 1);
		const t0 = performance.now();
		const got = await page.evaluate(async (time) => {
			const m = await import('/hero.js' as string);
			const rec = (await m.opening()) as Uint8Array;
			let bin = '';
			for (let i = 0; i < rec.length; i += 0x8000) bin += String.fromCharCode(...rec.subarray(i, i + 0x8000));
			return { b64: btoa(bin), time };
		}, s.time);
		await ctx.close();
		const raw = Buffer.from(got.b64, 'base64');
		// (Level 9 and no name or time in the header: the same record gives the same bytes.)
		const bytes = Bun.gzipSync(raw, { level: 9 });
		await Bun.write(s.out, bytes);
		console.log(JSON.stringify({ file: s.out, bytes: bytes.length, raw: raw.length, time: s.time, ms: Math.round(performance.now() - t0), errors: errors.splice(0) }));
	}
	if (brand) await record(root, brand);
	if (has('sheet') && shots.length > 1) {
		// --sheet n: the frames joined into one picture, n to a row, at half size, to judge a day or a weather at a glance.
		const sheet = path.resolve(arg('out') as string);
		const per = Number(arg('sheet')) || 4;
		// (Rows appended, not `montage`: that one wants a font, which a bare machine may not have.)
		const rows: string[] = [];
		for (let i = 0; i < shots.length; i += per) rows.push('(', ...shots.slice(i, i + per).map((s) => s.out), '+append', ')');
		const p = Bun.spawn(['magick', '-background', '#14121c', ...rows, '-append', '-resize', '50%', sheet], { stderr: 'pipe' });
		if ((await p.exited) !== 0) throw new Error(`magick: ${await new Response(p.stderr).text()}`);
		console.log(JSON.stringify({ sheet, frames: shots.length }));
	}
} finally {
	await browser.close();
	server.stop(true);
}

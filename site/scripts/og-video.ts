/**
 * Renders static/og.mp4, the link preview's loop: og.png's card (scripts/og-card.ts) over the scene "First fire"
 * alive, as the home page draws it. gen/home.ts names it in the page's og:video tags; iMessage plays such a file inline,
 * muted and looping (Apple TN3156), Discord and Facebook play it, and the rest show og.png.
 *
 *   bun scripts/og-video.ts            # renders static/og.mp4 and records it in scripts/pictures.json
 *   bun scripts/og-video.ts --twice    # renders the frames twice and encodes twice: fails unless both match byte for byte
 *   bun scripts/og-video.ts --keep <dir>   # also leaves the frames, the card and the seam's numbers in <dir>
 *   bun scripts/og-video.ts --seams    # only lists the ranked stretches (step 1) as JSON lines, rendering nothing
 *
 * The recipe is scripts/pictures.ts's `og-video` (what each field means is on its type, `Video`). How it is made:
 *
 *   1. The stretches. The story is stepped here (story.ts `at`, the page's own code) at each twelfth of a second in
 *      the recipe's `search`; a stretch of `length` closes by `cost`, how far its last `fade` seconds of the two
 *      walkers' bones are from its first, and is settled by `motion`, how much those bones move in those seconds at
 *      both ends (the robot typing and the fox sitting move little; a walk a lot). Each start's best length, ranked by
 *      cost plus motion, the starts `spread` seconds apart, both walkers by the desk at each end; at most `tries`.
 *      Every lane's change to the scene moves them, so no one moment is named: steps 2 to 4 go down the list until a
 *      stretch passes the loop-point check (`loopPoint`) within the budget, and fail naming every try.
 *   2. The frames: scripts/hero-shot.ts --film (mount.ts `film`, Chrome with WebGPU), `frame`-sized, `fps` a second,
 *      the loop's frames and `fade` seconds more, PNG (lossless).
 *   3. The card: og-card.ts's page with nothing under it, a screenshot with no background (Chrome on the CPU, as og.png).
 *   4. ffmpeg: the last `fade` seconds cross-faded into the first (frame k of the loop is the frame a loop later at
 *      weight 1 - (k + 0.5) / F and itself at (k + 0.5) / F, F the fade's frames), so the last frame runs on into the
 *      first; cut to `size` as og.png cuts its still; the card laid over; RGB to BT.709 4:2:0 at the same size (no
 *      scaling: one art pixel is one pixel of the file); x264 High, veryslow, tuned for animation, one key frame,
 *      sharper toward both ends (`zones` below), `faststart` (the index first: a player starts before the end has come), no audio, no muxer version stamped.
 *
 * x264 is ffmpeg's libx264 (on this Mac the nix profile's ffmpeg); it gives the same bytes for the same frames with
 * its threads pinned, and Chrome draws the same frames for the same tree: `--twice` proves both. It is not
 * VideoToolbox (the hardware encoder's bytes are not promised the same, and it is worse at a size) nor WebCodecs
 * (Chrome's software H.264 is OpenH264, Baseline only).
 */
import { createHash } from 'node:crypto';
import { mkdir, mkdtemp, readdir, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { chromium } from 'playwright-core';
// The scene's modules load in this order (engine and behave before story: their cycle through mount.ts), as
// scripts/hero-timeline.ts loads them.
import '../client/lib/hero/engine';
import '../client/lib/hero/behave';
import '../client/lib/hero/mount';
import { layWorld } from '../client/lib/hero/scene';
import { weatherAt } from '../client/lib/hero/sky';
import { CLICKS, FPS, REST, at, holdFire } from '../client/lib/hero/story';
import { DESK } from '../client/lib/hero/world';
import { flameSvg } from '../gen/home';
import { STILL_Y, cardHtml } from './og-card';
import { PICTURES, type Video, record, snapshot } from './pictures';
import { heavyProcess } from './heavy';

// One of the Mac's heavy slots while this runs (none more when a run that holds one started it): scripts/heavy.ts.
await heavyProcess('og-video');

const CHROME = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
const root = path.join(import.meta.dirname, '..');
const NAME = 'og-video';
const V = PICTURES[NAME] as Video;
/** x264's threads, pinned: its output is the same for the same frames and settings. */
const THREADS = 8;

const argv = process.argv.slice(2);
const twice = argv.includes('--twice');
const keepAt = argv.indexOf('--keep');
const keep = keepAt >= 0 ? argv[keepAt + 1] : undefined;

const sha256 = (b: Uint8Array) => createHash('sha256').update(b).digest('hex');

/** The two walkers' bones (the animator's: 1..11 and 26..47; the world's own, 24 and 25, and the birds' are not theirs). */
const WALKERS = [...Array(48).keys()].filter((i) => (i >= 1 && i <= 11) || (i >= 26 && i <= 47));

export type Seam = { from: number; steps: number; seconds: number; cost: number; motion: number; fox: [number, number]; robot: [number, number] };

/** The stretches the loop may be, best first, from the story itself (see the file's head, 1). */
export function seams(v: Video): Seam[] {
	layWorld();
	holdFire(true);
	const spell = { seed: 1, origin: 0, force: v.weather, calm: false };
	const fade = Math.round(v.fade * FPS);
	const [lo, hi] = [Math.round(v.search[0] * FPS), Math.round(v.search[1] * FPS)];
	const [shortest, longest] = [Math.round(v.length[0] * FPS), Math.round(v.length[1] * FPS)];
	const steps: { bones: Float64Array; near: boolean; fox: [number, number]; robot: [number, number] }[] = [];
	for (let s = lo; s <= hi + longest + fade; s++) {
		const t = s / FPS;
		const f = at(t, { ...REST, weather: weatherAt(t, spell) });
		const where = (who: string): [number, number] => {
			const c = CLICKS.find((c) => c.who === who);
			if (!c) throw new Error(`og-video: story.ts CLICKS has no "${who}"`);
			return [c.at[0], c.at[2]];
		};
		const fox = where('fox');
		const robot = where('robot');
		const by = ([x, z]: [number, number]) => Math.hypot(x - DESK[0], z - DESK[2]) <= v.near;
		steps.push({ bones: Float64Array.from(WALKERS.flatMap((b) => Array.from(f.bones[b] as ArrayLike<number>))), near: by(fox) && by(robot), fox, robot });
	}
	const apart = (a: Float64Array, b: Float64Array) => {
		let d = 0;
		for (let j = 0; j < a.length; j++) d += Math.abs(a[j]! - b[j]!);
		return d;
	};
	/** How much the walkers move over the `fade` steps from step `i`. */
	const moving = (i: number) => {
		let d = 0;
		for (let k = 0; k < fade; k++) d += apart(steps[i + k]!.bones, steps[i + k + 1]!.bones);
		return d;
	};
	const each: Seam[] = [];
	for (let i = 0; i <= hi - lo; i++) {
		if (!steps[i]!.near) continue;
		let best: Seam | null = null;
		for (let n = shortest; n <= longest; n++) {
			if (!steps[i + n]!.near) continue;
			let cost = 0;
			for (let k = 0; k <= fade; k++) cost += apart(steps[i + k]!.bones, steps[i + n + k]!.bones);
			if (!(cost === cost)) throw new Error(`og-video: a walker's bone is not a number at second ${(lo + i) / FPS}`);
			if (!best || cost < best.cost) best = { from: (lo + i) / FPS, steps: n, seconds: n / FPS, cost, motion: moving(i) + moving(i + n), fox: steps[i]!.fox, robot: steps[i]!.robot };
		}
		if (best && best.cost <= v.seamMax) each.push(best);
	}
	if (!each.length) throw new Error(`og-video: no stretch of ${v.length.join('..')} s starting in seconds ${v.search.join('..')} (${v.weather}) has the fox and the robot within ${v.near} m of the desk at both ends and closes within seamMax ${v.seamMax}: the story moved; choose another search or weather in scripts/pictures.ts`);
	const ranked: Seam[] = [];
	for (const c of each.sort((a, b) => a.cost + a.motion - (b.cost + b.motion))) {
		if (ranked.length < v.tries && ranked.every((r) => Math.abs(r.from - c.from) >= v.spread)) ranked.push(c);
	}
	return ranked;
}

/** Runs a command with a timeout; throws with its output's tail. */
async function run(cmd: string[], timeoutMs: number): Promise<string> {
	const p = Bun.spawn(cmd, { cwd: root, stdout: 'pipe', stderr: 'pipe' });
	const timer = setTimeout(() => p.kill(), timeoutMs);
	const [out, err] = await Promise.all([new Response(p.stdout).text(), new Response(p.stderr).text()]);
	const code = await p.exited;
	clearTimeout(timer);
	if (code !== 0) throw new Error(`${cmd.slice(0, 3).join(' ')} exited ${code}${p.signalCode ? ` (killed after ${timeoutMs} ms)` : ''}: ${(err || out).trim().split('\n').slice(-4).join(' | ')}`);
	return out;
}

const ffmpeg = Bun.which('ffmpeg');
if (!ffmpeg) throw new Error('og-video: no ffmpeg on PATH (it needs one built with libx264)');
if (!(await run([ffmpeg, '-hide_banner', '-encoders'], 20_000)).includes('libx264')) throw new Error(`og-video: ${ffmpeg} has no libx264 encoder`);

/** The frames of the loop and its fade, drawn by hero-shot --film into `dir`; their digests, in order. */
async function frames(dir: string, s: Seam): Promise<string[]> {
	if (V.fps % FPS) throw new Error(`og-video: fps ${V.fps} is not a whole number of frames a story step (${FPS} a second)`);
	const n = (s.steps * V.fps) / FPS + Math.round(V.fade * V.fps);
	const spec = path.join(dir, 'film.json');
	await Bun.write(spec, JSON.stringify({ width: V.frame[0], height: V.frame[1], from: s.from, n, fps: V.fps, weather: V.weather, fire: true, light: V.light }));
	await run(['bun', path.join(root, 'scripts/hero-shot.ts'), '--film', spec, '--frames', path.join(dir, 'frames')], 120_000 + n * 1_000);
	const names = (await readdir(path.join(dir, 'frames'))).filter((f) => f.endsWith('.png')).sort();
	if (names.length !== n) throw new Error(`og-video: hero-shot --film wrote ${names.length} frames, not ${n}`);
	return Promise.all(names.map(async (f) => sha256(new Uint8Array(await Bun.file(path.join(dir, 'frames', f)).arrayBuffer()))));
}

/** The card with nothing under it, as a PNG with alpha, `size`. */
async function card(out: string): Promise<void> {
	const server = Bun.serve({
		port: 0,
		async fetch(req) {
			const u = new URL(req.url);
			if (u.pathname === '/') return new Response('<!doctype html><meta charset="utf-8"><body></body>', { headers: { 'content-type': 'text/html' } });
			const f = Bun.file(path.join(root, 'static', u.pathname));
			return (await f.exists()) ? new Response(f) : new Response('not found', { status: 404 });
		},
	});
	// No GPU here, as for og.png: the type is rasterised on the CPU, the same bytes every run.
	const browser = await chromium.launch({ executablePath: CHROME, headless: true, args: ['--disable-gpu'] });
	try {
		const page = await (await browser.newContext({ viewport: { width: V.size[0], height: V.size[1] }, deviceScaleFactor: 1 })).newPage();
		const base = `http://localhost:${server.port}`;
		// The page's origin is the server's, as og.png's is: fonts from another origin than the page's are refused.
		await page.goto(`${base}/`, { waitUntil: 'load', timeout: 30_000 });
		const fonts = V.fonts.map((f) => `${base}/${path.relative('static', f)}`);
		await page.setContent(cardHtml({ size: V.size, fonts, flame: flameSvg() }), { waitUntil: 'load', timeout: 30_000 });
		const faces = await page.evaluate(async () => {
			await document.fonts.ready;
			return [...document.fonts].map((f) => `${f.family} ${f.status}`);
		});
		if (faces.some((f) => !f.endsWith(' loaded') && !f.startsWith('Inter '))) throw new Error(`og-video: the card's faces did not load: ${faces.join(', ')}`);
		await page.screenshot({ path: out, type: 'png', omitBackground: true });
	} finally {
		await browser.close();
		server.stop(true);
	}
}

/**
 * x264's zones for a loop of `n` frames at `crf`: the quality rises a crf step a frame toward both ends, to `crfEnds`
 * at the first frame and the last. The one key frame (the first) is drawn afresh where the loop closes, its coding
 * noise not the last frame's: at one crf throughout that step stood out (a mean 3.7 of 255 against 1.0 between
 * other frames, 2026-12-06), with sharp ends it is about 1.9 for some 2% of the bytes.
 */
const zones = (n: number, crf: number) =>
	Array.from({ length: Math.max(0, crf - V.crfEnds) }, (_, i) => `${i},${i},crf=${V.crfEnds + i}/${n - 1 - i},${n - 1 - i},crf=${V.crfEnds + i}`).join('/');

/** The loop, encoded from `dir`'s frames and card at `crf` (see the file's head, 4). */
async function encode(dir: string, s: Seam, crf: number, out: string): Promise<void> {
	const n = (s.steps * V.fps) / FPS;
	const f = Math.round(V.fade * V.fps);
	const [w, h] = V.size;
	const top = Math.round(((V.frame[1] - h) * STILL_Y) / 100);
	const graph = [
		'[0:v]format=gbrp,split=3[a][b][c]',
		`[a]trim=start_frame=${n}:end_frame=${n + f},setpts=PTS-STARTPTS[tail]`,
		`[b]trim=start_frame=0:end_frame=${f},setpts=PTS-STARTPTS[head]`,
		`[tail][head]blend=all_expr='A*(1-(N+0.5)/${f})+B*((N+0.5)/${f})'[seam]`,
		`[c]trim=start_frame=${f}:end_frame=${n},setpts=PTS-STARTPTS[mid]`,
		`[seam][mid]concat=n=2:v=1:a=0,crop=${w}:${h}:${Math.round((V.frame[0] - w) / 2)}:${top}[film]`,
		'[1:v]format=gbrap[card]',
		'[film][card]overlay=0:0:format=gbrp:shortest=1,scale=out_color_matrix=bt709:out_range=tv:flags=accurate_rnd+full_chroma_int,format=yuv420p,setparams=color_primaries=bt709:color_trc=bt709:colorspace=bt709:range=tv[out]',
	].join(';');
	await run(
		[
			ffmpeg!, '-v', 'error', '-y', '-framerate', String(V.fps), '-i', path.join(dir, 'frames/%05d.png'), '-loop', '1', '-framerate', String(V.fps), '-i', path.join(dir, 'card.png'),
			'-filter_complex', graph, '-map', '[out]', '-frames:v', String(n), '-an',
			'-c:v', 'libx264', '-preset', 'veryslow', '-tune', 'animation', '-crf', String(crf), '-profile:v', 'high', '-level:v', '4.0', '-g', String(n), '-threads', String(THREADS), ...(zones(n, crf) ? ['-x264-params', `zones=${zones(n, crf)}`] : []),
			'-color_primaries', 'bt709', '-color_trc', 'bt709', '-colorspace', 'bt709', '-color_range', 'tv',
			'-movflags', '+faststart', '-map_metadata', '-1', '-fflags', '+bitexact', '-flags:v', '+bitexact', out,
		],
		300_000,
	);
}

/**
 * How much the decoded loop changes where it closes (last frame to first) against its other steps: each the mean
 * absolute difference of two frames' luma, 0..255. Refuses a loop point more than `WRAP_MAX` times the median step.
 */
const WRAP_MAX = 3;
type Loop = { wrap: number; median: number; max: number; ok: boolean };
async function loopPoint(file: string): Promise<Loop> {
	const [w, h] = V.size;
	const p = Bun.spawn([ffmpeg!, '-v', 'error', '-i', file, '-f', 'rawvideo', '-pix_fmt', 'gray', '-'], { stdout: 'pipe' });
	const all = new Uint8Array(await new Response(p.stdout).arrayBuffer());
	if ((await p.exited) !== 0) throw new Error(`og-video: ffmpeg could not decode ${file}`);
	const n = all.length / (w * h);
	const steps = Array.from({ length: n }, (_, i) => {
		const a = all.subarray(i * w * h, (i + 1) * w * h);
		const b = all.subarray(((i + 1) % n) * w * h, (((i + 1) % n) + 1) * w * h);
		let d = 0;
		for (let j = 0; j < a.length; j++) d += Math.abs(a[j]! - b[j]!);
		return d / a.length;
	});
	const wrap = steps[n - 1]!;
	const rest = steps.slice(0, -1).sort((a, b) => a - b);
	const r = (x: number) => Math.round(x * 1000) / 1000;
	const median = rest[rest.length >> 1]!;
	return { wrap: r(wrap), median: r(median), max: r(rest[rest.length - 1]!), ok: wrap <= WRAP_MAX * median };
}

/**
 * Frames, card and file for one stretch in a fresh directory: the file's bytes, the crf it took and its loop point,
 * or why it will not do (over the budget at `crfMax`, or a loop point that jumps).
 */
type Made = { framesDigest: string[]; cardDigest: string; bytes: Uint8Array; crf: number; loop: Loop };
async function make(dir: string, s: Seam): Promise<Made | { refused: string }> {
	await mkdir(dir, { recursive: true });
	const framesDigest = await frames(dir, s);
	await card(path.join(dir, 'card.png'));
	const cardDigest = sha256(new Uint8Array(await Bun.file(path.join(dir, 'card.png')).arrayBuffer()));
	for (let crf = V.crf; crf <= V.crfMax; crf++) {
		const out = path.join(dir, `og-${crf}.mp4`);
		await encode(dir, s, crf, out);
		const bytes = new Uint8Array(await Bun.file(out).arrayBuffer());
		if (bytes.length > V.budget) continue;
		const loop = await loopPoint(out);
		return loop.ok ? { framesDigest, cardDigest, bytes, crf, loop } : { refused: `the loop jumps where it closes at crf ${crf}: ${JSON.stringify(loop)} (over ${WRAP_MAX} times the median)` };
	}
	return { refused: `over ${V.budget} bytes even at crf ${V.crfMax}` };
}

if (argv.includes('--seams')) {
	for (const s of seams(V)) console.log(JSON.stringify(s));
	process.exit(0);
}

const before = await snapshot(root, [NAME]);
const tmp = keep ?? (await mkdtemp(path.join(tmpdir(), 'og-video-')));
try {
	const t0 = performance.now();
	const ranked = seams(V);
	const tried: { from: number; seconds: number; refused: string }[] = [];
	let chosen: { s: Seam; a: Made; dir: string } | null = null;
	for (const [i, s] of ranked.entries()) {
		const dir = path.join(tmp, `try-${i}`);
		const m = await make(dir, s);
		if (!('refused' in m)) {
			chosen = { s, a: m, dir };
			break;
		}
		tried.push({ from: s.from, seconds: s.seconds, refused: m.refused });
		console.error(JSON.stringify({ tried: s, refused: m.refused }));
	}
	if (!chosen) throw new Error(`og-video: none of the ${ranked.length} best stretches makes a loop that closes cleanly within the budget:\n  ${tried.map((t) => `${t.seconds.toFixed(2)} s from ${t.from.toFixed(2)}: ${t.refused}`).join('\n  ')}`);
	const { s, a } = chosen;
	console.error(JSON.stringify({ seam: s, tries: tried.length + 1 }));
	if (twice) {
		const b = await make(path.join(tmp, 'b'), s);
		if ('refused' in b) throw new Error(`og-video --twice: the second render was refused (${b.refused}) where the first passed`);
		const differ = a.framesDigest.flatMap((d, i) => (d === b.framesDigest[i] ? [] : [i]));
		if (differ.length) throw new Error(`og-video --twice: frames ${differ.slice(0, 8).join(', ')}${differ.length > 8 ? ` and ${differ.length - 8} more` : ''} differ between two renders of one tree`);
		if (a.cardDigest !== b.cardDigest) throw new Error('og-video --twice: the frames match but the two cards differ (Chrome set the type differently)');
		if (sha256(a.bytes) !== sha256(b.bytes) || a.crf !== b.crf) throw new Error('og-video --twice: the frames and the card match but the two encodes differ (x264 is not deterministic here)');
		console.error(JSON.stringify({ twice: 'same', frames: a.framesDigest.length, sha256: sha256(a.bytes) }));
	}
	const out = path.join(root, V.file);
	await Bun.write(out, a.bytes);
	console.log(JSON.stringify({ file: out, bytes: a.bytes.length, crf: a.crf, crfEnds: V.crfEnds, loop: a.loop, from: s.from, seconds: s.seconds, cost: Math.round(s.cost * 10) / 10, motion: Math.round(s.motion * 10) / 10, tries: tried.length + 1, frames: a.framesDigest.length, framesSha256: sha256(new TextEncoder().encode(a.framesDigest.join('\n'))), ms: Math.round(performance.now() - t0) }));
	await record(root, before);
} finally {
	if (!keep) await rm(tmp, { recursive: true, force: true });
}

/**
 * Renders the home page film to video, offline: every chapter and the flights between them, frame by frame at a fixed
 * rate, at the renderer's offline quality (client/lib/film-gpu.ts `setQuality('offline')`), with the score. For a
 * trailer to share, the poster's still, and the video a browser without WebGPU plays instead of the film.
 *
 *   bun scripts/film-render.ts [--url http://localhost:8799/blaze/] [--out <dir>] [--name film]
 *                              [--size 3840x2160] [--fps 60] [--chapters 0,1] [--captions on|off] [--ui on|off]
 *                              [--sub 4] [--shutter 0.5] [--scale <n>] [--crf 18] [--webm av1|vp9] [--webm-crf 30]
 *                              [--max-mb 12] [--no-audio] [--frame <chapter>,<seconds>]
 *
 * It opens the page with `?film-render` in headless Chrome (WebGPU on Metal, as scripts/film-shots.ts does). In that
 * mode the player (client/lib/film-player.ts, `FilmRender`) stands still, makes no sound and has its own clock;
 * `window.__film.seek(chapter, seconds)` steps it to an exact frame and resolves when that frame is presented. The
 * script asks for the frames in order, takes each as a lossless PNG screenshot (so the captions, which are page text,
 * are in the picture) and pipes them to two ffmpeg encoders at once: `<name>.mp4` (H.264, yuv420p, BT.709, faststart)
 * and `<name>.webm` (AV1 by SVT-AV1, or VP9 with --webm vp9). No frame is kept on disk.
 *
 * The timeline is the player's `plan`: the first chapter lands out of the cloud at 0.5 s, each chapter plays its
 * seconds (content/film.flecs) from its landing, then the next one's flight begins and lands 1.25 s later. That is the
 * plan scripts/film-audio-render.ts renders the score to, so when --chapters is every chapter, or the first few in
 * order, the script first runs it (`--wav`, and `--until` where the video ends early) and muxes the score (AAC in the
 * mp4, Opus in the webm), with a short fade where the video ends before it. With the last chapter in, the picture
 * goes on until the score's tail is over. Any other choice of chapters gives silent video (the score cannot start in
 * the middle), as does --no-audio. If the score's render fails or takes over ten minutes the script stops there,
 * before any frame is drawn.
 *
 * --size is the output in pixels. Above 1920 wide the page is laid out at half of it at two device pixels per CSS
 * pixel, so the captions are the size they are on a 1080p screen. --sub is the sub-frames averaged into each frame
 * (supersampling, and motion blur over --shutter of the frame's time); --scale the render pixels per CSS pixel (the
 * device's ratio when absent). --captions off hides the captions; --ui on shows the bar and buttons. --crf and
 * --webm-crf are the encoders' quality (lower is better and larger). --max-mb <n> is a ceiling on each file: one that
 * comes out larger is encoded again from itself at the bitrate that fits (H.264 in two passes), sound kept. The
 * page's trailer, which must stay small (README, "Film as a video"), is
 * `--size 1920x1080 --fps 30 --max-mb 12 --name trailer --out static/film`.
 * --frame c,s writes one frame as `<name>-<c>-<s>s.png` (s seconds after the chapter's flight begins; a chapter lands
 * 1.25 s in, the first 0.5 s) and no video: the poster is `--frame 0,3.1 --size 1600x900 --captions off --sub 16`.
 *
 * Needs the site served (`bunx wrangler dev --port 8799 --local`), Google Chrome, and an ffmpeg with libx264 and
 * libsvtav1 or libvpx-vp9 ($FFMPEG, else ~/.nix-profile/bin/ffmpeg, else the one on PATH).
 * Prints progress to stderr and a JSON summary to stdout: the files and their sizes, the frames, the render time per
 * frame (stepping and drawing, and taking the screenshot), whether the score was muxed, and the page's errors.
 */
import { existsSync } from 'node:fs';
import { mkdir, rename, rm, stat } from 'node:fs/promises';
import { homedir } from 'node:os';
import { join } from 'node:path';
import { chromium } from 'playwright-core';

const CHROME = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
const SITE = join(import.meta.dir, '..');
/** How long scripts/film-audio-render.ts may take, seconds. */
const SCORE_WAIT = 600;

function arg(name: string): string | undefined {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
}
const onOff = (name: string, d: boolean) => {
	const v = arg(name);
	if (v === undefined) return d;
	if (v !== 'on' && v !== 'off') throw new Error(`--${name}: on or off`);
	return v === 'on';
};
const url = arg('url') ?? 'http://localhost:8799/blaze/';
const out = arg('out') ?? `${process.env.TMPDIR ?? '/tmp'}/film-render`;
const name = arg('name') ?? 'film';
const size = /^(\d+)x(\d+)$/.exec(arg('size') ?? '3840x2160');
if (!size) throw new Error('--size: <width>x<height> in pixels, as 3840x2160');
const width = Number(size[1]);
const height = Number(size[2]);
const dsf = width > 1920 ? 2 : 1;
if (width % (2 * dsf) || height % (2 * dsf)) throw new Error(`--size: ${width}x${height} must divide by ${2 * dsf} each way`);
const fps = Number(arg('fps') ?? 60);
if (!(fps >= 20 && fps <= 240)) throw new Error('--fps: 20 to 240');
const captions = onOff('captions', true);
const ui = onOff('ui', false);
const sub = Number(arg('sub') ?? 4);
const shutter = Number(arg('shutter') ?? 0.5);
const scale = arg('scale');
const crf = Number(arg('crf') ?? 18);
const webmCrf = Number(arg('webm-crf') ?? 30);
const maxMb = arg('max-mb') === undefined ? null : Number(arg('max-mb'));
if (maxMb !== null && !(maxMb > 0)) throw new Error('--max-mb: megabytes, above 0');
const webm = arg('webm') ?? 'av1';
if (webm !== 'av1' && webm !== 'vp9') throw new Error('--webm: av1 or vp9');
const noAudio = process.argv.includes('--no-audio');
const still = arg('frame')?.split(',').map(Number);
if (still && !(still.length === 2 && still.every((v) => v >= 0))) throw new Error('--frame: <chapter>,<seconds>');
const ffmpeg = [process.env.FFMPEG, join(homedir(), '.nix-profile/bin/ffmpeg')].find((p) => p && existsSync(p)) ?? Bun.which('ffmpeg');
if (!ffmpeg && !still) throw new Error('no ffmpeg: set $FFMPEG to one with libx264 and libsvtav1 or libvpx-vp9');

type Plan = { go: number; land: number; end: number }[];
type Film = { fps: number; plan: Plan; seek(chapter: number, seconds: number): Promise<void> };

await mkdir(out, { recursive: true });
const browser = await chromium.launch({
	executablePath: CHROME,
	headless: true,
	args: ['--enable-unsafe-webgpu', '--enable-features=Vulkan,WebGPU', '--use-angle=metal', '--ignore-gpu-blocklist'],
});
const errors: string[] = [];
const summary: Record<string, unknown> = {};
try {
	const ctx = await browser.newContext({ viewport: { width: width / dsf, height: height / dsf }, deviceScaleFactor: dsf, colorScheme: 'dark' });
	const page = await ctx.newPage();
	page.on('console', (m) => {
		if (m.type() === 'error' || m.type() === 'warning') errors.push(`[${m.type()}] ${m.text()}`);
	});
	page.on('pageerror', (e) => errors.push(`[pageerror] ${e.message}`));
	const q = new URLSearchParams({ 'film-render': '1', fps: String(fps), sub: String(sub), shutter: String(shutter), ui: ui ? '1' : '0', captions: captions ? '1' : '0' });
	if (scale) q.set('scale', scale);
	await page.goto(`${url}?${q}`, { waitUntil: 'networkidle', timeout: 60_000 });
	await page.waitForFunction(() => '__film' in window || document.querySelector('.film-failed') !== null, undefined, { timeout: 60_000 });
	const failed = await page.evaluate(() => document.querySelector('.film-failed .film-msg p')?.textContent ?? null);
	if (failed) throw new Error(`${url}: the film did not start: ${failed}`);
	const plan = await page.evaluate(() => (window as unknown as { __film: Film }).__film.plan);
	const seek = (c: number, s: number) => page.evaluate(([c, s]) => (window as unknown as { __film: Film }).__film.seek(c!, s!), [c, s]);
	const cdp = await ctx.newCDPSession(page);
	const shot = async () => Buffer.from((await cdp.send('Page.captureScreenshot', { format: 'png', optimizeForSpeed: true })).data, 'base64');

	if (still) {
		const [c, s] = still as [number, number];
		if (!plan[c]) throw new Error(`--frame: chapter ${c} is not 0..${plan.length - 1}`);
		await seek(c, s);
		const file = join(out, `${name}-${c}-${s}s.png`);
		await Bun.write(file, await shot());
		summary.frame = file;
		summary.bytes = (await stat(file)).size;
	} else {
		const chapters = (arg('chapters') ?? [...plan.keys()].join(',')).split(',').map(Number);
		for (const c of chapters) if (!plan[c]) throw new Error(`--chapters: ${c} is not 0..${plan.length - 1}`);
		// The score fits when the video starts where the film does and leaves no chapter out on the way.
		const fromStart = chapters.every((c, i) => c === i);
		const audioScript = join(SITE, 'scripts/film-audio-render.ts');
		const withAudio = !noAudio && fromStart && existsSync(audioScript);
		const last = plan.length - 1;
		const whole = chapters.includes(last);
		// The score first: its length says how long the last chapter is held, and nothing is drawn if it cannot be made.
		const wav = join(out, `${name}.score.wav`);
		let scoreSeconds = 0;
		let scoreExit = 0;
		if (withAudio) {
			await rm(wav, { force: true });
			const until = whole ? [] : ['--until', String(plan[chapters.at(-1)!]!.end)];
			console.error(`the score: bun scripts/film-audio-render.ts --wav ${wav} ${until.join(' ')}`);
			const audio = Bun.spawn(['bun', audioScript, '--wav', wav, '--json', ...until], { cwd: SITE, stdout: 'ignore', stderr: 'inherit' });
			const late = setTimeout(() => audio.kill(), SCORE_WAIT * 1000);
			scoreExit = await audio.exited;
			clearTimeout(late);
			if (audio.signalCode) throw new Error(`scripts/film-audio-render.ts did not finish in ${SCORE_WAIT} s (it was stopped); --no-audio renders the film silent`);
			// Its checks may fail (it exits 1) and still leave the file, which is what is muxed; the summary says so.
			if (!existsSync(wav)) throw new Error(`scripts/film-audio-render.ts exited ${scoreExit} and wrote no ${wav}; --no-audio renders the film silent`);
			// 16-bit stereo at 48 kHz behind a 44-byte header.
			scoreSeconds = ((await stat(wav)).size - 44) / (48000 * 4);
		}
		// Every frame on the film's own grid (frame f is at f / fps seconds), so no chapter rounds on its own.
		const frames: [number, number][] = [];
		for (const c of chapters) {
			const p = plan[c]!;
			const end = c === last ? Math.max(p.end, scoreSeconds) : p.end;
			for (let f = Math.ceil(p.go * fps - 1e-6); f < end * fps - 1e-6; f++) frames.push([c, Math.max(0, f / fps - p.go)]);
		}
		const seconds = frames.length / fps;
		const bt709 = ['-vf', 'scale=out_color_matrix=bt709:out_range=tv,format=yuv420p', '-color_primaries', 'bt709', '-color_trc', 'bt709', '-colorspace', 'bt709', '-color_range', 'tv'];
		const input = ['-y', '-loglevel', 'error', '-f', 'image2pipe', '-framerate', String(fps), '-c:v', 'png', '-i', '-'];
		const mp4Video = join(out, `${name}.video.mp4`);
		const webmVideo = join(out, `${name}.video.webm`);
		const codec = webm === 'av1' ? ['-c:v', 'libsvtav1', '-preset', '6', '-crf', String(webmCrf), '-g', String(Math.round(fps * 4))] : ['-c:v', 'libvpx-vp9', '-crf', String(webmCrf), '-b:v', '0', '-row-mt', '1', '-deadline', 'good', '-cpu-used', '2', '-g', String(Math.round(fps * 4))];
		const encoders = [
			Bun.spawn([ffmpeg!, ...input, ...bt709, '-c:v', 'libx264', '-preset', 'slow', '-crf', String(crf), '-movflags', '+faststart', mp4Video], { stdin: 'pipe', stdout: 'inherit', stderr: 'inherit' }),
			Bun.spawn([ffmpeg!, ...input, ...bt709, ...codec, webmVideo], { stdin: 'pipe', stdout: 'inherit', stderr: 'inherit' }),
		];
		const t0 = performance.now();
		let seekMs = 0;
		let shotMs = 0;
		for (let i = 0; i < frames.length; i++) {
			const [c, s] = frames[i]!;
			const a = performance.now();
			let b = a;
			let png: Buffer;
			try {
				await seek(c, s);
				b = performance.now();
				png = await shot();
			} catch (e) {
				// The encoders end with the frames they have: the two `.video` files are whole videos up to here.
				throw new Error(`frame ${i} of ${frames.length} (chapter ${c}, ${s.toFixed(3)} s) was not drawn; ${mp4Video} and ${webmVideo} hold the ${i} before it: ${e instanceof Error ? e.message.split('\n')[0] : e}`);
			}
			seekMs += b - a;
			shotMs += performance.now() - b;
			for (const e of encoders) {
				e.stdin.write(png);
				await e.stdin.flush();
			}
			if (i % 60 === 59 || i === frames.length - 1) {
				const el = (performance.now() - t0) / 1000;
				console.error(`frame ${i + 1}/${frames.length} (chapter ${c}), ${(el / (i + 1) * 1000).toFixed(0)} ms a frame, ${Math.round((el / (i + 1)) * (frames.length - i - 1))} s left`);
			}
		}
		const renderMs = performance.now() - t0;
		for (const e of encoders) e.stdin.end();
		const codes = await Promise.all(encoders.map((e) => e.exited));
		if (codes.some((c) => c !== 0)) throw new Error(`ffmpeg failed (exit ${codes.join(', ')})`);

		const mp4 = join(out, `${name}.mp4`);
		const webmFile = join(out, `${name}.webm`);
		let sound = noAudio ? 'off (--no-audio)' : !fromStart ? 'off (the chapters do not start at the film\'s first and run in order)' : 'off (scripts/film-audio-render.ts is missing)';
		if (withAudio) {
			{
				const fade = ['-af', `afade=t=out:st=${Math.max(0, seconds - 0.6).toFixed(3)}:d=0.6`, '-t', seconds.toFixed(3)];
				const mux = async (video: string, a: string[], file: string) => {
					const p = Bun.spawn([ffmpeg!, '-y', '-loglevel', 'error', '-i', video, '-i', wav, '-map', '0:v', '-map', '1:a', '-c:v', 'copy', ...fade, ...a, file], { stdout: 'inherit', stderr: 'inherit' });
					if ((await p.exited) !== 0) throw new Error(`ffmpeg could not mux ${file}`);
					await rm(video);
				};
				await mux(mp4Video, ['-c:a', 'aac', '-b:a', '192k', '-movflags', '+faststart'], mp4);
				await mux(webmVideo, ['-c:a', 'libopus', '-b:a', '128k'], webmFile);
				await rm(wav);
				sound = scoreExit === 0 ? 'muxed' : `muxed (film-audio-render.ts exited ${scoreExit}: one of its checks failed)`;
			}
		}
		if (existsSync(mp4Video)) {
			await rename(mp4Video, mp4);
			await rename(webmVideo, webmFile);
		}
		summary.files = { mp4, webm: webmFile };
		if (maxMb !== null) {
			// A file over the ceiling is encoded again from itself at the bitrate that fits, its sound copied.
			const fitted: Record<string, { from: number; kbps: number; stillOver: boolean }> = {};
			const fit = async (file: string, soundKbps: number, video: (kbps: number) => string[][]) => {
				const from = (await stat(file)).size;
				if (from <= maxMb * 1e6) return;
				// 5% for the container and the encoder's aim.
				const kbps = Math.floor((maxMb * 8000 * 0.95) / seconds - (sound.startsWith('muxed') ? soundKbps : 0));
				if (kbps < 100) throw new Error(`--max-mb ${maxMb}: ${seconds.toFixed(1)} s leaves ${kbps} kbit/s for the picture; ask for more, or fewer chapters`);
				const ext = file.slice(file.lastIndexOf('.'));
				const big = file.replace(ext, `.full${ext}`);
				await rename(file, big);
				for (const pass of video(kbps)) {
					const p = Bun.spawn([ffmpeg!, '-y', '-loglevel', 'error', '-i', big, ...pass], { stdout: 'inherit', stderr: 'inherit' });
					if ((await p.exited) !== 0) throw new Error(`ffmpeg could not fit ${file} (the whole one is ${big})`);
				}
				await rm(big);
				fitted[ext.slice(1)] = { from, kbps, stillOver: (await stat(file)).size > maxMb * 1e6 };
			};
			const log = join(out, `${name}.2pass`);
			const x264 = (kbps: number) => ['-c:v', 'libx264', '-preset', 'slow', '-b:v', `${kbps}k`, '-passlogfile', log];
			await fit(mp4, 192, (k) => [
				[...x264(k), '-pass', '1', '-an', '-f', 'null', '/dev/null'],
				[...x264(k), '-pass', '2', '-c:a', 'copy', '-movflags', '+faststart', mp4],
			]);
			for (const f of [`${log}-0.log`, `${log}-0.log.mbtree`]) await rm(f, { force: true });
			await fit(webmFile, 128, (k) => [
				webm === 'av1'
					? ['-c:v', 'libsvtav1', '-preset', '5', '-b:v', `${k}k`, '-svtav1-params', 'rc=1', '-g', String(Math.round(fps * 4)), '-c:a', 'copy', webmFile]
					: ['-c:v', 'libvpx-vp9', '-b:v', `${k}k`, '-row-mt', '1', '-deadline', 'good', '-cpu-used', '2', '-c:a', 'copy', webmFile],
			]);
			summary.fitted = fitted;
		}
		summary.bytes = { mp4: (await stat(mp4)).size, webm: (await stat(webmFile)).size };
		summary.size = `${width}x${height}`;
		summary.fps = fps;
		summary.chapters = chapters;
		summary.frames = frames.length;
		summary.seconds = seconds;
		summary.sound = sound;
		const r = (x: number) => Math.round(x * 10) / 10;
		summary.msPerFrame = { all: r(renderMs / frames.length), draw: r(seekMs / frames.length), screenshot: r(shotMs / frames.length) };
		summary.renderSeconds = Math.round(renderMs / 1000);
	}
} finally {
	await browser.close();
}
summary.errors = errors;
console.log(JSON.stringify(summary, null, 2));

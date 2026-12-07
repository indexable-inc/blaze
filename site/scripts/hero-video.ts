/**
 * bun scripts/hero-video.ts           # regenerate the six homepage hero assets
 * bun scripts/hero-video.ts --verify  # check the four installed videos in place
 *
 * Captures the seamless loop stretch from `scripts/og-video.ts --seams` via `scripts/hero-shot.ts --film`
 * for both wide desktop (1200×674) and portrait phone (400×500), blends the 12-frame wrap, encodes
 * hardware-decoded VP9 `.webm`, H.264 `yuv420p` `+faststart` `.mp4`, and `< 50 KB` WebP posters, and
 * verifies `loopPoint` (`wrap <= 3 × median`) on every video.
 */
import { copyFile, mkdtemp, readdir, rename, rm } from 'node:fs/promises';
import path from 'node:path';
import type { FilmOpts } from '../client/lib/hero/mount';
import type { Seam } from './og-video';

const root = path.join(import.meta.dirname, '..');
const brand = path.join(root, 'static/brand');
const fps = 24;
const frames = 120;
const fade = 12;

const layouts = [
	{
		stem: 'first-fire',
		width: 1200,
		height: 674,
		captureHeight: 675,
		phone: false,
		posterQuality: 32,
		vp9: { crf: 43, qmin: 38, qmax: 46, tiles: 2 },
		h264: {
			crf: 31,
			level: '4.0',
			zones: '0,0,crf=16/119,119,crf=16/1,1,crf=18/118,118,crf=18/2,2,crf=20/117,117,crf=20/3,3,crf=22/116,116,crf=22/4,4,crf=24/115,115,crf=24/5,5,crf=26/114,114,crf=26/6,6,crf=28/113,113,crf=28',
		},
	},
	{
		stem: 'first-fire-phone',
		width: 400,
		height: 500,
		captureHeight: 500,
		phone: true,
		posterQuality: 52,
		vp9: { crf: 41, qmin: 36, qmax: 44, tiles: 1 },
		h264: {
			crf: 28,
			level: '3.1',
			zones: '0,0,crf=18/119,119,crf=18/1,1,crf=20/118,118,crf=20/2,2,crf=22/117,117,crf=22/3,3,crf=24/116,116,crf=24',
		},
	},
] as const;

const extensions = ['webm', 'mp4'] as const;
type Layout = (typeof layouts)[number];

async function run(cmd: string[], timeout: number, env = process.env): Promise<Uint8Array> {
	const child = Bun.spawn(cmd, { cwd: root, env, stdin: 'ignore', stdout: 'pipe', stderr: 'pipe', timeout });
	const [output, error, status] = await Promise.all([
		new Response(child.stdout).arrayBuffer(),
		new Response(child.stderr).text(),
		child.exited,
	]);
	if (status !== 0) throw new Error(`${cmd[0]} failed (${child.signalCode ?? status}): ${error.trim()}`);
	return new Uint8Array(output);
}

const ffmpeg = (args: string[]) => run(['ffmpeg', '-nostdin', '-v', 'error', '-y', ...args], 180_000);
const videoName = (layout: Layout, ext: (typeof extensions)[number]) => `${layout.stem}-hero.${ext}`;

/** Mean absolute luma change at the wrap, compared with the median change inside the decoded loop. */
async function loopPoint(file: string, { width, height }: Layout) {
	const luma = await ffmpeg(['-i', file, '-map', '0:v:0', '-f', 'rawvideo', '-pix_fmt', 'gray', 'pipe:1']);
	const area = width * height;
	if (luma.length !== frames * area) throw new Error(`${file}: expected ${frames} frames of ${width}×${height}`);
	const difference = (a: number, b: number) => {
		let total = 0;
		for (let i = 0; i < area; i++) total += Math.abs(luma[a * area + i]! - luma[b * area + i]!);
		return total / area;
	};
	const steps = Array.from({ length: frames - 1 }, (_, i) => difference(i, i + 1)).sort((a, b) => a - b);
	const median = steps[steps.length >> 1]!;
	const wrap = difference(frames - 1, 0);
	console.log(JSON.stringify({ file: path.basename(file), wrap: Math.round(wrap * 1000) / 1000, median: Math.round(median * 1000) / 1000, ratio: Math.round((wrap / median) * 1000) / 1000 }));
	if (wrap > 3 * median) throw new Error(`${file}: loop wrap exceeds 3× the median frame step`);
}

async function verify(dir: string) {
	for (const layout of layouts) {
		for (const ext of extensions) await loopPoint(path.join(dir, videoName(layout, ext)), layout);
	}
}

async function encode(dir: string, layout: Layout, from: number, env: typeof process.env) {
	const { stem, width, height, captureHeight, phone, posterQuality, vp9, h264 } = layout;
	const spec = path.join(dir, `${stem}.json`);
	const capture = path.join(dir, stem);
	const loop = path.join(dir, `${stem}-loop`);
	await Bun.write(
		spec,
		JSON.stringify({
			width,
			height: captureHeight,
			phone,
			from,
			n: frames + fade,
			fps,
			light: 37.9,
			weather: 'clear',
			fire: true,
		} satisfies FilmOpts),
	);
	await run([process.execPath, 'scripts/hero-shot.ts', '--film', spec, '--frames', capture], 240_000, env);
	if ((await readdir(capture)).length !== frames + fade) throw new Error(`${stem}: expected ${frames + fade} captured frames`);

	// Blend tail frames [frames..frames+fade) into head frames [0..fade) as frames 0..fade-1, then copy frames fade..frames-1.
	await Bun.write(path.join(loop, '.keep'), '');
	await ffmpeg([
		'-start_number', String(frames), '-framerate', String(fps), '-i', path.join(capture, '%05d.png'),
		'-start_number', '0', '-framerate', String(fps), '-i', path.join(capture, '%05d.png'),
		'-filter_complex',
		`[0:v]format=gbrp,trim=start_frame=0:end_frame=${fade},setpts=PTS-STARTPTS[tail];` +
		`[1:v]format=gbrp,trim=start_frame=0:end_frame=${fade},setpts=PTS-STARTPTS[head];` +
		`[tail][head]blend=all_expr='A*(1-(N+0.5)/${fade})+B*((N+0.5)/${fade})'[seam]`,
		'-map', '[seam]', '-frames:v', String(fade), '-start_number', '0', path.join(loop, '%05d.png'),
	]);
	for (let i = fade; i < frames; i++) {
		const name = `${String(i).padStart(5, '0')}.png`;
		await copyFile(path.join(capture, name), path.join(loop, name));
	}

	const cropPrefix = captureHeight === height ? '' : `crop=${width}:${height}:0:0,`;
	const colorVf = `${cropPrefix}scale=out_color_matrix=bt709:out_range=tv:flags=neighbor+accurate_rnd+full_chroma_int,format=yuv420p,setparams=color_primaries=bt709:color_trc=bt709:colorspace=bt709:range=tv`;

	// Poster (< 50 KB) from blended frame 0 so poster matches video frame 0 identically.
	await ffmpeg([
		'-i', path.join(loop, '00000.png'),
		...(captureHeight === height ? [] : ['-vf', `crop=${width}:${height}:0:0`]),
		'-c:v', 'libwebp', '-quality', String(posterQuality), '-compression_level', '6',
		path.join(dir, `${stem}-poster.webp`),
	]);

	// Primary: compact VP9 WebM with tight quantizer band so keyframe 0 matches frame 119 cleanly.
	await ffmpeg([
		'-framerate', String(fps), '-i', path.join(loop, '%05d.png'),
		'-vf', colorVf, '-frames:v', String(frames), '-an',
		'-c:v', 'libvpx-vp9', '-b:v', '0', '-crf', String(vp9.crf), '-qmin', String(vp9.qmin), '-qmax', String(vp9.qmax),
		'-auto-alt-ref', '0', '-row-mt', '1', '-tile-columns', String(vp9.tiles), '-threads', '8', '-cpu-used', '2', '-g', String(frames),
		'-color_primaries', 'bt709', '-color_trc', 'bt709', '-colorspace', 'bt709', '-color_range', 'tv',
		'-map_metadata', '-1', path.join(dir, videoName(layout, 'webm')),
	]);

	// Fallback: universal hardware-decoded H.264 High yuv420p MP4 with faststart and sharp loop-end zones.
	await ffmpeg([
		'-framerate', String(fps), '-i', path.join(loop, '%05d.png'),
		'-vf', colorVf, '-frames:v', String(frames), '-an',
		'-c:v', 'libx264', '-preset', 'veryslow', '-tune', 'animation', '-crf', String(h264.crf),
		'-profile:v', 'high', '-level:v', h264.level, '-g', String(frames), '-threads', '8',
		'-x264-params', `zones=${h264.zones}`,
		'-color_primaries', 'bt709', '-color_trc', 'bt709', '-colorspace', 'bt709', '-color_range', 'tv',
		'-movflags', '+faststart', '-map_metadata', '-1', '-fflags', '+bitexact', '-flags:v', '+bitexact',
		path.join(dir, videoName(layout, 'mp4')),
	]);
}

if (process.argv.includes('--verify')) {
	await verify(brand);
} else {
	const dir = await mkdtemp(path.join(root, '.hero-video-'));
	try {
		const env = { ...process.env, TMPDIR: dir, BLAZE_SITE_HEAVY_ROOT: path.join(dir, 'locks') };
		const ranked = await run([process.execPath, 'scripts/og-video.ts', '--seams'], 60_000, env);
		const { from } = JSON.parse(new TextDecoder().decode(ranked).split('\n')[0]!) as Seam;
		for (const layout of layouts) await encode(dir, layout, from, env);
		await verify(dir);
		for (const layout of layouts) {
			for (const file of [`${layout.stem}-poster.webp`, ...extensions.map((ext) => videoName(layout, ext))]) {
				await rename(path.join(dir, file), path.join(brand, file));
			}
		}
	} finally {
		await rm(dir, { recursive: true, force: true });
	}
}

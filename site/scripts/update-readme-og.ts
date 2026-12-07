/**
 * Regenerates all README visual assets directly from `site/`'s sources of truth:
 *   1. `docs/assets/blaze-og.webp` — optimized animated WebP from `site/static/og.mp4`
 *      using temporal dead-band stabilization + cropped zero-RGB transparent delta patches
 *      encoded with `cwebp -m 6` and muxed with `webpmux` (nearly 2x smaller than the MP4,
 *      ~4x smaller than naive ffmpeg libwebp_anim, and fast VP8 hardware decode).
 *   2. `docs/assets/blaze-scoreboard-{light,dark}.svg` — pixel-faithful CRT scoreboard
 *      generated directly from `site/gen/home.ts` (`SPEED_ROWS` & `SPEED_NOTE`) and
 *      `site/styles/home.css`'s exact casing/CRT palette.
 *   3. `docs/assets/btn-*-{light,dark}.svg` and `docs/assets/status-*-{light,dark}.svg` —
 *      bespoke light/dark bevelled SVG link buttons & status pills matching `ix.dev/blaze`
 *      so `README.md` has zero bare links, zero emojis, and zero third-party badge clutter.
 *
 * Usage:
 *   cd site && bun run og
 */
import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, statSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import path from 'node:path';

const SITE_DIR = path.resolve(import.meta.dir, '..');
const REPO_ROOT = path.resolve(SITE_DIR, '..');
const OUT_DIR = path.join(REPO_ROOT, 'docs/assets');
const OG_MP4 = path.join(SITE_DIR, 'static/og.mp4');
const HOME_TS = path.join(SITE_DIR, 'gen/home.ts');

mkdirSync(OUT_DIR, { recursive: true });

// ---------------------------------------------------------------------------
// 1. Parse SPEED_ROWS & SPEED_NOTE straight from site/gen/home.ts
// ---------------------------------------------------------------------------
type SpeedRow = { label: string; note: string; cargoMs: number; blazeMs: number };

function loadSpeedData(): { rows: SpeedRow[]; note: string } {
	const src = readFileSync(HOME_TS, 'utf8');
	const rowsBlock = src.match(/const SPEED_ROWS:\s*SpeedRow\[\]\s*=\s*\[([\s\S]*?)\];/);
	if (!rowsBlock) throw new Error(`Could not find SPEED_ROWS in ${HOME_TS}`);
	const rows: SpeedRow[] = [];
	const rowRe = /\{\s*label:\s*'([^']+)',\s*note:\s*'([^']+)',\s*cargoMs:\s*([\d_]+),\s*blazeMs:\s*([\d_]+)\s*\}/g;
	for (const m of rowsBlock[1].matchAll(rowRe)) {
		rows.push({
			label: m[1],
			note: m[2],
			cargoMs: Number(m[3].replaceAll('_', '')),
			blazeMs: Number(m[4].replaceAll('_', '')),
		});
	}
	if (rows.length === 0) throw new Error(`Parsed 0 SPEED_ROWS from ${HOME_TS}`);
	const noteMatch = src.match(/const SPEED_NOTE\s*=\s*'([^']+)';/);
	const note = noteMatch
		? noteMatch[1]
		: 'Open-source projects at pinned commits. Linux aarch64, 16 cores, both warm, same linker, median of 5 edits.';
	return { rows, note };
}

function fmtCargo(ms: number): string {
	return `${(ms / 1000).toFixed(ms >= 10_000 ? 1 : 2)} s`;
}

function fmtRatio(cargoMs: number, blazeMs: number): string {
	const r = cargoMs / blazeMs;
	return r >= 10 ? `${Math.round(r)}×` : `${r.toFixed(1)}×`;
}

function esc(s: string): string {
	return s.replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;').replaceAll('"', '&quot;');
}

// ---------------------------------------------------------------------------
// 2. Locate libwebp tools (cwebp + webpmux) via PATH or sibling of magick/ffmpeg
// ---------------------------------------------------------------------------
function resolveLibwebpBin(tool: 'cwebp' | 'webpmux'): string | null {
	const which = spawnSync('which', [tool], { encoding: 'utf8' });
	if (which.status === 0 && which.stdout.trim()) return which.stdout.trim();
	for (const host of ['magick', 'ffmpeg']) {
		const hostPath = spawnSync('which', [host], { encoding: 'utf8' }).stdout.trim();
		if (!hostPath) continue;
		const probe = process.platform === 'darwin' ? ['otool', ['-L', hostPath]] : ['ldd', [hostPath]];
		const out = spawnSync(probe[0] as string, probe[1] as string[], { encoding: 'utf8' }).stdout;
		const m = out.match(/(\/[^\s]+libwebp(?:\.\d+)*\.(?:dylib|so(?:\.\d+)*))/);
		if (m) {
			const candidate = path.resolve(path.dirname(m[1]), '..', 'bin', tool);
			if (existsSync(candidate)) return candidate;
		}
	}
	return null;
}

// ---------------------------------------------------------------------------
// 3. Encode optimized animated WebP (docs/assets/blaze-og.webp)
// ---------------------------------------------------------------------------
function buildAnimatedOgWebp(): { width: number; height: number; fps: number; frames: number; bytes: number; encoder: string } {
	const width = 900;
	const height = 472;
	const fps = 10;
	const thresh = 16; // suppresses H.264 ±1..3 shimmer while keeping crisp moving pixel-art edges
	const outPath = path.join(OUT_DIR, 'blaze-og.webp');

	const cwebp = resolveLibwebpBin('cwebp');
	const webpmux = resolveLibwebpBin('webpmux');

	if (!cwebp || !webpmux) {
		const res = spawnSync(
			'ffmpeg',
			[
				'-nostdin',
				'-y',
				'-v',
				'error',
				'-i',
				OG_MP4,
				'-vf',
				`fps=${fps},scale=${width}:${height}:flags=lanczos`,
				'-c:v',
				'libwebp_anim',
				'-loop',
				'0',
				'-compression_level',
				'4',
				'-quality',
				'72',
				'-preset',
				'picture',
				'-an',
				outPath,
			],
			{ encoding: 'utf8' },
		);
		if (res.status !== 0) throw new Error(`ffmpeg failed: ${res.stderr}`);
		return { width, height, fps, frames: 0, bytes: statSync(outPath).size, encoder: 'ffmpeg/libwebp_anim' };
	}

	const rawRes = spawnSync(
		'ffmpeg',
		[
			'-nostdin',
			'-v',
			'error',
			'-i',
			OG_MP4,
			'-vf',
			`fps=${fps},scale=${width}:${height}:flags=lanczos`,
			'-f',
			'rawvideo',
			'-pix_fmt',
			'rgb24',
			'pipe:1',
		],
		{ maxBuffer: 256 * 1024 * 1024 },
	);
	if (rawRes.status !== 0) throw new Error(`ffmpeg raw extract failed: ${rawRes.stderr?.toString()}`);
	const raw = rawRes.stdout as Buffer;
	const frameBytes = width * height * 3;
	const nFrames = Math.floor(raw.length / frameBytes);
	if (nFrames < 2) throw new Error(`Expected >=2 frames from ${OG_MP4}, got ${nFrames}`);

	const workDir = mkdtempSync(path.join(tmpdir(), 'blaze-og-webp-'));
	try {
		const writePng = (filePath: string, buf: Buffer, w: number, h: number, pixFmt: 'rgb24' | 'rgba') => {
			const r = spawnSync(
				'ffmpeg',
				['-nostdin', '-y', '-v', 'error', '-f', 'rawvideo', '-pix_fmt', pixFmt, '-s', `${w}x${h}`, '-i', 'pipe:0', filePath],
				{ input: buf },
			);
			if (r.status !== 0) throw new Error(`ffmpeg png write failed: ${r.stderr?.toString()}`);
		};

		const prev = Buffer.from(raw.subarray(0, frameBytes));
		const delay = Math.round(1000 / fps);
		const muxArgs: string[] = [];

		// Frame 0: full crisp keyframe (opaque)
		const f0Png = path.join(workDir, 'f0000.png');
		const f0Webp = path.join(workDir, 'f0000.webp');
		writePng(f0Png, prev, width, height, 'rgb24');
		const r0 = spawnSync(cwebp, ['-quiet', '-q', '82', '-m', '6', f0Png, '-o', f0Webp], { encoding: 'utf8' });
		if (r0.status !== 0) throw new Error(`cwebp frame 0 failed: ${r0.stderr}`);
		muxArgs.push('-frame', f0Webp, `+${delay}+0+0+0+b`);

		let emitted = 1;
		for (let f = 1; f < nFrames; f++) {
			const off = f * frameBytes;
			let minX = width;
			let minY = height;
			let maxX = -1;
			let maxY = -1;
			for (let y = 0; y < height; y++) {
				for (let x = 0; x < width; x++) {
					const idx = (y * width + x) * 3;
					if (
						Math.abs(raw[off + idx] - prev[idx]) > thresh ||
						Math.abs(raw[off + idx + 1] - prev[idx + 1]) > thresh ||
						Math.abs(raw[off + idx + 2] - prev[idx + 2]) > thresh
					) {
						if (x < minX) minX = x;
						if (y < minY) minY = y;
						if (x > maxX) maxX = x;
						if (y > maxY) maxY = y;
					}
				}
			}
			if (maxX < minX) continue;
			// WebP ANMF frame offsets must be even
			minX &= ~1;
			minY &= ~1;
			const bw = maxX - minX + 1;
			const bh = maxY - minY + 1;
			// Zero-initialized RGBA => unchanged pixels are literal (0,0,0,0) so VP8 skips empty macroblocks
			const patch = Buffer.alloc(bw * bh * 4);
			for (let y = 0; y < bh; y++) {
				for (let x = 0; x < bw; x++) {
					const srcIdx = ((minY + y) * width + (minX + x)) * 3;
					if (
						Math.abs(raw[off + srcIdx] - prev[srcIdx]) > thresh ||
						Math.abs(raw[off + srcIdx + 1] - prev[srcIdx + 1]) > thresh ||
						Math.abs(raw[off + srcIdx + 2] - prev[srcIdx + 2]) > thresh
					) {
						const dstIdx = (y * bw + x) * 4;
						patch[dstIdx] = raw[off + srcIdx];
						patch[dstIdx + 1] = raw[off + srcIdx + 1];
						patch[dstIdx + 2] = raw[off + srcIdx + 2];
						patch[dstIdx + 3] = 255;
						prev[srcIdx] = raw[off + srcIdx];
						prev[srcIdx + 1] = raw[off + srcIdx + 1];
						prev[srcIdx + 2] = raw[off + srcIdx + 2];
					}
				}
			}
			const pngPath = path.join(workDir, `f${String(f).padStart(4, '0')}.png`);
			const webpPath = path.join(workDir, `f${String(f).padStart(4, '0')}.webp`);
			writePng(pngPath, patch, bw, bh, 'rgba');
			const rc = spawnSync(cwebp, ['-quiet', '-q', '66', '-alpha_q', '100', '-m', '6', pngPath, '-o', webpPath], {
				encoding: 'utf8',
			});
			if (rc.status !== 0) throw new Error(`cwebp frame ${f} failed: ${rc.stderr}`);
			muxArgs.push('-frame', webpPath, `+${delay}+${minX}+${minY}+0+b`);
			emitted++;
		}

		const rm = spawnSync(webpmux, [...muxArgs, '-loop', '0', '-bgcolor', '18,23,19,255', '-o', outPath], {
			encoding: 'utf8',
		});
		if (rm.status !== 0) throw new Error(`webpmux failed: ${rm.stderr}`);
		return { width, height, fps, frames: emitted, bytes: statSync(outPath).size, encoder: 'cwebp+webpmux (zero-RGB delta)' };
	} finally {
		rmSync(workDir, { recursive: true, force: true });
	}
}

// ---------------------------------------------------------------------------
// 4. Website-derived CRT Scoreboard SVG (light & dark outer typography,
//    authentic `.machine` vintage CRT bezel matching site/styles/home.css)
// ---------------------------------------------------------------------------
const SANS = `-apple-system, BlinkMacSystemFont, 'Segoe UI', Helvetica, Arial, sans-serif`;
const MONO = `ui-monospace, SFMono-Regular, 'SF Mono', Menlo, Consolas, monospace`;

function buildScoreboardSvg(mode: 'light' | 'dark', rows: SpeedRow[], note: string): string {
	const isDark = mode === 'dark';
	// Outer page tokens from site/styles/home.css (transparent canvas so GitHub themes blend seamlessly)
	const chipBg = isDark ? '#252f23' : '#20241f';
	const chipInk = '#ebe6d5';
	const claimFire = isDark ? '#f06030' : '#c03616';
	const claimTo = isDark ? '#8e9688' : '#595f55';
	const claimInk = isDark ? '#f3eedd' : '#20241f';
	const ledeInk = isDark ? '#b5b9ad' : '#444a42';

	// CRT machine tokens (same vintage dark screen in cream bezel in both themes, per home.css)
	const crtBg = '#141915';
	const bezel = '#e3dbc6';
	const night = '#121713';
	const crtInk = '#ebe6d5';
	const crtDim = '#98a391';
	const crtFire = '#ff9d5c';
	const flame = '#f6c55a';
	const slatePale = '#9db4cc';
	const cargoTop = '#7189a3';
	const cargoShade = '#55697f';
	const blazeTop = '#ec5a2c';
	const blazeShade = '#c4381a';
	const dashCol = '#4b554a';

	const ratios = rows.map((r) => Math.round(r.cargoMs / r.blazeMs));
	const minRatio = Math.min(...ratios);
	const maxRatio = Math.max(...ratios);
	const maxMs = Math.max(...rows.map((r) => r.cargoMs));

	const boardX = 12;
	const boardY = 122;
	const boardW = 936;
	const rowH = 54;
	const rowsStartY = boardY + 90;
	const runStripY = rowsStartY + rows.length * rowH + 4;
	const noteY = runStripY + 62;
	const boardH = noteY + 42 - boardY;
	const totalH = boardY + boardH + 14;

	const trackX = 216;
	const trackW = 420;

	// Highlight the fastest multiple row (helix 83x) subtly, just like the site's active row
	const activeLabel = 'helix';

	const rowsSvg = rows
		.map((r, i) => {
			const y = rowsStartY + i * rowH;
			const isActive = r.label === activeLabel;
			const cargoW = Math.max(4, (r.cargoMs / maxMs) * trackW);
			const blazeW = Math.max(3, (r.blazeMs / maxMs) * trackW);

			return `
  <g>
    ${isActive ? `<rect x="${boardX + 10}" y="${y}" width="${boardW - 20}" height="${rowH}" fill="#f6c55a" fill-opacity="0.11"/>` : ''}
    <line x1="${boardX + 10}" y1="${y}" x2="${boardX + boardW - 10}" y2="${y}" stroke="#ebe6d5" stroke-opacity="0.12" stroke-width="1"/>
    ${isActive ? `<polygon points="${boardX + 26},${y + 21} ${boardX + 34},${y + 27} ${boardX + 26},${y + 33}" fill="${flame}"/>` : ''}

    <text x="${boardX + 46}" y="${y + 24}" class="sans" font-size="15.5" font-weight="600" fill="${crtInk}">${esc(r.label)}</text>
    <text x="${boardX + 46}" y="${y + 42}" class="sans" font-size="12" fill="${crtDim}">${esc(r.note)}</text>

    <!-- Cargo bar trough + two-tone pixel bar -->
    <rect x="${trackX}" y="${y + 15}" width="${trackW}" height="10" fill="#ebe6d5" fill-opacity="0.07"/>
    <rect x="${trackX}" y="${y + 15}" width="${cargoW.toFixed(1)}" height="7" fill="${cargoTop}"/>
    <rect x="${trackX}" y="${y + 22}" width="${cargoW.toFixed(1)}" height="3" fill="${cargoShade}"/>

    <!-- Blaze bar trough + two-tone pixel bar -->
    <rect x="${trackX}" y="${y + 30}" width="${trackW}" height="10" fill="#ebe6d5" fill-opacity="0.07"/>
    <rect x="${trackX}" y="${y + 30}" width="${blazeW.toFixed(1)}" height="7" fill="${blazeTop}"/>
    <rect x="${trackX}" y="${y + 37}" width="${blazeW.toFixed(1)}" height="3" fill="${blazeShade}"/>

    <!-- Cargo duration -->
    <text x="716" y="${y + 32}" text-anchor="end" class="mono" font-size="13.5" fill="${slatePale}">${esc(fmtCargo(r.cargoMs))}</text>

    <!-- Blaze duration (hero CRT figure) -->
    <text x="842" y="${y + 34}" text-anchor="end" class="mono" font-size="22" font-weight="700" fill="${crtFire}">${r.blazeMs} ms</text>

    <!-- Multiple -->
    <text x="922" y="${y + 33}" text-anchor="end" class="mono" font-size="17" font-weight="700" fill="${flame}">${esc(fmtRatio(r.cargoMs, r.blazeMs))}</text>
  </g>`;
		})
		.join('');

	return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 ${totalH}" width="960" height="${totalH}" role="img" aria-label="blaze rebuild times: ${minRatio}x to ${maxRatio}x faster than cargo">
  <title>${minRatio}× to ${maxRatio}× faster rebuilds than cargo</title>
  <defs>
    <style>
      .sans { font-family: ${SANS}; }
      .mono { font-family: ${MONO}; }
    </style>
    <pattern id="crt-scan" width="4" height="3" patternUnits="userSpaceOnUse">
      <rect width="4" height="1" fill="#ffffff" fill-opacity="0.032"/>
    </pattern>
  </defs>

  <!-- Eyebrow tag -->
  <rect x="12" y="10" width="76" height="22" fill="${chipBg}"/>
  <text x="50" y="25" text-anchor="middle" class="mono" font-size="11" font-weight="700" fill="${chipInk}" letter-spacing="1">INSTANT</text>

  <!-- Big website-matched claim -->
  <text x="12" y="80" class="mono" font-size="44" font-weight="800" fill="${claimFire}" letter-spacing="-1.5">${minRatio}× <tspan font-size="26" font-weight="500" fill="${claimTo}" letter-spacing="0">to</tspan> ${maxRatio}×</text>
  <text x="272" y="78" class="sans" font-size="31" font-weight="800" fill="${claimInk}" letter-spacing="-0.8">faster rebuilds than cargo.</text>
  <text x="12" y="106" class="sans" font-size="14.5" fill="${ledeInk}">The same one-function edit in six open-source projects.</text>

  <!-- Hard pixel drop shadow behind CRT bezel -->
  <rect x="${boardX + 5}" y="${boardY + 5}" width="${boardW}" height="${boardH}" fill="#040605" fill-opacity="${isDark ? '0.55' : '0.22'}"/>

  <!-- Outer night border + cream vintage bezel + inner night border + CRT screen -->
  <rect x="${boardX}" y="${boardY}" width="${boardW}" height="${boardH}" fill="${night}"/>
  <rect x="${boardX + 3}" y="${boardY + 3}" width="${boardW - 6}" height="${boardH - 6}" fill="${bezel}"/>
  <rect x="${boardX + 8}" y="${boardY + 8}" width="${boardW - 16}" height="${boardH - 16}" fill="${night}"/>
  <rect x="${boardX + 10}" y="${boardY + 10}" width="${boardW - 20}" height="${boardH - 20}" fill="${crtBg}"/>
  <rect x="${boardX + 10}" y="${boardY + 10}" width="${boardW - 20}" height="${boardH - 20}" fill="url(#crt-scan)"/>

  <!-- Board top bar -->
  <text x="${boardX + 28}" y="${boardY + 38}" class="mono" font-size="11.5" font-weight="600" fill="${crtDim}" letter-spacing="1.2"># REBUILD AFTER ONE EDIT</text>

  <!-- Legend -->
  <rect x="780" y="${boardY + 28}" width="10" height="10" fill="${cargoTop}" stroke="${crtInk}" stroke-width="0.8"/>
  <text x="796" y="${boardY + 37}" class="mono" font-size="11" fill="${crtDim}" letter-spacing="0.8">CARGO</text>
  <rect x="858" y="${boardY + 28}" width="10" height="10" fill="${blazeTop}" stroke="${crtInk}" stroke-width="0.8"/>
  <text x="874" y="${boardY + 37}" class="mono" font-size="11" fill="${crtDim}" letter-spacing="0.8">BLAZE</text>

  <!-- Dashed divider -->
  <line x1="${boardX + 10}" y1="${boardY + 52}" x2="${boardX + boardW - 10}" y2="${boardY + 52}" stroke="${dashCol}" stroke-width="2" stroke-dasharray="6 6"/>

  <!-- Column headers -->
  <text x="${boardX + 46}" y="${boardY + 76}" class="mono" font-size="10.5" fill="${crtDim}" letter-spacing="1">PROJECT</text>
  <text x="${trackX}" y="${boardY + 76}" class="mono" font-size="10.5" fill="${crtDim}" letter-spacing="1">ONE SCALE: THE TRACK IS ${esc(fmtCargo(maxMs)).toUpperCase()}</text>
  <text x="716" y="${boardY + 76}" text-anchor="end" class="mono" font-size="10.5" fill="${crtDim}" letter-spacing="1">CARGO</text>
  <text x="842" y="${boardY + 76}" text-anchor="end" class="mono" font-size="10.5" fill="${crtDim}" letter-spacing="1">BLAZE</text>
  <text x="922" y="${boardY + 76}" text-anchor="end" class="mono" font-size="10.5" fill="${crtDim}" letter-spacing="1">FASTER</text>

  <!-- Measured rows -->
  ${rowsSvg}

  <!-- Dashed divider above RUN IT strip -->
  <line x1="${boardX + 10}" y1="${runStripY}" x2="${boardX + boardW - 10}" y2="${runStripY}" stroke="${dashCol}" stroke-width="2" stroke-dasharray="6 6"/>

  <!-- Bevelled gold RUN IT button (links straight to interactive replay on ix.dev/blaze) -->
  <g transform="translate(${boardX + 28}, ${runStripY + 11})">
    <rect x="0" y="0" width="112" height="38" fill="${flame}"/>
    <rect x="0" y="0" width="112" height="3" fill="#fde49a"/>
    <rect x="0" y="0" width="3" height="38" fill="#fde49a"/>
    <rect x="0" y="35" width="112" height="3" fill="#d99b2b"/>
    <rect x="109" y="0" width="3" height="38" fill="#d99b2b"/>
    <polygon points="18,13 26,19 18,25" fill="#20241f"/>
    <text x="35" y="23" class="mono" font-size="11.5" font-weight="800" fill="#20241f" letter-spacing="1">RUN IT</text>
  </g>
  <text x="${boardX + 156}" y="${runStripY + 34}" class="sans" font-size="13" fill="${crtDim}">Click to replay every rebuild live at measured durations on ix.dev/blaze &#8599;</text>

  <!-- Dashed divider above methodology note -->
  <line x1="${boardX + 10}" y1="${noteY}" x2="${boardX + boardW - 10}" y2="${noteY}" stroke="${dashCol}" stroke-width="2" stroke-dasharray="6 6"/>
  <text x="${boardX + 28}" y="${noteY + 25}" class="sans" font-size="12" fill="${crtDim}">${esc(note)}</text>
</svg>
`;
}

// ---------------------------------------------------------------------------
// 5. Bespoke Bevelled SVG Buttons & Status Pills (zero bare links!)
// ---------------------------------------------------------------------------
type BtnSpec = {
	id: string;
	label: string;
	width: number;
	height: number;
	variant: 'fire' | 'discord' | 'neutral';
	icon?: 'arrow' | 'discord' | 'doc' | 'x' | 'yc' | 'indexable';
};

const BUTTONS: BtnSpec[] = [
	{ id: 'btn-site', label: 'IX.DEV/BLAZE', width: 176, height: 40, variant: 'fire', icon: 'arrow' },
	{ id: 'btn-discord', label: 'JOIN DISCORD', width: 176, height: 40, variant: 'discord', icon: 'discord' },
	{ id: 'btn-paper', label: 'PAPER (PDF)', width: 124, height: 32, variant: 'neutral', icon: 'doc' },
	{ id: 'btn-x', label: '@ANDREWGAZELKA', width: 158, height: 32, variant: 'neutral', icon: 'x' },
	{ id: 'btn-yc', label: 'BACKED BY Y COMBINATOR', width: 214, height: 32, variant: 'neutral', icon: 'yc' },
	{ id: 'btn-indexable', label: 'MADE BY INDEXABLE', width: 178, height: 30, variant: 'neutral', icon: 'indexable' },
];

function iconSvg(icon: BtnSpec['icon'], x: number, y: number, color: string): string {
	switch (icon) {
		case 'discord':
			return `<g transform="translate(${x}, ${y}) scale(0.72)" fill="${color}"><path d="M20.3 4.4A19.8 19.8 0 0 0 15.4 2.9a13.7 13.7 0 0 0-.6 1.3 18.3 18.3 0 0 0-5.5 0c-.2-.5-.4-.9-.6-1.3a19.7 19.7 0 0 0-4.9 1.5C.7 9.1-.1 13.7.3 18.2a19.9 19.9 0 0 0 6 3c.5-.7.9-1.4 1.3-2.1-.7-.3-1.4-.6-2-1 .2-.1.3-.3.5-.4 3.9 1.8 8.2 1.8 12.1 0 .2.1.3.3.5.4-.6.4-1.3.7-2 1 .4.8.8 1.5 1.3 2.1a19.8 19.8 0 0 0 6-3c.5-5.2-.8-9.8-3.7-13.8ZM8.1 15.4c-1.2 0-2.1-1.1-2.1-2.4s.9-2.4 2.1-2.4 2.2 1.1 2.1 2.4c0 1.3-.9 2.4-2.1 2.4Zm7.8 0c-1.2 0-2.1-1.1-2.1-2.4s.9-2.4 2.1-2.4 2.2 1.1 2.1 2.4c0 1.3-.9 2.4-2.1 2.4Z"/></g>`;
		case 'x':
			return `<g transform="translate(${x}, ${y}) scale(0.56)" fill="${color}"><path d="M18.244 2.25h3.308l-7.227 8.26 8.502 11.24H16.17l-5.214-6.817L4.99 21.75H1.68l7.73-8.835L1.254 2.25H8.08l4.713 6.231zm-1.161 17.52h1.833L7.084 4.126H5.117z"/></g>`;
		case 'doc':
			return `<g transform="translate(${x}, ${y})" fill="none" stroke="${color}" stroke-width="1.4"><rect x="1" y="0.5" width="9" height="11"/><line x1="3" y1="4" x2="8" y2="4"/><line x1="3" y1="7" x2="8" y2="7"/></g>`;
		case 'yc':
			return `<g transform="translate(${x}, ${y}) scale(0.0625)"><rect fill="#FB651E" x="0" y="0" width="256" height="256"/><path d="M119.37 144.75L75.43 62.43h20.08l25.85 52.09c.4.93.86 1.89 1.39 2.88.53 1 1 2.02 1.39 3.08.27.4.46.76.6 1.09.13.33.27.63.4.9.66 1.33 1.26 2.62 1.79 3.88.53 1.26.99 2.42 1.39 3.48 1.06-2.25 2.22-4.67 3.48-7.26 1.26-2.58 2.55-5.27 3.88-8.05l26.25-52.09h18.69l-44.34 83.31v53.09h-16.9v-54.08Z" fill="#FFFFFF"/></g>`;
		case 'indexable':
			return `<g transform="translate(${x}, ${y}) scale(0.65)" fill="${color}"><path d="M12 2L2 7l10 5 10-5-10-5zM2 17l10 5 10-5M2 12l10 5 10-5"/></g>`;
		default:
			return '';
	}
}

function buildButtonSvg(b: BtnSpec, mode: 'light' | 'dark'): string {
	const isDark = mode === 'dark';
	let bg: string;
	let hi: string;
	let sh: string;
	let border: string;
	let ink: string;

	if (b.variant === 'fire') {
		bg = '#d6401c';
		hi = '#f27850';
		sh = '#9e280d';
		border = isDark ? '#0b0f0c' : '#20241f';
		ink = '#fff8ea';
	} else if (b.variant === 'discord') {
		bg = '#5865f2';
		hi = '#7d88f8';
		sh = '#3c45a5';
		border = isDark ? '#0b0f0c' : '#20241f';
		ink = '#ffffff';
	} else {
		bg = isDark ? '#1e251d' : '#f0ebdd';
		hi = isDark ? '#2d372b' : '#fffdf6';
		sh = isDark ? '#101510' : '#c5baa0';
		border = isDark ? '#4b554a' : '#20241f';
		ink = isDark ? '#ebe6d5' : '#20241f';
	}

	const fs = b.height >= 40 ? 12.5 : b.height >= 32 ? 11 : 10.5;
	const cy = Math.round(b.height / 2) + Math.round(fs * 0.35);

	let inner = '';
	if (b.icon === 'arrow') {
		inner = `<text x="${b.width / 2}" y="${cy}" text-anchor="middle" class="mono" font-size="${fs}" font-weight="800" fill="${ink}" letter-spacing="0.9">${esc(b.label)} &#8599;</text>`;
	} else if (b.icon === 'discord') {
		inner = `${iconSvg('discord', 22, 11, ink)}<text x="103" y="${cy}" text-anchor="middle" class="mono" font-size="${fs}" font-weight="800" fill="${ink}" letter-spacing="0.9">${esc(b.label)}</text>`;
	} else if (b.icon === 'doc') {
		inner = `${iconSvg('doc', 14, 10, ink)}<text x="72" y="${cy}" text-anchor="middle" class="mono" font-size="${fs}" font-weight="700" fill="${ink}" letter-spacing="0.7">${esc(b.label)}</text>`;
	} else if (b.icon === 'x') {
		inner = `${iconSvg('x', 13, 9, ink)}<text x="89" y="${cy}" text-anchor="middle" class="mono" font-size="${fs}" font-weight="700" fill="${ink}" letter-spacing="0.5">${esc(b.label)}</text>`;
	} else if (b.icon === 'yc') {
		inner = `${iconSvg('yc', 11, 8, ink)}<text x="118" y="${cy}" text-anchor="middle" class="mono" font-size="${fs}" font-weight="700" fill="${ink}" letter-spacing="0.5">${esc(b.label)}</text>`;
	} else if (b.icon === 'indexable') {
		inner = `${iconSvg('indexable', 12, 7.5, ink)}<text x="100" y="${cy}" text-anchor="middle" class="mono" font-size="${fs}" font-weight="700" fill="${ink}" letter-spacing="0.6">${esc(b.label)}</text>`;
	} else {
		inner = `<text x="${b.width / 2}" y="${cy}" text-anchor="middle" class="mono" font-size="${fs}" font-weight="700" fill="${ink}" letter-spacing="0.8">${esc(b.label)}</text>`;
	}

	return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${b.width} ${b.height}" width="${b.width}" height="${b.height}" role="img" aria-label="${esc(b.label)}">
  <title>${esc(b.label)}</title>
  <defs><style>.mono { font-family: ${MONO}; }</style></defs>
  <rect x="0" y="0" width="${b.width}" height="${b.height}" fill="${border}"/>
  <rect x="2" y="2" width="${b.width - 4}" height="${b.height - 4}" fill="${bg}"/>
  <rect x="2" y="2" width="${b.width - 4}" height="2" fill="${hi}"/>
  <rect x="2" y="2" width="2" height="${b.height - 4}" fill="${hi}"/>
  <rect x="2" y="${b.height - 4}" width="${b.width - 4}" height="2" fill="${sh}"/>
  <rect x="${b.width - 4}" y="2" width="2" height="${b.height - 4}" fill="${sh}"/>
  ${inner}
</svg>
`;
}

type StatusSpec = { id: string; label: string; width: number; dotLight: string; dotDark: string };
const STATUSES: StatusSpec[] = [
	{ id: 'status-tier1', label: 'TIER 1 · SUPPORTED', width: 146, dotLight: '#3b7a3e', dotDark: '#6cc668' },
	{ id: 'status-supported', label: 'SUPPORTED', width: 92, dotLight: '#4d5d70', dotDark: '#9db4cc' },
	{ id: 'status-experimental', label: 'EXPERIMENTAL', width: 112, dotLight: '#b87a14', dotDark: '#f6c55a' },
];

function buildStatusSvg(s: StatusSpec, mode: 'light' | 'dark'): string {
	const isDark = mode === 'dark';
	const bg = isDark ? '#1a201a' : '#f4f0e4';
	const border = isDark ? '#3a443a' : '#c5baa0';
	const ink = isDark ? '#ebe6d5' : '#20241f';
	const dot = isDark ? s.dotDark : s.dotLight;
	return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${s.width} 22" width="${s.width}" height="22" role="img" aria-label="${esc(s.label)}">
  <title>${esc(s.label)}</title>
  <defs><style>.mono { font-family: ${MONO}; }</style></defs>
  <rect x="0.5" y="0.5" width="${s.width - 1}" height="21" fill="${bg}" stroke="${border}" stroke-width="1"/>
  <rect x="8" y="8" width="6" height="6" fill="${dot}"/>
  <text x="20" y="14.5" class="mono" font-size="10" font-weight="700" fill="${ink}" letter-spacing="0.6">${esc(s.label)}</text>
</svg>
`;
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------
const skipWebp = process.argv.includes('--svg-only');
if (!skipWebp) {
	const og = buildAnimatedOgWebp();
	console.log(
		`blaze-og.webp: ${og.width}x${og.height} @ ${og.fps}fps (${og.frames} frames) -> ${(og.bytes / 1024).toFixed(1)} KB [${og.encoder}]`,
	);
}

const { rows, note } = loadSpeedData();
for (const mode of ['light', 'dark'] as const) {
	writeFileSync(path.join(OUT_DIR, `blaze-scoreboard-${mode}.svg`), buildScoreboardSvg(mode, rows, note));
	for (const b of BUTTONS) {
		writeFileSync(path.join(OUT_DIR, `${b.id}-${mode}.svg`), buildButtonSvg(b, mode));
	}
	for (const s of STATUSES) {
		writeFileSync(path.join(OUT_DIR, `${s.id}-${mode}.svg`), buildStatusSvg(s, mode));
	}
}
console.log(`Generated scoreboard + ${BUTTONS.length} buttons + ${STATUSES.length} status pills (light & dark) in docs/assets/`);

/**
 * The blaze mark, its one source: the woodblock flame and the Jersey 10 wordmark as pixel grids, the band and sway
 * rules that colour and animate the flame (the hero scene's own: client/lib/hero/shaders.wgsl.ts `cardShade` and
 * `fireBox`), the palette, and the writers for every logo, icon and README header blaze ships.
 *
 *   bun scripts/brand.ts            # writes every file below            (bun run brand)
 *   bun scripts/brand.ts --check    # fails, naming them, if any differs (bun run brand:check, site.yaml)
 *
 * The flame: a fat drop whose great tongue hooks right and side tongues hook out, in flat bands cut inward from its
 * edge and pulled down to its root (hottest at the foot), one ring of ink round it. The 16-grid favicon flame is drawn
 * by hand (a favicon is redrawn, not shrunk); the 32-grid one is a silhouette coloured by the band rule and licked by
 * the sway (its frames are the README's animation). The word is "blaze" in Jersey 10, the hero headline's face, at its
 * own 10-pixel grid, ringed in ink with the title's hard drop on dark. Everything is whole art pixels: scale by integers.
 */
import { deflateSync } from 'node:zlib';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import path from 'node:path';

const ROOT = path.resolve(import.meta.dir, '../..');

// ---------- palette (the hero scene's: styles/home.css and the shader's constants) ----------
type Rgb = readonly [number, number, number];
const PALETTE = {
	night: [0x12, 0x17, 0x13], // --night
	shade: [0x0b, 0x10, 0x0e], // --title-shade: the hard drop on dark
	ink: [0x1d, 0x1a, 0x16], // the shader's card ink round a flame
	parchment: [0xfb, 0xf6, 0xe6], // --title-ink at rest: letters on dark
	inkLight: [0x20, 0x24, 0x1f], // --ink (light): letters on a light page
	shadeLight: [0xc5, 0xba, 0xa0], // --shade (light): the drop on a light page
	fire: [0xd6, 0x40, 0x1c], // FIRE_RED, --fire
	ember: [0xee, 0x7a, 0x2b], // FIRE_ORANGE, --ember
	flame: [0xf6, 0xc5, 0x5a], // FIRE_YELLOW, --flame
	heart: [0xff, 0xf6, 0xd8], // FIRE_WHITE
	glow: [0x19, 0x1b, 0x14], // the app tile's dithered glow, faint
	glowHot: [0x27, 0x1e, 0x15], // and hot
} as const satisfies Record<string, Rgb>;

/** What a cell is; its colour is its theme's. Index order is a GIF's palette order (0, clear, is transparent). */
const PX = ['clear', 'ink', 'drop', 'fire', 'ember', 'flame', 'heart', 'letter', 'night', 'glow', 'glowHot'] as const;
type Px = (typeof PX)[number];
type Theme = 'dark' | 'light';

function rgb(theme: Theme, px: Px): Rgb | null {
	const dark = theme === 'dark';
	switch (px) {
		case 'clear':
			return null;
		case 'drop':
			return dark ? PALETTE.shade : PALETTE.shadeLight;
		case 'letter':
			return dark ? PALETTE.parchment : PALETTE.inkLight;
		default:
			return PALETTE[px];
	}
}

// ---------- the canvas: a grid of cells, and what the hero title does to its letters ----------
class Canvas {
	readonly cells: Px[];
	constructor(
		readonly w: number,
		readonly h: number,
	) {
		this.cells = new Array<Px>(w * h).fill('clear');
	}
	static rows(rows: readonly string[], key: (ch: string) => Px): Canvas {
		const c = new Canvas(Math.max(...rows.map((r) => r.length)), rows.length);
		rows.forEach((row, y) => [...row].forEach((ch, x) => c.set(x, y, key(ch))));
		return c;
	}
	at(x: number, y: number): Px {
		return x < 0 || y < 0 || x >= this.w || y >= this.h ? 'clear' : this.cells[y * this.w + x]!;
	}
	set(x: number, y: number, px: Px) {
		if (x >= 0 && y >= 0 && x < this.w && y < this.h) this.cells[y * this.w + x] = px;
	}
	rowDrawn(y: number): boolean {
		for (let x = 0; x < this.w; x++) if (this.at(x, y) !== 'clear') return true;
		return false;
	}
	/** `top` laid over this at (x, y): its clear cells let this through. */
	over(top: Canvas, x: number, y: number): this {
		for (let ty = 0; ty < top.h; ty++) for (let tx = 0; tx < top.w; tx++) if (top.at(tx, ty) !== 'clear') this.set(x + tx, y + ty, top.at(tx, ty));
		return this;
	}
	grown(t: number, r: number, b: number, l: number): Canvas {
		return new Canvas(this.w + l + r, this.h + t + b).over(this, l, t);
	}
	cropped(x: number, y: number, w: number, h: number): Canvas {
		const c = new Canvas(w, h);
		for (let cy = 0; cy < h; cy++) for (let cx = 0; cx < w; cx++) c.set(cx, cy, this.at(x + cx, y + cy));
		return c;
	}
	/** A ring of `ring` one cell wide beside (not at the corners of) everything drawn: the title's ring. */
	ringed(ring: Px): Canvas {
		const src = this.grown(1, 1, 1, 1);
		const c = this.grown(1, 1, 1, 1);
		for (let y = 0; y < src.h; y++)
			for (let x = 0; x < src.w; x++)
				if (src.at(x, y) === 'clear' && [[1, 0], [-1, 0], [0, 1], [0, -1]].some(([dx, dy]) => src.at(x + dx!, y + dy!) !== 'clear')) c.set(x, y, ring);
		return c;
	}
	/** A hard drop of `drop` one cell down and right of everything drawn, behind it. */
	dropped(drop: Px): Canvas {
		const c = this.grown(0, 1, 1, 0);
		for (let y = 0; y < this.h; y++) for (let x = 0; x < this.w; x++) if (this.at(x, y) !== 'clear' && c.at(x + 1, y + 1) === 'clear') c.set(x + 1, y + 1, drop);
		return c;
	}
	/** `a` and `b` side by side `gap` apart, their bottoms level but `b`'s raised `lift` cells. */
	static beside(a: Canvas, b: Canvas, gap: number, lift: number): Canvas {
		const h = Math.max(a.h, b.h + lift);
		return new Canvas(a.w + gap + b.w, h).over(a, 0, h - a.h).over(b, a.w + gap, h - b.h - lift);
	}
	/** `a` over `b`, `gap` apart, each centred. */
	static above(a: Canvas, b: Canvas, gap: number): Canvas {
		const w = Math.max(a.w, b.w);
		return new Canvas(w, a.h + gap + b.h).over(a, Math.floor((w - a.w) / 2), 0).over(b, Math.floor((w - b.w) / 2), a.h + gap);
	}
}

// ---------- the marks ----------
/**
 * "blaze" in Jersey 10 at its own grid (56/3 px to the em: one font pixel is one cell), rendered from
 * static/fonts/Jersey10-Regular-subset.woff2. Ten rows: a two-row ascender, the x height eight.
 */
const WORD = [
	'##......##                        ',
	'##......##                        ',
	'##.###..##..#####..#######..##### ',
	'#######.##.#######.#######.#######',
	'##...##.##......##.....###.##...##',
	'##...##.##..######....###..#######',
	'##...##.##.#######...###...#######',
	'##...##.##.##...##..###....##     ',
	'#######.##.#######.#######.#######',
	'######..##..###.##.#######..##### ',
];

/** The 16-grid flame inside its ring, drawn by hand: r fire, o ember, y flame, w heart. */
const FLAME16 = [
	'................',
	'..........r.....',
	'.........rr.....',
	'........rr......',
	'.......rro......',
	'......rroo......',
	'..r...rooo...r..',
	'..rr.rrooor.rr..',
	'..rrrrooyoorrr..',
	'..rrooyyyyoorr..',
	'..rooyywwyyoor..',
	'..rooywwwwyoor..',
	'..rooywwwwyyor..',
	'...rooywwyyor...',
	'....rrooooor....',
	'................',
];

/**
 * The 32-grid flame's silhouette, [row, first, last] runs: a fat drop, the great tongue hooking right, a tongue hooking
 * left and one hooking right (the shader's `flame`).
 */
const FLAME32: readonly (readonly [number, number, number])[] = [
	[1, 21, 22], [2, 19, 22], [3, 18, 21], [4, 17, 21], [5, 16, 21], [6, 15, 21], [7, 14, 21], [8, 13, 21],
	[9, 13, 21], [9, 4, 4], [10, 12, 22], [10, 4, 5], [11, 12, 22], [11, 4, 6], [11, 28, 28], [12, 12, 22],
	[12, 5, 7], [12, 27, 28], [13, 12, 23], [13, 5, 8], [13, 26, 28], [14, 11, 23], [14, 5, 9], [14, 25, 28],
	[15, 11, 23], [15, 6, 10], [15, 24, 27], [16, 6, 27], [17, 5, 27], [18, 4, 27], [19, 4, 28], [20, 3, 28],
	[21, 3, 28], [22, 3, 28], [23, 3, 28], [24, 3, 28], [25, 4, 27], [26, 4, 27], [27, 5, 26], [28, 6, 25],
	[29, 8, 23], [30, 11, 20],
];

/** How many frames the flame licks through, and each one's time in hundredths of a second (8 a second). */
const FRAMES = 4;
const FRAME_CS = 12;

const fireKey = (ch: string): Px => ({ r: 'fire', o: 'ember', y: 'flame', w: 'heart', '#': 'letter' })[ch] as Px ?? 'clear';

function rowsDrawn(c: Canvas): [number, number] {
	let top = 0;
	while (top < c.h && !c.rowDrawn(top)) top++;
	let bottom = c.h - 1;
	while (bottom > top && !c.rowDrawn(bottom)) bottom--;
	return [top, bottom];
}

/** The lick: each row shifted sideways 1.6·h²·sin(f·π/2 + 0.55·y) cells, h its height up the flame (the tip most). */
function sway(sil: Canvas, frame: number): Canvas {
	const [top, bottom] = rowsDrawn(sil);
	const span = Math.max(1, bottom - top);
	const out = new Canvas(sil.w, sil.h);
	for (let y = 0; y < sil.h; y++) {
		const up = (bottom - y) / span;
		const shift = Math.round(1.6 * up * up * Math.sin((frame / FRAMES) * 2 * Math.PI + y * 0.55));
		for (let x = 0; x < sil.w; x++) if (sil.at(x, y) !== 'clear') out.set(x + shift, y, sil.at(x, y));
	}
	return out;
}

/**
 * A silhouette coloured as the shader colours a flame: fire at the edge, then ember, flame and the heart, each band a
 * cell is in when its distance in from the edge is at least `base + pull·h·k`, and only below a height.
 */
function bands(sil: Canvas): Canvas {
	const { w, h } = sil;
	const dist = sil.cells.map((p) => (p === 'clear' ? 0 : Infinity));
	const d = (x: number, y: number) => (x < 0 || y < 0 || x >= w || y >= h ? 0 : dist[y * w + x]!);
	for (let changed = true; changed; ) {
		changed = false;
		for (let y = 0; y < h; y++)
			for (let x = 0; x < w; x++) {
				if (d(x, y) === 0) continue;
				const best = Math.min(d(x + 1, y), d(x - 1, y), d(x, y + 1), d(x, y - 1)) + 1;
				if (best < d(x, y)) {
					dist[y * w + x] = best;
					changed = true;
				}
			}
	}
	const [top, bottom] = rowsDrawn(sil);
	const span = Math.max(1, bottom - top);
	const pull = 2.2;
	const out = new Canvas(w, h);
	for (let y = 0; y < h; y++)
		for (let x = 0; x < w; x++) {
			const k = d(x, y);
			if (k === 0) continue;
			const up = (bottom - y) / span;
			out.set(
				x,
				y,
				k >= 7 + pull * up * 2 && up < 0.42 ? 'heart' : k >= 4 + pull * up * 1.5 && up < 0.62 ? 'flame' : k >= 2 + pull * up * 0.5 && up < 0.92 ? 'ember' : 'fire',
			);
		}
	return out;
}

/** The favicon flame, 16 by 16, drawn by hand and ringed in ink. */
const flame16 = () => Canvas.rows(FLAME16, fireKey).ringed('ink').cropped(1, 1, 16, 16);

/** The flame at 32 by 32, still or at a frame of its lick. */
function flame32(frame?: number): Canvas {
	const sil = new Canvas(32, 32);
	for (const [y, a, b] of FLAME32) for (let x = a; x <= b; x++) sil.set(x, y, 'fire');
	return bands(frame === undefined ? sil : sway(sil, frame)).ringed('ink').cropped(1, 1, 32, 32);
}

/** "blaze": on dark ringed in ink with the night's drop (the title's treatment), on light a pale drop alone. */
function word(theme: Theme): Canvas {
	const letters = Canvas.rows(WORD, fireKey);
	return theme === 'dark' ? letters.ringed('ink').dropped('drop') : letters.grown(1, 1, 1, 1).dropped('drop');
}

/** The flame and the word side by side at one cell size (the nav). */
const lockup = (theme: Theme) => Canvas.beside(flame16(), word(theme), 3, 1);
/** The 32 flame over the word (the README): still, or at a frame of its lick. */
const stacked = (theme: Theme, frame?: number) => Canvas.above(flame32(frame), word(theme), 3);

/** The 4 by 4 Bayer matrix: the order an ordered dither turns cells on in. */
const BAYER = [[0, 8, 2, 10], [12, 4, 14, 6], [3, 11, 1, 9], [15, 7, 13, 5]];

/** The app icon: `n` square of night with a dithered glow round the 32 flame. */
function tile(n: number): Canvas {
	const c = new Canvas(n, n);
	const mid = (n - 1) / 2;
	for (let y = 0; y < n; y++)
		for (let x = 0; x < n; x++) {
			const dist = Math.hypot(x - mid, (y - mid) * 1.1) / (n / 2);
			const level = Math.max(0, 1 - dist) * 22;
			const t = BAYER[y % 4]![x % 4]!;
			c.set(x, y, t < level - 8 ? 'glowHot' : t < level ? 'glow' : 'night');
		}
	const at = Math.floor((n - 32) / 2);
	return c.over(flame32(), at, at + 1);
}

// ---------- writers ----------
const hex = (c: Rgb) => '#' + c.map((v) => v.toString(16).padStart(2, '0')).join('');

/** One <path> per colour, each run of a row one rectangle, crisp edges: sharp at any whole multiple of the grid. */
function svg(c: Canvas, theme: Theme, scale: number, attrs = ''): Buffer {
	let s = `<svg xmlns="http://www.w3.org/2000/svg" width="${c.w * scale}" height="${c.h * scale}" viewBox="0 0 ${c.w} ${c.h}" shape-rendering="crispEdges"${attrs ? ` ${attrs}` : ''}>`;
	for (const px of PX) {
		const col = rgb(theme, px);
		if (!col || !c.cells.includes(px)) continue;
		let d = '';
		for (let y = 0; y < c.h; y++)
			for (let x = 0; x < c.w; ) {
				if (c.at(x, y) !== px) {
					x++;
					continue;
				}
				const start = x;
				while (x < c.w && c.at(x, y) === px) x++;
				d += `M${start} ${y}h${x - start}v1h-${x - start}z`;
			}
		s += `<path fill="${hex(col)}" d="${d}"/>`;
	}
	return Buffer.from(`${s}</svg>\n`);
}

const CRC = Array.from({ length: 256 }, (_, n) => {
	let c = n;
	for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
	return c >>> 0;
});
function crc32(b: Uint8Array): number {
	let c = 0xffffffff;
	for (const v of b) c = CRC[(c ^ v) & 0xff]! ^ (c >>> 8);
	return (c ^ 0xffffffff) >>> 0;
}
function chunk(type: string, data: Uint8Array): Buffer {
	const head = Buffer.alloc(8);
	head.writeUInt32BE(data.length, 0);
	head.write(type, 4, 'latin1');
	const crc = Buffer.alloc(4);
	crc.writeUInt32BE(crc32(Buffer.concat([head.subarray(4), data])), 0);
	return Buffer.concat([head, data, crc]);
}

/** A canvas as an RGBA PNG, `scale` pixels a cell, optionally centred in a `side` square of `background` with round corners. */
function png(c: Canvas, theme: Theme, scale: number, o: { side?: number; background?: Rgb; radius?: number } = {}): Buffer {
	const w = o.side ?? c.w * scale;
	const h = o.side ?? c.h * scale;
	const ox = Math.floor((w - c.w * scale) / 2);
	const oy = Math.floor((h - c.h * scale) / 2);
	const r = o.radius ?? 0;
	const raw = Buffer.alloc((w * 4 + 1) * h);
	for (let y = 0; y < h; y++)
		for (let x = 0; x < w; x++) {
			const i = y * (w * 4 + 1) + 1 + x * 4;
			let px: readonly number[] = [0, 0, 0, 0];
			if (o.background) {
				const cx = Math.max(r - x - 0.5, x + 0.5 - (w - r), 0);
				const cy = Math.max(r - y - 0.5, y + 0.5 - (h - r), 0);
				if (r === 0 || cx * cx + cy * cy <= r * r) px = [...o.background, 255];
			}
			const cell = x >= ox && y >= oy ? c.at(Math.floor((x - ox) / scale), Math.floor((y - oy) / scale)) : 'clear';
			const col = rgb(theme, cell);
			if (col) px = [...col, 255];
			raw.set(px, i);
		}
	const ihdr = Buffer.alloc(13);
	ihdr.writeUInt32BE(w, 0);
	ihdr.writeUInt32BE(h, 4);
	ihdr[8] = 8; // bit depth
	ihdr[9] = 6; // RGBA
	return Buffer.concat([Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]), chunk('IHDR', ihdr), chunk('IDAT', deflateSync(raw, { level: 9 })), chunk('IEND', new Uint8Array())]);
}

/** GIF's variable-width LZW over cell indices (16 colours: minimum code size 4), cleared when its table fills. */
function lzw(cells: Uint8Array): Buffer {
	const MIN = 4;
	const clear = 1 << MIN;
	const end = clear + 1;
	const out: number[] = [];
	let bits = 0;
	let count = 0;
	let width = MIN + 1;
	const code = (c: number) => {
		bits |= c << count;
		count += width;
		while (count >= 8) {
			out.push(bits & 0xff);
			bits >>>= 8;
			count -= 8;
		}
	};
	let table = new Map<number, number>();
	let next = end + 1;
	code(clear);
	let prefix = cells[0]!;
	for (let i = 1; i < cells.length; i++) {
		const cell = cells[i]!;
		const key = (prefix << 8) | cell;
		const found = table.get(key);
		if (found !== undefined) {
			prefix = found;
			continue;
		}
		code(prefix);
		if (next < 4096) {
			table.set(key, next++);
			if (next > 1 << width && width < 12) width++;
		} else {
			code(clear);
			table = new Map();
			next = end + 1;
			width = MIN + 1;
		}
		prefix = cell;
	}
	code(prefix);
	// The reader adds its entry for that last code one step behind the writer: when that fills its width, it reads
	// the end code a bit wider.
	if (next === 1 << width && width < 12) width++;
	code(end);
	if (count > 0) out.push(bits & 0xff);
	const blocks: number[] = [MIN];
	for (let i = 0; i < out.length; i += 255) {
		const block = out.slice(i, i + 255);
		blocks.push(block.length, ...block);
	}
	blocks.push(0);
	return Buffer.from(blocks);
}

/** Frames as one looping GIF89a: the theme's colours by cell index (0 transparent), each frame replacing the last. */
function gif(frames: Canvas[], theme: Theme, scale: number, delayCs: number): Buffer {
	const w = frames[0]!.w * scale;
	const h = frames[0]!.h * scale;
	const u16 = (v: number) => [v & 0xff, v >> 8];
	const head = [...Buffer.from('GIF89a'), ...u16(w), ...u16(h), 0xf3, 0, 0];
	for (let i = 0; i < 16; i++) head.push(...(rgb(theme, PX[i] ?? 'clear') ?? [0, 0, 0]));
	head.push(...Buffer.from('\x21\xff\x0bNETSCAPE2.0\x03\x01\x00\x00\x00', 'latin1'));
	const parts = [Buffer.from(head)];
	for (const f of frames) {
		const cells = new Uint8Array(w * h);
		for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) cells[y * w + x] = PX.indexOf(f.at(Math.floor(x / scale), Math.floor(y / scale)));
		// Graphic control: restore to the background after (disposal 2), index 0 transparent; then the whole image.
		parts.push(Buffer.from([0x21, 0xf9, 4, 0b0000_1001, ...u16(delayCs), 0, 0, 0x2c, 0, 0, 0, 0, ...u16(w), ...u16(h), 0]), lzw(cells));
	}
	parts.push(Buffer.from(';'));
	return Buffer.concat(parts);
}

/** PNGs packed as one ICO: the header, a directory entry each, then the PNGs as they are. */
function ico(icons: { side: number; png: Buffer }[]): Buffer {
	const head = Buffer.alloc(6 + 16 * icons.length);
	head.writeUInt16LE(1, 2);
	head.writeUInt16LE(icons.length, 4);
	let offset = head.length;
	icons.forEach((icon, i) => {
		const e = 6 + 16 * i;
		head[e] = icon.side % 256;
		head[e + 1] = icon.side % 256;
		head.writeUInt16LE(1, e + 4);
		head.writeUInt16LE(32, e + 6);
		head.writeUInt32LE(icon.png.length, e + 8);
		head.writeUInt32LE(offset, e + 12);
		offset += icon.png.length;
	});
	return Buffer.concat([head, ...icons.map((i) => i.png)]);
}

/** The page's flame (gen/home.ts `px-flame`) as rows of one letter a cell: k ink, r fire, o ember, y flame, w heart. */
function flameJson(): Buffer {
	const f = flame16();
	const ch: Partial<Record<Px, string>> = { ink: 'k', fire: 'r', ember: 'o', flame: 'y', heart: 'w' };
	const rows = Array.from({ length: f.h }, (_, y) => Array.from({ length: f.w }, (_, x) => ch[f.at(x, y)] ?? '.').join(''));
	return Buffer.from(JSON.stringify({ '//': 'written by site/scripts/brand.ts; do not edit', flame: rows }, null, '\t') + '\n');
}

// ---------- the files ----------
function files(): [string, Buffer][] {
	const f16 = flame16();
	const f32 = flame32();
	const readme = (theme: Theme) => gif(Array.from({ length: FRAMES }, (_, f) => stacked(theme, f)), theme, 8, FRAME_CS);
	return [
		['site/static/brand/favicon.ico', ico([16, 32, 48].map((side) => ({ side, png: png(f16, 'dark', side / 16) })))],
		['site/static/brand/icon.svg', svg(f32, 'dark', 1)],
		['site/static/brand/apple-touch-icon.png', png(tile(45), 'dark', 4)],
		['site/static/brand/icon-512.png', png(tile(42), 'dark', 12, { side: 512, background: PALETTE.night, radius: 112 })],
		['site/static/brand/lockup-dark.png', png(lockup('dark'), 'dark', 1)],
		['site/static/brand/lockup-light.png', png(lockup('light'), 'light', 1)],
		['site/gen/brand.json', flameJson()],
		['docs/brand/readme-dark.gif', readme('dark')],
		['docs/brand/readme-light.gif', readme('light')],
		['docs/brand/icon-1024.png', png(tile(42), 'dark', 24, { side: 1024, background: PALETTE.night, radius: 224 })],
		['docs/brand/symbol.svg', svg(f32, 'dark', 8)],
		['docs/brand/lockup-dark.svg', svg(lockup('dark'), 'dark', 4)],
		['docs/brand/lockup-light.svg', svg(lockup('light'), 'light', 4)],
		['crates/blaze-ecs/src/ui/logo.svg', svg(f16, 'dark', 1, 'class="brand-logo" aria-hidden="true"')],
	];
}

const check = process.argv.includes('--check');
const stale: string[] = [];
for (const [rel, bytes] of files()) {
	const full = path.join(ROOT, rel);
	if (check) {
		let have: Buffer | null = null;
		try {
			have = readFileSync(full);
		} catch {}
		if (!have || !have.equals(bytes)) stale.push(rel);
	} else {
		mkdirSync(path.dirname(full), { recursive: true });
		writeFileSync(full, bytes);
		console.log(`brand: wrote ${rel} (${bytes.length} bytes)`);
	}
}
if (stale.length) {
	console.error(`brand: ${stale.length} file(s) differ from what scripts/brand.ts draws: ${stale.join(', ')}\n  write them with: cd site && bun run brand`);
	process.exit(1);
}
if (check) console.log('brand check: every logo, icon and README header is what scripts/brand.ts draws');

/**
 * Pure-HTML generator for `/` (`dist/index.html`) and `/charter`: the manual and menus of an isometric pixel-art game
 * about an overgrown world of old machines. English only: a title screen in the scene, a scoreboard, a manual, an
 * ending in the scene's night. Below the opening the page has two themes, chosen by the reader's system with CSS alone.
 *
 * `/` opens on the scene "First fire" edge to edge (the hero lane's picture: a still, then its WebGPU canvas where
 * there is one) as the game's title screen, with no scrim, strip or panel: the logo top left (the pixel flame and
 * "blaze") with who is behind it, the links as chips top right, and down the right side the title card (the headline
 * in the title face, a pixel face set on the scene's own pixel grid with a ring and a hard drop; the sentence in the
 * pixel text face) and, at the foot, the dock: the install command as one line that copies itself when pressed
 * (`renderInstall`, the repository and its stars on a quiet line under it) and the three ways in as a menu with a
 * cursor (Up, Down, Enter), on one left edge. A copy tells the scene (`hero-copy` on the figure, client/home.ts),
 * and the scene tells the words its light (`--scene-light`, `--scene-warm` on `.hero`). The scene's sound key
 * (`soundKey`) is the last key of the side rail, or a chip in the top row where there is no rail. On a phone the
 * logo and chips stand on the dark above the scene, the headline lies over the scene's top and the rest below it.
 * Then:
 *
 * - the scoreboard (`renderScoreboard`): the claim across all the measured projects (the range of the multiples,
 *   computed from the rows), the projects as equal rows with blaze's time as each row's figure, and a replay of a
 *   row's rebuild at the measured times inside that row (client/home.ts); footnote 1 under it;
 * - what people are saying, one row;
 * - the manual: its contents as seven keys in a dark tray and five numbered entries on one grid (words, then a
 *   figure set into a piece of the world, `renderArt`), in the order instant, drop-in, why, disk, opt-in;
 * - "Coming next": the last two (verified, gpu) as two dashed, half-drawn cards marked not ready;
 * - the film's entry, hidden while `FILM_ENTRY` is false;
 * - the ending: the scene's night still edge to edge carrying "Install blaze", the install line again and the founder's
 *   note, then the footer on the same night, so a rubber-band scroll past either end shows the same colour.
 *
 * `/charter` is one column of the same page. styles/home.css holds the one system both pages use (its head explains
 * the two themes and the `machine` class); styles/fonts.css the faces. scripts/world-art.ts renders the manual's
 * art and the link preview from the scene.
 *
 * Zero WebGPU until the scene is on screen or the film's entry is hovered or pressed, zero WASM, strict CSP: no inline
 * script but the film's JSON, no style attributes, every decoration CSS or inline SVG. The pixel drawings (flame,
 * check, cross, sprout, play, star) and the dither are symbols and patterns in one hidden <svg> (`renderDefs`), each drawn
 * from rows of characters, one per pixel (`pixelPaths`).
 *
 * Reads the inline SVGs from `crates/blaze-site/assets/` and the posts from `site/gen/tweets.json` + `site/static/tweets/`.
 */
import { createHash } from 'node:crypto';
import { existsSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { filmJson, type FilmScript } from './film';
import githubJson from './github.json';
import tweetsJson from './tweets.json';

const esc = (s: string) =>
	s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');

/** X's verified mark: the one blue on the page, because it is X's own mark. */
const VERIFIED_SVG =
	'<svg class="qcard-verified" viewBox="0 0 22 22" width="13" height="13" aria-label="Verified account"><path fill="#1d9bf0" d="M20.396 11c-.018-.646-.215-1.275-.57-1.816-.354-.54-.852-.972-1.438-1.246.223-.607.27-1.264.14-1.897-.131-.634-.437-1.218-.882-1.687-.47-.445-1.053-.75-1.687-.882-.633-.13-1.29-.083-1.897.14-.273-.587-.704-1.086-1.245-1.44S11.647 1.62 11 1.604c-.646.017-1.273.213-1.813.568s-.969.854-1.24 1.44c-.608-.223-1.267-.272-1.902-.14-.635.13-1.22.436-1.69.882-.445.47-.749 1.055-.878 1.688-.13.633-.08 1.29.144 1.896-.587.274-1.087.705-1.443 1.245-.356.54-.555 1.17-.574 1.817.02.647.218 1.276.574 1.817.356.54.856.972 1.443 1.245-.224.606-.274 1.263-.144 1.896.13.634.433 1.218.877 1.688.47.443 1.054.747 1.687.878.633.132 1.29.084 1.897-.136.274.586.705 1.084 1.246 1.439.54.354 1.17.551 1.816.569.647-.016 1.276-.213 1.817-.567s.972-.854 1.245-1.44c.604.239 1.266.296 1.903.164.636-.132 1.22-.447 1.68-.907.46-.46.776-1.044.908-1.681s.075-1.299-.165-1.903c.586-.274 1.084-.705 1.439-1.246.354-.54.551-1.17.569-1.816zM9.662 14.85l-3.429-3.428 1.293-1.302 2.072 2.072 4.4-4.794 1.347 1.246z"/></svg>';

const IX_MARK_SVG =
	'<svg class="ix-mark" viewBox="2 2 20 20" width="20" height="20" shape-rendering="geometricPrecision" aria-hidden="true"><path d="M12 2L2 7l10 5 10-5-10-5zM2 17l10 5 10-5M2 12l10 5 10-5" fill="currentColor"/></svg>';

/**
 * A pixel drawing as SVG paths: `rows` is the picture, one character per pixel, and each key of `inks` becomes one
 * <path> of that class, its pixels merged into runs along the row. Drawn with crisp edges (styles/home.css `.px`), so
 * it is sharp at any whole multiple of its grid.
 */
function pixelPaths(rows: string[], inks: Record<string, string>): string {
	return Object.entries(inks)
		.map(([ch, cls]) => {
			let d = '';
			rows.forEach((row, y) => {
				for (let x = 0; x < row.length; x++) {
					if (row[x] !== ch) continue;
					let w = 1;
					while (row[x + w] === ch) w++;
					d += `M${x} ${y}h${w}v1h-${w}z`;
					x += w - 1;
				}
			});
			return `<path class="${cls}" d="${d}"/>`;
		})
		.join('');
}

/** The blaze flame, 11 by 14: vermilion (a), ember (b) and a yellow heart (c). */
const FLAME = [
	'.....a.....',
	'....aa.....',
	'....aaa....',
	'...aaaa..a.',
	'..aaaaaa.a.',
	'..aaaaaaaa.',
	'.aaabbaaaa.',
	'.aabbbbaaaa',
	'aaabbbbbaaa',
	'aabbbccbbaa',
	'aabbccccbaa',
	'.abbccccba.',
	'..abbccba..',
	'...aaaaa...',
];
/**
 * The flame as one standalone SVG with its colours in it, for a picture made outside the page (scripts/world-art.ts
 * draws the link preview with it).
 */
export const flameSvg = () =>
	`<svg viewBox="0 0 11 14" shape-rendering="crispEdges" xmlns="http://www.w3.org/2000/svg">${pixelPaths(FLAME, { a: 'a', b: 'b', c: 'c' })}</svg>`
		.replace('class="a"', 'fill="#d6401c"')
		.replace('class="b"', 'fill="#ee7a2b"')
		.replace('class="c"', 'fill="#f6c55a"');
/** A check, 7 by 6, and a cross, 5 by 5: the trade-off table's marks. */
const CHECK = ['......a', '.....aa', 'a...aa.', 'aa.aa..', '.aaa...', '..a....'];
const CROSS = ['a...a', '.a.a.', '..a..', '.a.a.', 'a...a'];
/** A seedling in its soil, 9 by 8: what "Coming next" is. Leaves (a), their light (b), soil (c). */
const SPROUT = ['.aa...aa.', 'aaba.abaa', 'aabbabbaa', '.aabbbaa.', '...aba...', '....a....', '....a....', '..ccccc..'];
/** The play mark and the menu's cursor, 5 by 9. */
const PLAY = ['a....', 'aa...', 'aaa..', 'aaaa.', 'aaaaa', 'aaaa.', 'aaa..', 'aa...', 'a....'];
/** A star, 9 by 9: the repository's stars, as a game counts them. */
const STAR = ['....a....', '....a....', '...aaa...', 'aaaaaaaaa', '.aaaaaaa.', '..aaaaa..', '..aaaaa..', '.aaa.aaa.', '.a.....a.'];
/** Two sheets, one over the other, 8 by 9: the install line's copy mark. */
const SHEETS = ['...aaaaa', '...a...a', 'aaaaa..a', 'a...a..a', 'a...a..a', 'a...aaaa', 'a...a...', 'a...a...', 'aaaaa...'];

/** The 4 by 4 Bayer matrix: the order pixels turn on in as an ordered dither gets denser. */
const BAYER = [
	[0, 8, 2, 10],
	[12, 4, 14, 6],
	[3, 11, 1, 9],
	[15, 7, 13, 5],
];

/**
 * An ordered dither that fades over eight rows, from almost solid at the top to almost nothing, as a pattern 4 pixels
 * wide (2 CSS px per pixel). One pattern per colour, because a pattern's content cannot take its user's colour.
 */
function ditherPattern(id: string, cls: string): string {
	const levels = [15, 13, 11, 9, 7, 5, 3, 1];
	const rows = levels.map((lv, y) => BAYER[y % 4]!.map((t) => (t < lv ? 'a' : '.')).join(''));
	return `<pattern id="${id}" width="4" height="8" patternUnits="userSpaceOnUse" patternTransform="scale(2)">${pixelPaths(rows, { a: cls })}</pattern>`;
}

/** What the pages' decorations are drawn from, once: the pixel drawings as symbols and the dither as patterns. */
function renderDefs(): string {
	return (
		`<svg class="defs" width="0" height="0" aria-hidden="true" focusable="false"><defs>` +
		ditherPattern('dither-moss', 'dz-moss') +
		ditherPattern('dither-page', 'dz-page') +
		ditherPattern('dither-night', 'dz-night') +
		`<symbol id="px-flame" viewBox="0 0 11 14">${pixelPaths(FLAME, { a: 'pf-a', b: 'pf-b', c: 'pf-c' })}</symbol>` +
		`<symbol id="px-ok" viewBox="0 0 7 6">${pixelPaths(CHECK, { a: 'pm' })}</symbol>` +
		`<symbol id="px-no" viewBox="0 0 5 5">${pixelPaths(CROSS, { a: 'pm' })}</symbol>` +
		`<symbol id="px-play" viewBox="0 0 5 9">${pixelPaths(PLAY, { a: 'pm' })}</symbol>` +
		`<symbol id="px-star" viewBox="0 0 9 9">${pixelPaths(STAR, { a: 'pm' })}</symbol>` +
		`<symbol id="px-copy" viewBox="0 0 8 9">${pixelPaths(SHEETS, { a: 'pm' })}</symbol>` +
		`<symbol id="px-sprout" viewBox="0 0 9 8">${pixelPaths(SPROUT, { a: 'ps-a', b: 'ps-b', c: 'ps-c' })}</symbol>` +
		`</defs></svg>`
	);
}

/** One pixel drawing from `renderDefs`, `w` by `h` CSS px (a whole multiple of its grid). Decoration: hidden from screen readers. */
const px = (id: string, w: number, h: number, cls = '') =>
	`<svg class="px${cls ? ` ${cls}` : ''}" width="${w}" height="${h}" aria-hidden="true" focusable="false"><use href="#${id}"/></svg>`;

/** The flame at `k` CSS px per pixel. It flickers where motion is allowed (`.flame`). */
const flame = (k: number, cls = '') => px('px-flame', 11 * k, 14 * k, `flame${cls ? ` ${cls}` : ''}`);

/**
 * A dithered divider across its container: one colour fading out downwards in an ordered dither. `page` is the page's
 * own colour, for the foot of the scene; `night` is the dark the home page starts and ends in, for its footer.
 */
const dither = (cls = '', ink: 'moss' | 'page' | 'night' = 'moss') =>
	`<svg class="dither${cls ? ` ${cls}` : ''}" width="100%" height="16" aria-hidden="true" focusable="false"><rect width="100%" height="100%" fill="url(#dither-${ink})"/></svg>`;

type Photo = { src: string; width: number; height: number };

type Affiliate = { name: string; badge: string };

type QuoteRecord = {
	id: string;
	url: string;
	author: string;
	handle: string;
	verified: boolean;
	avatar: string;
	affiliate?: Affiliate;
	created_at: string;
	text: string;
	photos: Photo[];
};

type TweetRecord = {
	id: string;
	url: string;
	author: string;
	handle: string;
	verified: boolean;
	avatar: string;
	affiliate?: Affiliate;
	created_at: string;
	text: string;
	replies: number;
	retweets: number;
	likes: number;
	views: number;
	photos: Photo[];
	quote: QuoteRecord | null;
};

const TWEETS = tweetsJson as Record<string, TweetRecord>;

function loadAssetSvg(repoRoot: string, name: string): string {
	return readFileSync(path.join(repoRoot, 'crates/blaze-site/assets', name), 'utf8').trim();
}

/** @handles in a post's words, set apart as X sets them (the card is one link, so they are coloured, not linked). */
const mentions = (html: string) => html.replace(/(^|[^\w@])@(\w{1,15})\b/g, '$1<span class="qcard-at">@$2</span>');

/**
 * A card for the marquee: who said it and what, clamped; the whole card links to the post. A post that is
 * only a reaction to a quoted one ("🤭") shows the quoted post's words and author, still linking to the reaction.
 */
function renderQuoteCard(id: string, href: (p: string) => string): string {
	const t = TWEETS[id];
	if (!t) throw new Error(`Missing tweet ${id} in site/gen/tweets.json`);
	const who = t.quote && t.text.replace(/\s/g, '').length < 25 ? t.quote : t;
	const text = who.text.replace(/\s*https?:\/\/\S+/g, '').replace(/\s+/g, ' ').trim();
	return (
		`<a class="qcard" href="${esc(t.url)}" target="_blank" rel="noopener noreferrer">` +
		`<span class="qcard-head">` +
		`<img class="qcard-av" src="${esc(href(who.avatar))}" width="24" height="24" loading="lazy" alt="" />` +
		`<span class="qcard-name">${esc(who.author)}</span>` +
		(who.verified ? VERIFIED_SVG : '') +
		`<span class="qcard-handle">@${esc(who.handle)}</span>` +
		`</span>` +
		`<span class="qcard-text">${mentions(esc(text))}</span>` +
		`</a>`
	);
}

/**
 * The marquee row: the cards twice, so client/home.ts can loop the scroll seamlessly. The second copy is hidden from
 * screen readers and skipped by Tab, so keyboard users meet each card once.
 */
function renderMarqueeRow(ids: string[], href: (p: string) => string): string {
	const cards = ids.map((id) => renderQuoteCard(id, href)).join('\n');
	const copy = cards.replaceAll('<a class="qcard"', '<a class="qcard" tabindex="-1"');
	return (
		`<div class="marquee-row">` +
		`<div class="marquee-track">` +
		`<div class="marquee-group">\n${cards}\n</div>` +
		`<div class="marquee-group" aria-hidden="true">\n${copy}\n</div>` +
		`</div>` +
		`</div>`
	);
}

/** One measured row: cargo time and blaze time in milliseconds (blaze v1 measurements). */
type SpeedRow = { label: string; note: string; cargoMs: number; blazeMs: number };

/** The measured rebuilds, as the page has always printed them: one edit to one function, then a rebuild. */
const SPEED_ROWS: SpeedRow[] = [
	{ label: 'bevy', note: '3D game engine', cargoMs: 22_810, blazeMs: 884 },
	{ label: 'bun', note: 'JS runtime', cargoMs: 10_630, blazeMs: 486 },
	{ label: 'helix', note: 'Code editor', cargoMs: 6_840, blazeMs: 82 },
	{ label: 'nushell', note: 'Shell', cargoMs: 7_200, blazeMs: 323 },
	{ label: 'just', note: 'Task runner', cargoMs: 1_510, blazeMs: 43 },
	{ label: 'ripgrep', note: 'Text search', cargoMs: 1_180, blazeMs: 62 },
];
const SPEED_NOTE = 'Open-source projects at pinned commits. Linux aarch64, 16 cores, both warm, same linker, median of 5 edits. blaze v1, October 2026.';
/** The project the board replays on its own, once, when it first comes into view: the best known of them. No row is marked before that. */
const SPEED_FIRST = 'ripgrep';
const NUMBER_WORDS = ['zero', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine', 'ten', 'eleven', 'twelve'];

function fmtMs(ms: number): string {
	if (ms >= 1000) return `${(ms / 1000).toFixed(ms >= 10_000 ? 1 : 2)} s`;
	return `${Math.round(ms)} ms`;
}

function fmtRatio(cargoMs: number, blazeMs: number): string {
	const r = cargoMs / blazeMs;
	return r >= 10 ? `${Math.round(r)}×` : `${r.toFixed(1)}×`;
}

/** The key beside a plate's title: cargo's block (slate) and blaze's (fire), named once per plate. */
const CHART_KEY =
	`<span class="chart-key"><span class="key key-c" aria-hidden="true"></span>cargo` +
	`<span class="key key-b" aria-hidden="true"></span>blaze</span>`;

/**
 * One bar: its colour and, over its lower third, a shade, as a block of pixel art has. Both are SVG rects whose width
 * is an attribute (not an inline style), so the strict CSP holds. `name` marks the rects of a bar that
 * client/home.ts drives (`data-bar`).
 */
const bar = (cls: string, pct: string, name = '') =>
	`<svg class="sp-svg" aria-hidden="true"><g class="${cls}"><rect${name ? ` data-bar="${name}"` : ''} x="0" y="0" width="${pct}" height="100%" /><rect class="sp-shade"${name ? ` data-bar="${name}"` : ''} x="0" y="67%" width="${pct}" height="33%" /></g></svg>`;

/** A bar's length as a share of the board's one scale (`scaleMs`, the longest build), in percent; never thinner than a sliver that can be seen. */
const barPct = (ms: number, scaleMs: number) => Math.max(0.5, (ms / scaleMs) * 100).toFixed(2);

/**
 * The proof, as a game's scoreboard: the page's second screen, read in three steps.
 *
 * 1. The claim, largest: the smallest and the largest multiple among `rows`, computed here ("19× to 83× faster
 *    rebuilds than cargo"), and what was measured.
 * 2. The projects as equals, a leaderboard: each row its name and what it is, cargo's and blaze's bars on one scale
 *    for the whole board (the track is the longest build among `rows`), cargo's time, blaze's time as the row's
 *    large figure, and the multiple. No row is marked until the reader picks one or the board replays one on its own (`first`).
 * 3. The replay, inside a row: a row is a button; pressing it (or "Run it" in the strip under the rows, for the row
 *    that is marked) replays that rebuild at the measured durations in the row's own bars and numerals
 *    (client/home.ts): both bars start together and each fills, at a constant rate, for exactly as long as that
 *    build took.
 *
 * The markup is the finished state, which is what a reader without scripts or with reduced motion sees. Every number
 * comes from `rows`; each button carries its row's milliseconds and its printed forms (`data-*`), so the client
 * prints the same characters.
 */
function renderScoreboard(rows: SpeedRow[], note: string, first: string): string {
	const by = [...rows].sort((a, b) => a.cargoMs / a.blazeMs - b.cargoMs / b.blazeMs);
	const lo = by[0]!;
	const hi = by[by.length - 1]!;
	const range = `${esc(fmtRatio(lo.cargoMs, lo.blazeMs))}<span class="claim-to"> to </span>${esc(fmtRatio(hi.cargoMs, hi.blazeMs))}`;
	const count = NUMBER_WORDS[rows.length] ?? String(rows.length);
	const scale = Math.max(...rows.map((r) => r.cargoMs));
	const pick = (r: SpeedRow) =>
		`<button type="button" class="pick" data-pick="${esc(r.label)}" data-cargo-ms="${r.cargoMs}" data-blaze-ms="${r.blazeMs}"` +
		` data-cargo="${esc(fmtMs(r.cargoMs))}" data-blaze="${esc(fmtMs(r.blazeMs))}" data-cargo-pct="${barPct(r.cargoMs, scale)}" data-blaze-pct="${barPct(r.blazeMs, scale)}"` +
		` aria-pressed="false" data-track="proof-pick-${esc(r.label)}">` +
		px('px-play', 10, 18, 'pick-cur') +
		`<span class="pick-name">${esc(r.label)}<span class="pick-kind">${esc(r.note)}</span></span>` +
		`<span class="pick-bars">${bar('sp-cargo', `${barPct(r.cargoMs, scale)}%`, 'cargo')}${bar('sp-blaze', `${barPct(r.blazeMs, scale)}%`, 'blaze')}</span>` +
		`<span class="pick-c"><span class="sr">cargo </span><span data-v="cargo">${esc(fmtMs(r.cargoMs))}</span></span>` +
		`<span class="pick-b"><span class="sr">blaze </span><span data-v="blaze">${esc(fmtMs(r.blazeMs))}</span></span>` +
		`<span class="pick-x">${esc(fmtRatio(r.cargoMs, r.blazeMs))}<span class="sr"> faster</span></span>` +
		`</button>`;
	return (
		`<section class="score" id="proof" aria-labelledby="proof-heading">` +
		`<header class="score-head">` +
		`<p class="score-tag"><span class="tag"><span class="tag-text">Instant</span>${FOOTNOTE_MARK}</span></p>` +
		`<h2 class="view-title score-claim" id="proof-heading"><span class="claim-x">${range}</span> <span class="claim-w">faster rebuilds than cargo.</span></h2>` +
		`<p class="score-lede">The same one-function edit in ${count} open-source projects.</p>` +
		`</header>` +
		`<div class="board machine" data-score data-first="${esc(first)}">` +
		`<p class="board-top"><span class="board-title">Rebuild after one edit</span>${CHART_KEY}</p>` +
		`<p class="pick-head" aria-hidden="true"><span></span><span>Project</span><span>One scale: the track is ${esc(fmtMs(scale))}</span><span class="ph-r">cargo</span><span class="ph-r">blaze</span><span class="ph-r">faster</span></p>` +
		`<div class="picks" role="group" aria-label="Projects">${rows.map(pick).join('')}</div>` +
		`<div class="board-run">` +
		`<button type="button" class="run-btn" data-run data-track="proof-run" hidden>${px('px-play', 10, 18, 'run-ico')}<span data-run-label>Run it</span></button>` +
		`<p class="stage-say" data-say>Every bar is on one scale: the whole track is ${esc(fmtMs(scale))}.</p>` +
		`</div>` +
		`<p class="chart-note board-note">${esc(note)}</p>` +
		`</div>` +
		`</section>`
	);
}

/**
 * What an edit costs, drawn: a field of blocks, one per function, and a row of tests. One function is edited (flame);
 * the few that depend on it are recompiled and the tests that reach them rerun (fire); every other block is left as
 * it is. A schematic of the mechanism: no counts are claimed.
 */
function renderRebuildSchematic(): string {
	const cells = (rows: string[]) =>
		rows
			.map((row) => [...row].map((c) => `<span class="rb rb-${c === 'e' ? 'edit' : c === 'r' ? 'run' : 'off'}"></span>`).join(''))
			.join('');
	const fns = ['....................', '......r.............', '.....re.r...........', '......r.............', '....................'];
	const tests = ['...r.......r........', '....................'];
	return (
		`<figure class="plate chart plate-rb" data-reveal>` +
		`<figcaption class="chart-head"><span class="chart-title">One edit, and what it touches</span>` +
		`<span class="chart-key"><span class="rb rb-edit" aria-hidden="true"></span>edited<span class="rb rb-run" aria-hidden="true"></span>rebuilt or rerun<span class="rb rb-off" aria-hidden="true"></span>left alone</span></figcaption>` +
		`<div class="rb-row"><span class="sp-name">Functions</span><span class="rb-grid" aria-hidden="true">${cells(fns)}</span></div>` +
		`<div class="rb-row"><span class="sp-name">Tests</span><span class="rb-grid" aria-hidden="true">${cells(tests)}</span></div>` +
		`<p class="chart-note">Schematic. blaze recompiles the functions that depend on the edit and reruns the tests that reach them. Everything else is left as it is.</p>` +
		`</figure>`
	);
}

/**
 * Where each stack stands on the three things a builder weighs. Each cell carries a mark, a check or a cross (the
 * words say the same); the blaze row is the answer and carries the flame.
 */
function renderTradeoffCard(): string {
	const mark = (c: string) => (c === 'cmp-no' ? px('px-no', 10, 10, 'mk') : px('px-ok', 14, 12, 'mk'));
	const row = (name: string, cells: [string, string][], cls = '') =>
		`<div class="cmp-row${cls}" role="row"><span class="cmp-name" role="cell">${name}</span>` +
		cells.map(([c, t]) => `<span class="${c}" role="cell">${mark(c)}${t}</span>`).join('') +
		`</div>`;
	return (
		`<figure class="plate chart" data-reveal>` +
		`<div class="cmp-grid" role="table" aria-label="Edit loop, runtime and bugs by language">` +
		`<div class="cmp-row cmp-head" role="row">` +
		`<span role="columnheader"></span>` +
		`<span role="columnheader">Edit loop</span>` +
		`<span role="columnheader">Runtime</span>` +
		`<span role="columnheader">Bugs</span>` +
		`</div>` +
		row('Python, TS', [['cmp-ok', 'Fast'], ['cmp-no', 'Slow'], ['cmp-no', 'Found in production']]) +
		row('Go', [['cmp-ok', 'Fast'], ['cmp-ok', 'Native, with GC'], ['cmp-no', 'Nil and races at runtime']]) +
		row('C, C++', [['cmp-no', 'Slow'], ['cmp-ok', 'Native'], ['cmp-no', 'Memory bugs']]) +
		row('Rust, cargo', [['cmp-no', '10–30 s'], ['cmp-ok', 'Native'], ['cmp-ok', 'Caught at compile']]) +
		row(`${flame(1, 'flame-s')}Rust, blaze`, [['cmp-hi', 'Milliseconds'], ['cmp-ok', 'Native'], ['cmp-ok', 'Caught at compile']], ' cmp-win') +
		`</div>` +
		`</figure>`
	);
}

/**
 * Four checkouts of one project: cargo keeps a full target/ per checkout (four slate blocks), blaze keeps each built
 * item once in a shared store (one fire block) plus a sliver per checkout. A schematic: no sizes are claimed.
 */
function renderDiskSchematic(): string {
	const cargo = [1, 2, 3, 4].map((n) => `<span class="dk-seg dk-c"><span class="dk-w">worktree&nbsp;</span>${n}</span>`).join('');
	const blaze = `<span class="dk-seg dk-b">store</span>` + [1, 2, 3, 4].map(() => `<span class="dk-sliver"></span>`).join('');
	return (
		`<figure class="plate chart" data-reveal>` +
		`<figcaption class="chart-head"><span class="chart-title">Four worktrees of one project</span>${CHART_KEY}</figcaption>` +
		`<div class="dk-row"><span class="sp-name">cargo</span><span class="dk-bar">${cargo}</span><span class="dk-count">4 builds</span></div>` +
		`<div class="dk-row"><span class="sp-name">blaze</span><span class="dk-bar">${blaze}</span><span class="dk-count dk-count-b">1 build</span></div>` +
		`<p class="chart-note">Schematic. Each checkout's target/ holds a full build and is never collected. blaze's store holds each built item once, shares it with every checkout, and collects garbage as you work.</p>` +
		`</figure>`
	);
}

/** A short listing on a terminal screen (`.screen`): keywords in ember, types in pale blue, comments dim. */
function renderCodeCard(lines: string[]): string {
	return `<figure class="plate screen code-card" data-reveal><pre><code>${lines.join('\n')}</code></pre></figure>`;
}

/**
 * The commands, side by side: what the first point of "drop-in" says (`blaze {build,run,test,check}` takes the same
 * flags as Cargo), as two columns on one terminal screen.
 */
function renderCommandsPlate(): string {
	const verbs = ['build', 'run', 'test', 'check'];
	const col = (tool: string, cls: string) =>
		`<span class="cmds-col ${cls}">` + verbs.map((v) => `<code><span class="cmds-tool">${tool}</span> ${v}</code>`).join('') + `</span>`;
	return (
		`<figure class="plate screen plate-cmds" data-reveal>` +
		`<figcaption class="chart-head"><span class="chart-title">The same commands, the same flags</span></figcaption>` +
		`<div class="cmds">${col('cargo', 'cmds-c')}<span class="cmds-eq" aria-hidden="true">${verbs.map(() => '<span>=</span>').join('')}</span>${col('blaze', 'cmds-b')}</div>` +
		`</figure>`
	);
}

/**
 * What works today (a filled box) and what comes next (an empty, dashed one), as one short list: the figure of a
 * "Coming next" card. `count` repeats the first box that many times (the six theorems).
 */
function renderProgressList(title: string, done: string[], next: string[], count = 1): string {
	const imp = (on: boolean) => `<span class="imp ${on ? 'imp-on' : 'imp-off'}" aria-hidden="true"></span>`;
	const item = (text: string, on: boolean, n = 1) =>
		`<li class="imp-item${on ? '' : ' imp-next'}"><span class="imp-marks">${imp(on).repeat(n)}</span><span class="imp-text">${text}<span class="sr"> (${on ? 'today' : 'next'})</span></span></li>`;
	return (
		`<figure class="progress">` +
		`<figcaption class="progress-head"><span class="chart-title">${esc(title)}</span>` +
		`<span class="chart-key">${imp(true)}today${imp(false)}next</span></figcaption>` +
		`<ul class="imp-list">` +
		done.map((t, i) => item(t, true, i === 0 ? count : 1)).join('') +
		next.map((t) => item(t, false)).join('') +
		`</ul>` +
		`</figure>`
	);
}

/** The art's file size in pixels: shown at half of it, so one of the scene's art pixels is as large as in the opening. */
const ART_SIZE = [1480, 520] as const;

/**
 * A piece of the world as art: a crop of the scene "First fire" (static/brand/world/<name>-day.webp and -night.webp,
 * rendered by scripts/hero-shot.ts; the README's "Home page and charter" has the command for each). The day render
 * shows on the light page, the night render (the same place by firelight) where the reader's system is dark.
 */
function renderArt(name: string, href: (p: string) => string, cls = ''): string {
	return (
		`<picture class="art${cls ? ` ${cls}` : ''}">` +
		`<source media="(prefers-color-scheme: dark)" srcset="${esc(href(`/brand/world/${name}-night.webp`))}" />` +
		`<img src="${esc(href(`/brand/world/${name}-day.webp`))}" width="${ART_SIZE[0]}" height="${ART_SIZE[1]}" alt="" loading="lazy" decoding="async" />` +
		`</picture>`
	);
}

/**
 * One entry of the manual: its number, a short HUD label beside it, a title, one or two sentences, at most three short
 * points, and its figure: a piece of the world (`art`, see renderArt) with the plate (`visual`) set into its foot.
 * Words take five of the page's twelve columns, the figure seven, the same way in every entry. An entry that is not
 * built yet is a card under "Coming next" (`next`; see renderNextCard).
 */
type Section = {
	id: string;
	no: string;
	label: string;
	title: string;
	lede: string;
	points?: string[];
	art?: string;
	visual?: string;
	next?: boolean;
};

const FOOTNOTE_MARK = `<a class="lnk sup" href="#note-1" data-tip="note-1" aria-label="Footnote 1">1</a>`;

const sectionHead = (s: Section) =>
	`<p class="view-head"><span class="view-no" aria-hidden="true">${s.no}</span>` +
	`<span class="view-meta"><span class="tag"><span class="tag-text">${esc(s.label)}</span></span></span></p>`;

const sectionPoints = (s: Section) => (s.points?.length ? `<ul class="view-points">${s.points.map((x) => `<li>${x}</li>`).join('')}</ul>` : '');

function renderSection(s: Section, href: (p: string) => string): string {
	return (
		`<section class="view" id="${esc(s.id)}">` +
		`<div class="view-text">` +
		sectionHead(s) +
		`<h2 class="view-title"><a class="lnk" href="#${esc(s.id)}">${s.title}</a></h2>` +
		`<p class="view-lede">${s.lede}</p>` +
		sectionPoints(s) +
		`</div>` +
		`<div class="view-fig${s.art ? '' : ' view-fig-bare'}">${s.art ? renderArt(s.art, href) : ''}${s.visual ?? ''}</div>` +
		`</section>`
	);
}

/** An entry that is not built yet, as a card: dashed, its number dithered. Two stand side by side under "Coming next". */
function renderNextCard(s: Section, href: (p: string) => string): string {
	return (
		`<article class="ncard view-next" id="${esc(s.id)}">` +
		(s.art ? renderArt(s.art, href, 'ncard-art') : '') +
		`<div class="ncard-in">` +
		sectionHead(s) +
		`<h3 class="view-title ncard-title"><a class="lnk" href="#${esc(s.id)}">${s.title}</a></h3>` +
		`<p class="view-lede">${s.lede}</p>` +
		sectionPoints(s) +
		(s.visual ?? '') +
		`</div>` +
		`</article>`
	);
}

/**
 * The film's entry is off the page while the film is remade (its poster is the old film's). `true` puts it back
 * after the manual, as it was. While `false` the entry is still in the page with the `hidden` attribute: the reader
 * does not see or reach it, and the player, the film's JSON block, `#watch` and `?film-render` (the film lane's
 * scripts/film-shots.ts and film-render.ts open the page with them) keep working.
 */
const FILM_ENTRY = false;

/**
 * The film's entry: a still of the film on an old monitor, its label under the screen; the whole is the play button.
 * client/home.ts loads the player (dist/js/film.js) when it is hovered or pressed and removes the entry where the
 * browser has neither WebGPU nor the video; the page reads the same without it. Hovered or focused, home.ts puts a
 * canvas after the still, `canvas.fp-live`, that draws the film's first place live (`.fp-on` while it has a picture).
 *
 * When the film has been rendered to video (static/film/trailer.mp4 and, beside it, trailer.webm; see
 * scripts/film-render.ts), the button names them in `data-video` and `data-video-webm`: a browser without WebGPU then
 * keeps the entry and plays the video.
 */
function renderFilmPoster(repoRoot: string, film: FilmScript, href: (p: string) => string): string {
	const video = (file: string, attr: string) => (existsSync(path.join(repoRoot, 'site/static/film', file)) ? ` ${attr}="${esc(href(`/film/${file}`))}"` : '');
	const mp4 = video('trailer.mp4', 'data-video');
	return (
		`<div class="film-wrap" data-film-wrap>` +
		`<button type="button" class="film-poster" data-film="${esc(href('/js/film.js'))}"${mp4}${mp4 ? video('trailer.webm', 'data-video-webm') : ''} data-track="film-play" aria-label="Play the film: blaze in ${film.chapters.length} interactive chapters">` +
		`<span class="fp-frame">` +
		`<img class="fp-img" src="${esc(href('/film/poster.jpg'))}" width="1600" height="900" alt="" loading="lazy" decoding="async" />` +
		`<span class="fp-play" aria-hidden="true">${px('px-play', 20, 36)}</span>` +
		`</span>` +
		`<span class="fp-text"><span class="fp-title">Watch blaze work</span><span class="fp-sub">${film.chapters.length} interactive chapters · sound on</span></span>` +
		`</button>` +
		`</div>`
	);
}

/**
 * The top line both pages share: the logo (the pixel flame and "blaze" in the pixel face) with who is behind it, and
 * the links as small HUD chips. On `/` it lies over the scene with no strip behind it; `here` marks the current page.
 */
/**
 * The scene's sound key (client/lib/hero/ear.ts drives every `button.print-sound` on the page: `aria-pressed`): a
 * speaker, crossed while off, with waves while on. It stands twice, as the last key of the side rail and as a chip in
 * the top row for windows without the rail; the sheet shows one of them, and only once the scene is live.
 */
const soundKey = (cls: string, inner: (icon: string) => string = (icon) => icon) =>
	`<button class="print-sound ${cls}" type="button" aria-pressed="false" aria-label="Sound" data-tip="sound">` +
	inner(
		`<svg class="print-sound-icon" viewBox="0 0 12 10" width="24" height="20" aria-hidden="true" shape-rendering="crispEdges"><path class="print-sound-box" d="M1 3h2v4H1zM3 3h1V2h1V1h1v8H5V8H4V7H3z"/><path class="print-sound-waves" d="M8 4h1v2H8zM9 2h1v1H9zM10 3h1v4h-1zM9 7h1v1H9z"/><path class="print-sound-cross" d="M8 3h1v1H8zM9 4h1v2H9zM10 3h1v1h-1zM8 6h1v1H8zM10 6h1v1h-1z"/></svg>`,
	) +
	`</button>`;

/**
 * Ambient felt-piano toggle (client/lib/ambient-piano.ts drives every `button.piano-toggle` on the page):
 * a crisp pixel eighth note on the same 12x10 grid as `soundKey`, with a subtle glowing pixel pulse while playing
 * and a tiny mute cross when explicitly muted.
 */
const pianoKey = (cls: string, tip: 'data-tip' | 'title', inner: (icon: string) => string = (icon) => icon) =>
	`<button class="piano-toggle ${cls}" type="button" aria-pressed="false" data-piano-state="idle" aria-label="Ambient felt piano · Click to play"${tip === 'data-tip' ? ' data-tip="piano"' : ' title="Ambient felt piano · Click to play"'}>` +
	inner(
		`<svg class="piano-icon" viewBox="0 0 12 10" width="24" height="20" aria-hidden="true" shape-rendering="crispEdges"><path class="piano-note" d="M4 1h5v1H4zM4 2h1v5H4zM8 2h1v2H8zM2 6h3v1H2zM1 7h4v2H1zM2 9h2v1H2z"/><path class="piano-pulse" d="M9 7h2v2H9z"/><path class="piano-cross" d="M8 6h1v1H8zM9 7h1v1H9zM10 8h1v1h-1zM10 6h1v1h-1zM8 8h1v1H8z"/></svg>`,
	) +
	`</button>`;

function renderBar(href: (p: string) => string, ycSvg: string, here: 'home' | 'charter'): string {
	const charter =
		here === 'charter'
			? `<a class="lnk hud-chip lnk-here" href="${esc(href('/charter'))}" aria-current="page">Charter</a>`
			: `<a class="lnk hud-chip" href="${esc(href('/charter'))}">Charter</a>`;
	return `<header class="bar">
    <div class="bar-left">
      <a class="logo wordmark lnk" href="${esc(href('/'))}">${flame(3, 'logo-flame')}<span class="logo-word">blaze</span></a>
      <span class="bar-by">
        <span class="by-ix"><span class="by-word" aria-hidden="true">by</span><a class="brand-ix lnk" href="https://ix.dev" aria-label="Indexable" title="Indexable">${IX_MARK_SVG}</a></span>
        <span class="backed"><a class="lnk" href="https://www.ycombinator.com" target="_blank" rel="noopener noreferrer"><span class="ico" aria-hidden="true">${ycSvg}</span>Backed by Y Combinator</a></span>
      </span>
    </div>
    <nav class="bar-links" aria-label="Primary">
      ${charter}
      <a class="lnk hud-chip" href="https://github.com/indexable-inc/blaze" target="_blank" rel="noopener noreferrer">GitHub<span class="chip-ext" aria-hidden="true">↗</span></a>${here === 'home' ? `\n      ${soundKey('hud-chip bar-sound')}` : ''}
      ${pianoKey('hud-chip bar-piano', here === 'home' ? 'data-tip' : 'title')}
    </nav>
  </header>`;
}

/**
 * The opening picture's still, asked for before anything else: it is the page's first picture and stands in for the
 * scene until the scene's first frame (client/lib/hero/mount.ts), so it is fetched first and at high priority, the
 * phone's or the wide one as the `<picture>` below picks (the same media query). The scene's script is asked for
 * at the end of the head (`modulepreload`), so it loads while the page does rather than after home.js has run.
 * scripts/hero-startup-check.ts measures both and fails without them.
 */
function stillFirst(opening: (p: string) => string): string {
	const phone = '(max-width: 700px)';
	return `<link rel="preload" href="${esc(opening('/brand/first-fire-phone.webp'))}" as="image" type="image/webp" media="${phone}" fetchpriority="high" />
<link rel="preload" href="${esc(opening('/brand/first-fire.webp'))}" as="image" type="image/webp" media="not all and ${phone}" fetchpriority="high" />
<link rel="preload" href="${esc(opening(OPENING_STATE))}" as="fetch" crossorigin />`;
}
/** The record of the opening's simulation (scripts/pictures.ts `first-fire-state`): the scene restores it instead of walking the story to the still's moment. */
const OPENING_STATE = '/brand/first-fire.sim';

/** What both pages' heads share after their titles: the faces to fetch early (the pixel face sets the logo; `title` adds the home title's face) and the sheet. */
function headAssets(href: (p: string) => string, title: boolean): string {
	const jersey = title
		? `<link rel="preload" href="${esc(href('/fonts/Jersey10-Regular-subset.woff2'))}" as="font" type="font/woff2" crossorigin />
<link rel="preload" href="${esc(href('/fonts/Jersey15-Regular-subset.woff2'))}" as="font" type="font/woff2" media="(max-resolution: 1.49dppx)" crossorigin />
`
		: '';
	return `${jersey}<link rel="preload" href="${esc(href('/fonts/InterVariable-latin.woff2'))}" as="font" type="font/woff2" crossorigin />
<link rel="preload" href="${esc(href('/fonts/BerkeleyMono-Variable.woff2'))}" as="font" type="font/woff2" crossorigin />
<link rel="preload" href="${esc(href('/fonts/DepartureMono-Regular-subset.woff2'))}" as="font" type="font/woff2" crossorigin />
<link rel="stylesheet" href="${esc(href('/blaze-home.css'))}" />`;
}

/**
 * The home page. `immutable(p)` names the file at site path `p` by its bytes (gen/build.ts): the opening's files
 * (the stills, the scene's script, its record, the page's script) are asked for so, and a later visit has them all.
 */
export function renderHomeHtml(repoRoot: string, base: string, origin: string, film: FilmScript, immutable: (p: string) => string): string {
	const href = (p: string) => (p.startsWith('/') && !p.startsWith('//') ? `${base}${p}` : p);
	const opening = (p: string) => href(immutable(p));

	const ycSvg = loadAssetSvg(repoRoot, 'yc.svg');
	const signatureSvg = loadAssetSvg(repoRoot, 'signature.svg');

	const code = (inner: string) => `<code class="chip">${inner}</code>`;
	const kw = (t: string) => `<span class="c-kw">${t}</span>`;
	const ty = (t: string) => `<span class="c-ty">${t}</span>`;
	const cm = (t: string) => `<span class="c-cm">${t}</span>`;

	/** The manual, in the order a visitor needs it; the last two are not built yet and stand as cards under "Coming next". */
	const sections: Section[] = [
		{
			id: 'instant',
			no: '01',
			label: 'Instant',
			title: 'Edit one function. Rebuild only what changed.',
			lede: 'blaze tracks what every function and test depends on, so an edit recompiles and reruns only what it touched.',
			points: [
				`${code('blaze test')} skips every test your edit cannot affect, so large suites answer in milliseconds.`,
				'Dev builds stay fast with profiles saved across runs. Release builds are standalone native binaries.',
				'blaze owns every step from source to machine code.',
			],
			art: 'tapes',
			visual: renderRebuildSchematic(),
		},
		{
			id: 'drop-in',
			no: '02',
			label: 'Drop-in',
			title: 'Works on the Rust you already have.',
			lede: 'Point blaze at any Cargo workspace. Your crates, dependencies and flags work unchanged.',
			points: [
				`${code('blaze {build,run,test,check}')} takes the same flags as Cargo.`,
				'blaze already builds, checks, tests and ships itself, with no cargo or rustc.',
				`Open source under Apache-2.0, governed by a public <a class="lnk-u" href="${esc(href('/charter'))}">Charter</a> with a machine-checked specification.`,
			],
			art: 'crates',
			visual: renderCommandsPlate(),
		},
		{
			id: 'why',
			no: '03',
			label: 'Why Rust',
			title: 'Rust catches the mistakes AI makes.',
			lede: 'Rust runs at native speed, and its compiler rejects whole classes of bugs before the code runs. blaze removes the wait, so one language can do everything.',
			points: [
				`Short, precise errors and auto-fixing lints (${code('blaze-lint')}, ${code('astlog')}) let coding agents iterate in milliseconds.`,
			],
			visual: renderTradeoffCard(),
		},
		{
			id: 'disk',
			no: '04',
			label: 'Disk and sandbox',
			title: 'Small on disk. Sandboxed by default.',
			lede: `Every checkout of a project shares one build store that cleans itself, in place of a full ${code('target/')} folder each.`,
			points: [
				'Build scripts and proc macros run in a sandbox: no access to your files, the OS or the network.',
				'Deterministic simulation replays a whole test run from one seed, so a failure reproduces every time.',
				'Next: build scripts that call C compilers run in a small virtual machine.',
			],
			art: 'barrels',
			visual: renderDiskSchematic(),
		},
		{
			id: 'opt-in',
			no: '05',
			label: 'Opt-in',
			title: 'Opt in to more, one piece at a time.',
			lede: 'Standard Rust keeps working. When you want stricter checks or a bigger library, add them where you need them.',
			points: [
				`Types that catch more: linear types, value ranges (${code('u32 is 0..=100')}) and union errors (${code('ErrA | ErrB')}).`,
				`One library, ${code('bstd')}, for HTTP/3, CLIs, UI, data formats and post-quantum crypto, next to ${code('std')}.`,
				'Programs name what they may touch. This one can print and read one folder, nothing else.',
			],
			art: 'terminal',
			visual: renderCodeCard([
				`${kw('fn')} main(out: ${ty('Out')}, dir: ${ty('Dir')}&lt;${ty('ReadOnly')}&gt;) {`,
				`    ${cm('// may print and read one folder')}`,
				`}`,
			]),
		},
		{
			id: 'verified',
			no: '06',
			label: 'Proofs',
			next: true,
			title: 'Proofs checked inside the compiler.',
			lede: 'blaze embeds the Lean 4 proof checker, so proofs about your code are checked as part of the build.',
			points: [
				'Today it checks six core language-safety theorems, and that its optimizations preserve behavior.',
				`Next: proofs that every ${code('unsafe')} block stays in bounds, and guarantees you state about your own code.`,
			],
			art: 'gauges',
			visual: renderProgressList(
				'Checked in the build',
				['Six core language-safety theorems', 'Optimizations preserve behavior'],
				[`Every ${code('unsafe')} block stays in bounds`, 'Guarantees you state about your own code'],
				6,
			),
		},
		{
			id: 'gpu',
			no: '07',
			label: 'GPUs',
			next: true,
			title: 'One language, from CPU to GPU.',
			lede: 'Write GPU kernels and shaders in plain Rust, next to the rest of your app.',
			points: [
				`${code('#[gpu::kernel]')} compiles to Metal and WebGPU today, checked against a CPU reference.`,
				'Next: Vulkan, the Apple Neural Engine, bare metal and minimal VMs from the same code. <a class="lnk-u" href="https://github.com/indexable-inc/blaze/tree/main/docs/future/gpu">Read the plan</a>',
			],
			art: 'furnace',
			visual: renderProgressList('Where one kernel runs', ['Metal', 'WebGPU'], ['Vulkan', 'Apple Neural Engine', 'Bare metal', 'Minimal VMs']),
		},
	];

	/** The first entry that is not built yet: from it on the entries are the cards under "Coming next". */
	const comingNext = sections.findIndex((x) => x.next);
	const isNext = (i: number) => comingNext >= 0 && i >= comingNext;
	const built = sections.filter((x) => !x.next);
	const unbuilt = sections.filter((x) => x.next);

	/**
	 * The install command: one line on a dark plate, and the line is the control. In the HTML it is only text (select
	 * it and copy it); client/home.ts makes the plate a button (click, tap, Enter, Space or C), shows the hint at its
	 * end (the copy mark and "Copy"; the key C beside it when the keyboard brought the focus) and, after a copy, says
	 * so in the plate for two seconds and to screen readers. Under it, one quiet line: the repository on GitHub and its
	 * stars (client/home.ts puts the live count in `[data-gh-stars]`; the built-in one is the count when the site was
	 * built). It stands twice, in the opening and in the ending; `where` tells the two apart in analytics.
	 */
	const INSTALL = 'curl -fsSL https://ix.dev/blaze | sh';
	const renderInstall = (where: 'top' | 'end') =>
		`<div class="install">
        <code class="cmd" data-copy="${esc(INSTALL)}" data-track="${where === 'top' ? 'copy-install' : 'copy-install-end'}"><span class="cmd-text"><span class="cmd-prompt" aria-hidden="true">$ </span>${esc(INSTALL)}</span><span class="cmd-hint" aria-hidden="true" hidden><kbd class="cmd-key">C</kbd>${px('px-copy', 16, 18, 'cmd-mark')}<span class="cmd-label">Copy</span></span><span class="cmd-done" aria-hidden="true">Copied. Paste it in a terminal.</span></code>
        <span class="sr" role="status" data-cmd-said></span>
        <a class="repo" data-track="${where === 'top' ? 'github-card' : 'github-card-end'}" href="${esc(githubJson.html_url)}" target="_blank" rel="noopener noreferrer" data-gh-endpoint="${esc(href('/github.json'))}"><span class="repo-name">indexable-inc/blaze on GitHub</span><span class="sr">, </span><span class="repo-stars">${px('px-star', 18, 18, 'repo-star')}<span data-gh-stars>${githubJson.stars.toLocaleString('en-US')}</span><span class="sr"> stars</span></span></a>
      </div>`;

	const canonical = origin ? `<link rel="canonical" href="${esc(origin + base + '/')}" />\n` : '';
	const ogImage = origin ? `${origin}${base}/og.png` : href('/og.png');
	// The link preview's loop (scripts/og-video.ts): og.png alive, played inline by iMessage, Discord and Facebook. Its
	// URL names its bytes (`?v=`): a crawler that kept the last one fetches the new one. Below, twitter:card comes
	// before og:type: Discord takes the last layout tag, and only `video.other` gives its inline player (X reads
	// twitter:card wherever it is).
	const ogMp4 = readFileSync(path.join(repoRoot, 'site/static/og.mp4'));
	const ogVideo = `${origin ? `${origin}${base}/og.mp4` : href('/og.mp4')}?v=${createHash('sha256').update(ogMp4).digest('hex').slice(0, 12)}`;
	const headline = 'The Rust compiler built for AI agents.';
	const pageTitle = 'blaze: the Rust compiler built for AI agents';
	const description =
		'blaze rebuilds your edits in milliseconds, so an agent can check every change it makes. It is a drop-in: your existing Rust projects work unchanged.';

	const shareUrl =
		'https://x.com/intent/tweet?' +
		new URLSearchParams({
			text: 'blaze is a Rust compiler built for AI agents. It rebuilds Rust edits in milliseconds (helix 6.84s -> 82ms, bevy 22.8s -> 884ms) and already self-hosts without rustc or cargo.',
			url: 'https://ix.dev/blaze/',
		}).toString();

	/**
	 * The side rail, in the page's order: the flame for the top, a check for the proof, a dot for what people say, the
	 * seven numbers, and a cursor for the ending, each with its label.
	 */
	const railLink = (id: string, mark: string, label: string, cls = '') =>
		`<a class="rail-link${cls}" href="#${id}" data-rail="${id}">${mark}<span class="rail-label">${esc(label)}</span></a>`;
	const railMark = (inner: string, cls = '') => `<span class="rail-no${cls}" aria-hidden="true">${inner}</span>`;
	const railSep = `<span class="rail-sep" aria-hidden="true"></span>`;
	const rail =
		railLink('top', railMark(flame(1)), 'Overview', ' rail-here') +
		railLink('proof', railMark(px('px-ok', 14, 12)), 'Proof') +
		railLink('community-heading', railMark('', ' rail-dot'), 'Community') +
		railSep +
		sections
			.map(
				(s, i) =>
					(i === comingNext ? railSep : '') +
					railLink(s.id, railMark(String(i + 1)), isNext(i) ? `Coming next: ${s.label}` : s.label, isNext(i) ? ' rail-next' : ''),
			)
			.join('') +
		railSep +
		railLink('install', railMark(px('px-play', 5, 9)), 'Install') +
		railSep +
		soundKey('rail-sound', (icon) => railMark(icon)) +
		pianoKey('rail-piano', 'data-tip', (icon) => railMark(icon));

	/** The manual's contents: the seven entries as a menu. */
	const contents = sections
		.map(
			(s, i) =>
				`<a class="ci${isNext(i) ? ' ci-next' : ''}" href="#${s.id}" data-track="view-${s.id}"><span class="ci-no" aria-hidden="true">${s.no}</span><span class="ci-label">${esc(s.label)}</span>${px('px-play', 5, 9, 'ci-go')}</a>`,
		)
		.join('');

	/** The film's entry (see FILM_ENTRY): after the manual when it is on; in the page but hidden when it is off. */
	const filmEntry = `<section class="film-entry" aria-label="The film"${FILM_ENTRY ? '' : ' hidden'}>
    ${dither()}
    ${renderFilmPoster(repoRoot, film, href)}
  </section>`;

	return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<meta name="color-scheme" content="light dark" />
<meta name="theme-color" content="#121713" />
<title>${esc(pageTitle)}</title>
<link rel="icon" href="${esc(href('/brand/favicon.ico'))}" sizes="32x32" />
<link rel="icon" type="image/svg+xml" href="${esc(href('/brand/blaze-icon-dark.svg'))}" />
<link rel="apple-touch-icon" href="${esc(href('/brand/blaze-icon-dark-180.png'))}" />
<meta name="description" content="${esc(description)}" />
<meta name="twitter:card" content="summary_large_image" />
${canonical}<meta property="og:type" content="video.other" />
<meta property="og:site_name" content="blaze" />
<meta property="og:title" content="${esc(pageTitle)}" />
<meta property="og:description" content="${esc(description)}" />
<meta property="og:url" content="${esc(origin + base + '/')}" />
<meta property="og:image" content="${esc(ogImage)}" />
<meta property="og:image:width" content="1200" />
<meta property="og:image:height" content="630" />
<meta property="og:video" content="${esc(ogVideo)}" />
<meta property="og:video:secure_url" content="${esc(ogVideo)}" />
<meta property="og:video:type" content="video/mp4" />
<meta property="og:video:width" content="1200" />
<meta property="og:video:height" content="630" />
<meta name="twitter:title" content="${esc(pageTitle)}" />
<meta name="twitter:description" content="${esc(description)}" />
<meta name="twitter:image" content="${esc(ogImage)}" />
${stillFirst(opening)}
${headAssets(href, true)}
<script type="module" src="${esc(opening('/js/home.js'))}"></script>
<link rel="modulepreload" href="${esc(opening('/js/hero.js'))}" />
</head>
<body class="home">
${renderDefs()}
<main class="page-home" data-events="${esc(href('/e'))}" data-piano="${esc(opening('/js/piano.js'))}">
  <nav class="rail-toc" aria-label="On this page">${rail}</nav>

  <section class="hero machine" id="top">
    ${renderBar(href, ycSvg, 'home')}
    <figure class="print" data-hero="${esc(opening('/js/hero.js'))}" data-igniter="${esc(href('/sound/igniter.wav'))}" data-thorn="${esc(href('/sound/thorn.wav'))}" data-squirrel="${esc(href('/sound/squirrel.wav'))}" data-hero-state="${esc(opening(OPENING_STATE))}">
      <picture class="print-still">
        <source media="(max-width: 700px)" srcset="${esc(opening('/brand/first-fire-phone.webp'))}" width="400" height="500" />
        <img src="${esc(opening('/brand/first-fire.webp'))}" width="1200" height="675" fetchpriority="high" alt="An isometric pixel-art scene: in an overgrown clearing a small robot types at an old terminal wired to a huge sleeping furnace-engine covered in vines. A little fox with a flame on its tail sits beside it." />
      </picture>
      <canvas class="print-live" aria-hidden="true"></canvas>
      <span class="print-shade" aria-hidden="true"></span>
    </figure>
    ${dither('dither-hero', 'page')}
    <div class="hero-words">
      <h1 class="title"><span data-ab="hero-title">${headline}</span></h1>
      <p class="hero-sub" data-ab="hero-sub">${description}</p>
      <div class="hero-dock">
        ${renderInstall('top')}
        <nav class="paths" aria-label="Start here">
          <a class="path path-on" href="#drop-in" data-track="path-rust">${px('px-play', 10, 18, 'path-cur')}I write Rust</a>
          <a class="path" href="#why" data-track="path-new">${px('px-play', 10, 18, 'path-cur')}I write Python, Go or TypeScript</a>        </nav>
      </div>
    </div>
  </section>

  <div class="page">
  ${renderScoreboard(SPEED_ROWS, SPEED_NOTE, SPEED_FIRST)}
  <p class="note" id="note-1"><span class="sup">1</span> Not instant. Really f<span class="scramble" aria-hidden="true">****</span><span class="sr">ucki</span>ng fast.</p>

  <section class="community" aria-labelledby="community-heading">
    <div class="community-head">
      <h2 class="row-title" id="community-heading">What people are saying</h2>
      <span class="community-acts">
        <button type="button" class="hud-chip mq-btn mq-prev" data-mq="-1" aria-label="Earlier posts" hidden>${px('px-play', 5, 9)}</button>
        <button type="button" class="hud-chip mq-btn" data-mq="1" aria-label="More posts" hidden>${px('px-play', 5, 9)}</button>
        <a class="act-link hud-chip" href="${esc(shareUrl)}" target="_blank" rel="noopener noreferrer">Post on X<span class="chip-ext" aria-hidden="true">↗</span></a>
      </span>
    </div>
    <div class="marquee-bleed">
      ${renderMarqueeRow(
				[
					'2122219300132118648',
					'2125585331395444820',
					'2120847608981995608',
					'2114943458838462792',
					'2117117421412847703',
					'2125605136009466120',
					'2125354498445177293',
					'2115455303265509727',
					'2115038786069426220',
					'2127983171258237336',
					'2121693773084406159',
					'2128264225684635755',
					'2128648795261161645',
					'2125417304486003093',
				],
				href,
			)}
    </div>
  </section>

  <header class="series" id="views">
    <div class="series-head">
      <div>
        <p class="hud" aria-hidden="true">Contents</p>
        <p class="series-title">The blaze manual</p>
      </div>
      <img class="fox fox-sit" src="${esc(href('/brand/fox-sit.svg'))}" width="96" height="96" alt="" />
    </div>
    <nav class="contents" aria-label="The seven entries">${contents}</nav>
  </header>

  ${built.map((sec) => renderSection(sec, href)).join('\n  ')}

  <section class="next" id="next" aria-labelledby="next-heading">
    <header class="next-head">
      <h2 class="group-title" id="next-heading">${px('px-sprout', 36, 32, 'sprout')}Coming next</h2>
      <p class="group-line"><span class="tag tag-next">Not ready</span>Started, and not yet ready to rely on.</p>
    </header>
    <div class="next-cards">
    ${unbuilt.map((sec) => renderNextCard(sec, href)).join('\n    ')}
    </div>
  </section>

  ${filmEntry}
  </div>

  <section class="ending machine" id="install" aria-labelledby="install-heading">
    ${dither('dither-end', 'page')}
    <picture class="ending-still">
      <source media="(max-width: 700px)" srcset="${esc(href('/brand/first-fire-night-phone.webp'))}" width="400" height="500" />
      <img src="${esc(href('/brand/first-fire-night.webp'))}" width="1200" height="675" loading="lazy" decoding="async" alt="The same clearing at night, in light rain: the furnace's fire is lit and the lamp is on." />
    </picture>
    <span class="ending-shade" aria-hidden="true"></span>
    <div class="ending-words">
      <h2 class="title ending-title" id="install-heading">Install blaze</h2>
      ${renderInstall('end')}

      <div class="sign" id="sign">
        <div class="letter">
          <p class="closing">I hope you enjoy using blaze. If you have any thoughts, please reach out. I would love to work with your team.</p>
          <div class="sig-row">
            <div class="sig-svg" aria-hidden="true">${signatureSvg}</div>
            ${flame(3, 'flame-l')}
          </div>
          <p class="sign-line">Andrew Gazelka, CEO of Indexable</p>
          <p class="sign-contact">
            <a class="lnk" href="mailto:andrew@ix.dev">andrew@ix.dev</a>
            <a class="lnk" href="https://x.com/andrewgazelka" target="_blank" rel="noopener noreferrer">@andrewgazelka on X</a>
          </p>
        </div>
      </div>
    </div>
  </section>

  <footer class="footer footer-night machine">
    <div class="footer-in">
      <a class="logo foot-logo lnk" href="#top" aria-label="blaze: back to the top">${flame(2, 'logo-flame')}<span class="logo-word" aria-hidden="true">blaze</span></a>
      <span class="footer-links">
        <a class="lnk" href="${esc(href('/charter'))}">Charter</a>
        <a class="lnk" href="https://github.com/indexable-inc/blaze" target="_blank" rel="noopener noreferrer">GitHub</a>
      </span>
      <span class="footer-copy">&copy; 2026 Indexable, Inc.</span>
    </div>
  </footer>
</main>

<div class="tip-pop" id="tip-pop" hidden role="tooltip"></div>
<template data-tip-key="sound"><div>Sound: the fire, the rain and the machines. Off until you turn it on.</div></template>
<template data-tip-key="piano"><div>Ambient felt piano · Click to play</div></template>
<template data-tip-key="note-1"><div>Not instant. Really f<span class="scramble">****</span>ng fast.</div></template>
<script type="application/json" id="film-script">${filmJson(film)}</script>
</body>
</html>
`;
}

/**
 * Pure-HTML `/charter` page in the same system as `/`: one column of the same page, the shared top line, the title in
 * the pixel face with the flame beside it, a rule over each section; no install chrome.
 */
export function renderCharterHtml(repoRoot: string, base: string, origin: string): string {
	const href = (p: string) => (p.startsWith('/') && !p.startsWith('//') ? `${base}${p}` : p);
	const ycSvg = loadAssetSvg(repoRoot, 'yc.svg');

	const canonical = origin ? `<link rel="canonical" href="${esc(origin + base + '/charter')}" />\n` : '';
	const ogImage = origin ? `${origin}${base}/og.png` : href('/og.png');
	const description =
		'The blaze charter: compatibility, opt-in additions, verification, performance and targets, isolation, governance, definitions, and amendments.';

	const xref = (id: string, label: string) => `<a class="xref" href="#${id}">${esc(label)}</a>`;

	const sections: { id: string; title: string; clauses: { num: string; lead: string; text: string }[] }[] = [
		{
			id: 'compatibility',
			title: '1. Compatibility',
			clauses: [
				{
					num: '1.1',
					lead: 'Stable Rust.',
					text: `Valid ${xref('s-7-3', 'Standard Rust crates')} build with blaze and preserve their ${xref('s-7-4', 'Well-defined behavior')} across active editions, <code>std</code>, and existing Rust packages, for as long as ${xref('s-7-1', 'Upstream Rust')} remains an active ecosystem. Unspecified or undefined behavior is not guaranteed to match any other compiler.`,
				},
				{
					num: '1.2',
					lead: 'Non-breakage.',
					text: `Changes to blaze must not break supported ${xref('s-7-3', 'Standard Rust crates')}. Where a new rule or feature conflicts with supported ${xref('s-7-2', 'Stable Rust')}, it must be an ${xref('s-7-6', 'Opt-in addition')} under ${xref('s-2-1', '2.1')}.`,
				},
				{
					num: '1.3',
					lead: 'Precedence and sunset.',
					text: `While compatibility with an external Rust edition or ecosystem remains in force, it takes precedence over opt-in additions under ${xref('additions', 'Section 2')}. <mark class="hl">Support for legacy editions or ${xref('s-7-1', 'Upstream Rust')} may be retired by charter amendment</mark> under ${xref('s-8-3', '8.3')} once it no longer serves active users.`,
				},
			],
		},
		{
			id: 'additions',
			title: '2. Opt-in additions',
			clauses: [
				{
					num: '2.1',
					lead: 'Interoperability.',
					text: `${xref('s-7-6', 'Opt-in additions')} (new language features, stricter checks, and blaze’s standard library) interoperate with ${xref('s-7-3', 'Standard Rust crates')} and <code>std</code> within the same program.`,
				},
				{
					num: '2.2',
					lead: 'Evolution.',
					text: `<mark class="hl">${xref('s-7-6', 'Opt-in additions')} and ${xref('s-7-5', 'Blaze crates')} are not frozen for backwards compatibility.</mark> Any opt-in feature or blaze library API may be changed or removed when replaced by a better design, relying on automated migration to update callers while leaving Standard Rust crates unaffected under ${xref('s-1-2', '1.2')}.`,
				},
			],
		},
		{
			id: 'verification',
			title: '3. Verification',
			clauses: [
				{
					num: '3.1',
					lead: 'Mechanically checked guarantees.',
					text: `Where a property can be verified mechanically (${xref('s-7-7', 'Static checks')}, capabilities, formal proofs, deterministic tests), blaze prefers machine-checkable guarantees over conventions, comments, or human trust, regardless of whether code is authored by humans or automated systems.`,
				},
				{
					num: '3.2',
					lead: 'No required ceremony.',
					text: 'Every required annotation must enforce a checked guarantee. Optional hints and metadata remain permitted.',
				},
				{
					num: '3.3',
					lead: 'Explicit specification.',
					text: 'Language semantics are defined by a versioned, public specification and executable verification suite, not by undocumented compiler behavior.',
				},
			],
		},
		{
			id: 'performance',
			title: '4. Performance and targets',
			clauses: [
				{
					num: '4.1',
					lead: 'Compile time.',
					text: `Build work scales with the scope of the edit, not the size of the repository. Routine incremental edits complete within ${xref('s-7-8', 'Interactive latency')}.`,
				},
				{
					num: '4.2',
					lead: 'Run time.',
					text: `Release builds target the performance ceiling of the target ${xref('s-7-9', 'Compute substrate')}; <mark class="hl">${xref('s-7-7', 'Static checks')} and formal verification under ${xref('verification', 'Section 3')} must not impose runtime overhead</mark>.`,
				},
				{
					num: '4.3',
					lead: 'Target generality.',
					text: `<mark class="hl">One language targets all ${xref('s-7-9', 'Compute substrates')}</mark> (general-purpose processors, accelerators, bare metal, and future hardware architectures) rather than splitting programs across separate languages.`,
				},
			],
		},
		{
			id: 'isolation',
			title: '5. Isolation and reproducibility',
			clauses: [
				{
					num: '5.1',
					lead: 'Explicitness.',
					text: 'In blaze’s own libraries and opt-in features, dependencies, capabilities, and side effects are explicit rather than ambient.',
				},
				{
					num: '5.2',
					lead: 'Sandboxing.',
					text: `${xref('s-7-10', 'Compile-time code execution')} <mark class="hl">executes sandboxed and deterministically by default</mark>. If a sandbox cannot be established, execution fails closed rather than falling back to unsandboxed host execution. Wider host access requires explicit opt-in.`,
				},
				{
					num: '5.3',
					lead: 'Reproducible builds.',
					text: `Builds are ${xref('s-7-11', 'Hermetic builds')} by default: identical declared inputs produce identical outputs, independent of host paths, system clock, or machine state. Isolation and determinism under this section are never bypassed for compile speed under ${xref('s-4-1', '4.1')}.`,
				},
			],
		},
		{
			id: 'governance',
			title: '6. Governance',
			clauses: [
				{
					num: '6.1',
					lead: 'Stewardship.',
					text: `<mark class="hl">One lead steward holds final technical authority</mark> over the project to preserve architectural coherence and decision speed. The steward maintains a standing succession order in the ${xref('s-7-15', 'Governance record')}.`,
				},
				{
					num: '6.2',
					lead: 'Core maintainers.',
					text: `A publicly listed core of ${xref('s-7-13', 'Active core maintainers')} owns designated subsystems and advises the steward. Admitting a new core member requires concurrence of both the steward and a ${xref('s-7-14', 'majority')} of active core maintainers (or a ${xref('s-7-14', 'Supermajority')} of active core maintainers during a stewardship vacancy). Membership is held by ${xref('s-7-12', 'Natural persons')} (one vote per person, preventing automated or Sybil capture), cannot be revoked unilaterally by the steward, and lapses on prolonged inactivity so absent members cannot deadlock governance.`,
				},
				{
					num: '6.3',
					lead: 'Succession and removal.',
					text: `If the steward resigns, becomes unavailable, or materially violates this charter, a ${xref('s-7-14', 'Supermajority')} of active core maintainers may appoint a successor or remove and replace the steward. On any removal motion, the steward is recused from both the vote and the denominator.`,
				},
				{
					num: '6.4',
					lead: 'Open record and forkability.',
					text: `Proposals, technical tradeoffs, and final decisions are publicly archived in the ${xref('s-7-15', 'Governance record')}, independent of any single host. All source code remains under an OSI-approved open-source license, and no single entity may hold exclusive control over the ability to build, distribute, or fork the toolchain.`,
				},
				{
					num: '6.5',
					lead: 'Upstream alignment.',
					text: `While ${xref('s-7-1', 'Upstream Rust')} remains active and addresses the same problem, blaze aligns with upstream design and terminology where practical, subject to ${xref('s-1-3', '1.3')}.`,
				},
			],
		},
		{
			id: 'definitions',
			title: '7. Definitions',
			clauses: [
				{
					num: '7.1',
					lead: 'Upstream Rust.',
					text: 'The reference Rust language specification, standard library (<code>std</code>), and release train published by the Rust Project.',
				},
				{
					num: '7.2',
					lead: 'Stable Rust.',
					text: `The subset of ${xref('s-7-1', 'Upstream Rust')} that builds on an official stable release channel without unstable feature gates (<code>#![feature(...)]</code>) or nightly-only compiler flags.`,
				},
				{
					num: '7.3',
					lead: 'Standard Rust crate.',
					text: `A compilation unit targeting a supported edition of ${xref('s-7-2', 'Stable Rust')} without opting into blaze-specific language features or libraries.`,
				},
				{
					num: '7.4',
					lead: 'Well-defined behavior.',
					text: 'Program execution whose observable output is uniquely determined by the language specification, excluding undefined behavior, unspecified memory layout, hash randomization, and platform-specific timing.',
				},
				{
					num: '7.5',
					lead: 'Blaze crate.',
					text: `A compilation unit that opts into blaze-specific language features, stricter static checks, or blaze’s standard library under ${xref('additions', 'Section 2')}.`,
				},
				{
					num: '7.6',
					lead: 'Opt-in addition.',
					text: `Any syntax, semantic rule, check, or library API provided by blaze that activates only when explicitly enabled by a crate or build configuration and has zero effect on ${xref('s-7-3', 'Standard Rust crates')}.`,
				},
				{
					num: '7.7',
					lead: 'Static check.',
					text: 'A mechanical verification pass (type checking, capability checking, borrow checking, or formal proof checking) executed before program execution that rejects invalid programs without inserting runtime instrumentation into release binaries.',
				},
				{
					num: '7.8',
					lead: 'Interactive latency.',
					text: 'Compile-to-result latency bounded by the syntactic and semantic delta of an edit rather than total repository size, targeting sub-second feedback on routine edits.',
				},
				{
					num: '7.9',
					lead: 'Compute substrate.',
					text: 'Any physical or virtual execution target capable of running compiled programs, including general-purpose CPUs, GPUs, neural or domain-specific accelerators, bare-metal firmware, and future hardware architectures.',
				},
				{
					num: '7.10',
					lead: 'Compile-time code execution.',
					text: 'Any user-supplied or third-party code run by the build system prior to or during compilation, including build scripts, procedural macros, and comptime evaluators.',
				},
				{
					num: '7.11',
					lead: 'Hermetic build.',
					text: 'A build whose outputs are a pure function of declared inputs (source text, dependency digests, target triple, and explicit build flags), isolated from ambient filesystem state, network access, host paths, and wall-clock time.',
				},
				{
					num: '7.12',
					lead: 'Natural person.',
					text: `A living human individual with a unique public cryptographic identity in the ${xref('s-7-15', 'Governance record')}, holding at most one vote to prevent automated or Sybil capture.`,
				},
				{
					num: '7.13',
					lead: 'Active core maintainer.',
					text: `A ${xref('s-7-12', 'Natural person')} listed in the ${xref('s-7-15', 'Governance record')} who holds designated subsystem ownership and has not lapsed under the published inactivity threshold.`,
				},
				{
					num: '7.14',
					lead: 'Supermajority and majority.',
					text: `A Supermajority is at least two-thirds (<code>&ge; 2/3</code>) of all ${xref('s-7-13', 'Active core maintainers')}, and a majority is strictly more than half (<code>&gt; 1/2</code>), in each case requiring at least one active core maintainer (preventing vacuous zero-of-zero votes). Inactivity, unavailability, and public notice periods are fixed in the ${xref('s-7-15', 'Governance record')}, may be changed only by the amendment procedure in ${xref('s-8-3', '8.3')}, and never apply retroactively to alter a pending vote.`,
				},
				{
					num: '7.15',
					lead: 'Governance record.',
					text: `The publicly archived, cryptographically signed, host-independent ledger of ${xref('s-7-13', 'Active core maintainers')}, the steward’s succession order, published thresholds, technical decisions, and charter amendments.`,
				},
			],
		},
		{
			id: 'charter',
			title: '8. This charter',
			clauses: [
				{
					num: '8.1',
					lead: 'Scope.',
					text: 'This charter establishes binding general principles, not roadmaps, release versions, or implementation details.',
				},
				{
					num: '8.2',
					lead: 'Style.',
					text: 'Written in dry, direct prose without metaphors, promotional language, or self-explanation.',
				},
				{
					num: '8.3',
					lead: 'Amendments.',
					text: `This charter is amended in the open only when a governing principle changes, following the public notice period in the ${xref('s-7-15', 'Governance record')}. <mark class="hl">Amendments require the concurrence of both the steward and a ${xref('s-7-14', 'Supermajority')} of active core maintainers</mark>, or a Supermajority of active core maintainers alone during a stewardship vacancy. Before a core is first constituted, the steward exercises amendment authority temporarily; once active subsystem maintainers exist, a core must be constituted, and once constituted it cannot be dissolved to restore unilateral amendment authority.`,
				},
				{
					num: '8.4',
					lead: 'Authoritative text.',
					text: 'This charter is maintained in Lean 4 alongside this prose summary. <mark class="hl">Where the prose and the formal Lean 4 specification diverge, the Lean 4 specification governs.</mark>',
				},
			],
		},
	];

	const tocHtml =
		`<nav class="charter-toc" aria-label="Charter sections">` +
		sections
			.map((s) => {
				const dot = s.title.indexOf('. ');
				const num = dot >= 0 ? s.title.slice(0, dot) : '';
				const name = dot >= 0 ? s.title.slice(dot + 2) : s.title;
				return `<a class="ctoc-item" href="#${esc(s.id)}"><span class="ctoc-num">${esc(num)}</span><span>${esc(name)}</span></a>`;
			})
			.join('') +
		`</nav>`;

	const bodyHtml = sections
		.map(
			(s) =>
				`<section class="sec sec-prose" id="${esc(s.id)}">` +
				`<h2 class="sec-title"><a class="lnk" href="#${esc(s.id)}">${esc(s.title)}</a></h2>` +
				`<div class="clauses">` +
				s.clauses
					.map((c) => {
						const cid = `s-${c.num.replace('.', '-')}`;
						return `<p class="clause" id="${cid}"><a class="clause-num" href="#${cid}">${esc(c.num)}</a><span><strong>${esc(c.lead)}</strong> ${c.text}</span></p>`;
					})
					.join('') +
				`</div>` +
				`</section>`,
		)
		.join('\n');

	const highlightLean = (src: string) =>
		src
			.split('\n')
			.map((line) => {
				const cmIdx = line.indexOf('--');
				const codePart = cmIdx >= 0 ? line.slice(0, cmIdx) : line;
				const cmPart = cmIdx >= 0 ? line.slice(cmIdx) : '';
				const hiCode = esc(codePart)
					.replace(
						/\b(namespace|end|structure|inductive|def|axiom|theorem|opaque|where|by|if|then|else|let|in|intro|exact|simp|at|match|with|some|none|true|false)\b/g,
						'<span class="ln-kw">$1</span>',
					)
					.replace(
						/\b(Prop|Type|Nat|Bool|List|Option|RustProject|Edition|FeatureGate|Substrate|Compiler|BuildInput|BuildOutput|Spec|PublicKey|Crate|NaturalPerson|GovState)\b/g,
						'<span class="ln-ty">$1</span>',
					)
					.replace(/(∀|∃|→|↔|∧|∨|¬|≤|≥|≠)/g, '<span class="ln-op">$1</span>');
				const hiCm = cmPart ? `<span class="ln-cm">${esc(cmPart)}</span>` : '';
				return hiCode + hiCm;
			})
			.join('\n');

	const leanCharter = readFileSync(path.join(repoRoot, 'site/content/charter.lean'), 'utf8').trim();

	return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<meta name="color-scheme" content="light dark" />
<meta name="theme-color" media="(prefers-color-scheme: light)" content="#f0ebdd" />
<meta name="theme-color" media="(prefers-color-scheme: dark)" content="#121713" />
<title>blaze Charter</title>
<link rel="icon" href="${esc(href('/brand/favicon.ico'))}" sizes="32x32" />
<link rel="icon" type="image/svg+xml" href="${esc(href('/brand/blaze-icon-dark.svg'))}" />
<link rel="apple-touch-icon" href="${esc(href('/brand/blaze-icon-dark-180.png'))}" />
<meta name="description" content="${esc(description)}" />
${canonical}<meta property="og:type" content="article" />
<meta property="og:site_name" content="blaze" />
<meta property="og:title" content="blaze Charter" />
<meta property="og:description" content="${esc(description)}" />
<meta property="og:url" content="${esc(origin + base + '/charter')}" />
<meta property="og:image" content="${esc(ogImage)}" />
<meta name="twitter:card" content="summary_large_image" />
<meta name="twitter:title" content="blaze Charter" />
<meta name="twitter:description" content="${esc(description)}" />
<meta name="twitter:image" content="${esc(ogImage)}" />
${headAssets(href, false)}
<script type="module" src="${esc(href('/js/charter.js'))}"></script>
</head>
<body class="charter">
${renderDefs()}
<main class="page page-doc">
  ${renderBar(href, ycSvg, 'charter')}

  <section class="hero-charter">
    <div class="charter-head">
      <h1 class="title">Charter</h1>
      <div class="view-toggle" role="group" aria-label="Charter format">
        <button type="button" class="vt-btn vt-active" data-charter-view="prose" aria-pressed="true">Prose</button>
        <button type="button" class="vt-btn" data-charter-view="formal" aria-pressed="false">Lean 4</button>
      </div>
    </div>
  </section>

  <div id="charter-prose">
    ${tocHtml}
    ${bodyHtml}
  </div>

  <div id="charter-formal" class="formal-wrap" hidden>
    <p class="formal-note">Authoritative formal specification of the charter in Lean 4 (<a class="xref" href="https://github.com/indexable-inc/blaze/blob/main/site/content/charter.lean" target="_blank" rel="noopener noreferrer">charter.lean</a>), including machine-checked proofs of the anti-packing, anti-coup, and core-irreversibility invariants.</p>
    <pre class="formal-pre"><code>${highlightLean(leanCharter)}</code></pre>
  </div>

  <footer class="footer">
    ${dither('dither-foot')}
    <span class="footer-links">
      <a class="lnk" href="${esc(href('/'))}">← blaze</a>
    </span>
    <span class="footer-copy">&copy; 2026 Indexable, Inc.</span>
  </footer>
</main>
<div class="tip-pop" id="charter-tip" hidden role="tooltip"></div>
</body>
</html>
`;
}

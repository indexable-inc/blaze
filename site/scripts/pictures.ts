/**
 * The pictures the site ships that are rendered from the scene "First fire" (client/hero.ts), and the one record of
 * what each was made from: scripts/pictures.json. The generators write it as they render (scripts/hero-shot.ts
 * --brand, scripts/world-art.ts); nothing else does, and it is never edited by hand. Each entry holds the command,
 * the recipe, a digest of every input with each input's own digest, and the bytes it made. A picture is stale when
 * the digest of its inputs now differs from the one recorded, when its file is not the bytes recorded, or when a
 * picture it is made from is stale. Its inputs, exactly:
 *
 *   still  static/brand/first-fire*.webp       every file the bundle of client/hero.ts reads (Bun's metafile),
 *                                              scripts/hero-shot.ts, its recipe below
 *   state  static/brand/first-fire.sim         the same as a still's: the record of the opening's simulation
 *                                              (client/lib/hero/story.ts `opening`, gzipped), which the page restores
 *                                              instead of walking the story there; made with the stills, from the same
 *                                              inputs, so the two cannot disagree (scripts/hero-state-check.ts)
 *   art    static/brand/world/<name>-<when>.webp   the same, scripts/world-art.ts, its recipe
 *   og     static/og.png                       scripts/world-art.ts, scripts/og-card.ts, the fonts it sets, the night
 *                                              still's bytes, the logo (gen/home.ts flameSvg()'s markup), its recipe
 *   video  static/og.mp4                       the bundle's files as a still's, scripts/hero-shot.ts, scripts/og-video.ts,
 *                                              scripts/og-card.ts, the card's fonts and logo, its recipe
 *
 * Tools (Chrome, ImageMagick, bun) are not inputs: on this Mac the same inputs give the same bytes (each picture
 * rendered twice, and the 2026-12-05 stills reproduced byte for byte from the commits that made them; og.mp4's frames
 * and its x264 encode too, `bun scripts/og-video.ts --twice`). The film's
 * poster (static/film/poster.jpg) is not here: the film renderer draws it, which reads none of the scene's files.
 *
 *   bun scripts/pictures.ts                  # the check (first in check:hero): exit 1 naming each stale picture and why
 *   bun scripts/pictures.ts --json           # one JSON line per stale picture, exit 0 (site-ship reads them)
 *   bun scripts/pictures.ts --render [--only first-fire,tapes-day | --all]   # re-render the stale ones in this tree
 *
 * scripts/site-ship.ts re-renders the stale ones from the commit it ships (in the preview checkout, never the
 * working tree) and commits them on that commit before it deploys, so a stale picture cannot go out. Rendering in a
 * working tree other lanes edit puts their half-written hero files into the picture: do it only to look.
 */
import { createHash } from 'node:crypto';
import path from 'node:path';
import { exclusive, heavy, treeLock } from './heavy';

export const SITE = path.join(import.meta.dirname, '..');
/** Where the record lives, from the site's root (not under static/: it is not served). */
export const MANIFEST = 'scripts/pictures.json';

export type Still = { kind: 'still'; file: string; time: number; size: [number, number]; quality: number; phone?: true; weather?: string; fire?: true; mirror?: true };
export type Art = { kind: 'art'; file: string; time: number; at: [number, number]; zoom: number; frame: [number, number]; strip: [number, number]; quality: number };
export type Og = { kind: 'og'; file: string; size: [number, number]; still: string; fonts: string[]; after: string[] };
/**
 * The link preview's loop (scripts/og-video.ts): og.png's card over the scene alive, `size` cut from a `frame`-sized
 * render as og.png cuts its still, `fps` frames a second, in `weather` with the firebox lit and the sky's hour held at
 * `light`. Where it starts and how long it runs are chosen by the story (story.ts `at`), never named here: the
 * stretches of `length` seconds (on the story's twelfth-second steps) starting in `search` whose last `fade` seconds
 * match their first `fade` (closer than `seamMax`: the walkers' bones' entries, summed over those steps), the fox and
 * the robot both within `near` metres of the desk at each end, ranked by that and by how still the walkers are there,
 * starts `spread` seconds apart; the best `tries` are rendered in turn until one's loop point passes. Encoded with x264 at `crf`
 * (rising a step a frame to `crfEnds` at both ends, where the loop closes), `crf` raised a step at a time while the
 * file is over `budget` bytes, up to `crfMax`.
 */
export type Video = {
	kind: 'video';
	file: string;
	size: [number, number];
	frame: [number, number];
	fps: number;
	weather: 'clear' | 'drizzle';
	light: number;
	search: [number, number];
	length: [number, number];
	fade: number;
	near: number;
	seamMax: number;
	spread: number;
	tries: number;
	crf: number;
	crfEnds: number;
	crfMax: number;
	budget: number;
	fonts: string[];
};
/** The record of the opening's simulation at second `time` (the still's). */
export type State = { kind: 'state'; file: string; time: number };
export type Recipe = Still | Art | Og | Video | State;
export type Kind = Recipe['kind'];

/** The opening's pair (lossless) and the ending's night pair: in light rain at nightfall, the firebox lit. */
const STILLS: Record<string, Still> = {
	// The scene's stills at the art's own resolution (one pixel an art pixel, mount.ts FRAMES' `art`): the page enlarges
	// them unsmoothed (home.css), as the scene enlarges its own: the same picture, a quarter of the pixels to decode and
	// 15 to 25% fewer bytes (lossless; the doubled pixels had compressed well already).
	'first-fire': { kind: 'still', file: 'static/brand/first-fire.webp', time: 37.9, size: [1200, 675], quality: 1 },
	'first-fire-phone': { kind: 'still', file: 'static/brand/first-fire-phone.webp', time: 37.9, size: [400, 500], quality: 1, phone: true },
	'first-fire-night': { kind: 'still', file: 'static/brand/first-fire-night.webp', time: 44, size: [1200, 675], quality: 1, weather: 'drizzle', fire: true },
	'first-fire-night-phone': { kind: 'still', file: 'static/brand/first-fire-night-phone.webp', time: 44, size: [400, 500], quality: 1, phone: true, mirror: true, weather: 'drizzle', fire: true },
};

/** The manual's art (gen/home.ts renderArt, ART_SIZE): a 16:9 frame looking closer at a frame point (fractions from
 *  its left and top) by `zoom`, cut to its middle strip; by day (second 8 of the 72 s day) and by firelight (45). */
const ART_SPOTS: Record<string, { at: [number, number]; zoom: number }> = {
	tapes: { at: [0.455, 0.555], zoom: 3 },
	crates: { at: [0.2, 0.61], zoom: 3 },
	barrels: { at: [0.53, 0.78], zoom: 3.2 },
	terminal: { at: [0.365, 0.745], zoom: 3.4 },
	gauges: { at: [0.3, 0.34], zoom: 3.6 },
	furnace: { at: [0.33, 0.43], zoom: 2.6 },
};
const ART_TIMES = { day: 8, night: 45 } as const;
const ARTS: Record<string, Art> = Object.fromEntries(
	Object.entries(ART_SPOTS).flatMap(([name, s]) =>
		Object.entries(ART_TIMES).map(([when, time]) => [
			`${name}-${when}`,
			{ kind: 'art', file: `static/brand/world/${name}-${when}.webp`, time, at: s.at, zoom: s.zoom, frame: [1480, 832], strip: [1480, 520], quality: 0.78 } satisfies Art,
		]),
	),
);

/** The faces og.png and og.mp4's card set (scripts/og-card.ts): Inter, Departure Mono, Jersey 10. */
const OG_FONTS = ['static/fonts/InterVariable-latin.woff2', 'static/fonts/DepartureMono-Regular-subset.woff2', 'static/fonts/Jersey10-Regular-subset.woff2'];

/** Every picture, in the order they are made (og is composed from the night still, so it comes after it). */
export const PICTURES: Record<string, Recipe> = {
	...STILLS,
	'first-fire-state': { kind: 'state', file: 'static/brand/first-fire.sim', time: STILLS['first-fire']!.time },
	...ARTS,
	og: { kind: 'og', file: 'static/og.png', size: [1200, 630], still: STILLS['first-fire-night']!.file, fonts: OG_FONTS, after: ['first-fire-night'] },
	// Clear, in firelight (the hour held at og.png's second), by the desk: the robot typing, the fox at its side. Which
	// seconds is the story's to say (scripts/og-video.ts --seams lists them), as every lane's change moves them. At
	// 1200x675 the art's pixel is one of the file's, as in og.png; 24 frames a second is two a story step.
	'og-video': { kind: 'video', file: 'static/og.mp4', size: [1200, 630], frame: [1200, 675], fps: 24, weather: 'clear', light: 44, search: [100, 300], length: [5, 8], fade: 0.5, near: 2.5, seamMax: 250, spread: 1, tries: 8, crf: 28, crfEnds: 14, crfMax: 30, budget: 2_000_000, fonts: OG_FONTS },
};

export const commandOf = (name: string): string => {
	const kind = PICTURES[name]!.kind;
	return kind === 'still' || kind === 'state' ? `bun scripts/hero-shot.ts --brand ${name}` : kind === 'video' ? 'bun scripts/og-video.ts' : `bun scripts/world-art.ts --only ${name}`;
};

/** What a picture was made from, at one moment: its recipe, each input's digest, and the digest of all of it. */
export type Snap = { recipe: Recipe; inputs: Record<string, string>; digest: string };
export type Entry = Snap & { file: string; command: string; sha256: string; bytes: number };
type Manifest = Record<string, Entry>;

const sha256 = (b: Uint8Array | string) => createHash('sha256').update(b).digest('hex');

/** The files the bundle of client/hero.ts reads, from the site's root: what hero-shot.ts renders. */
async function heroFiles(root: string): Promise<string[]> {
	const r = await Bun.build({ entrypoints: [path.join(root, 'client/hero.ts')], target: 'browser', format: 'esm', metafile: true });
	if (!r.success || !r.metafile) throw new AggregateError(r.logs, `pictures: ${root}/client/hero.ts did not bundle`);
	return Object.keys(r.metafile.inputs).map((k) => path.relative(root, path.resolve(k)));
}

/** Each picture's inputs now, in the tree at `root`. Value inputs (a function's output) are named `file#value`. */
export async function snapshot(root: string, names: string[]): Promise<Record<string, Snap>> {
	for (const n of names) if (!PICTURES[n]) throw new Error(`pictures: no picture "${n}" (${Object.keys(PICTURES).join(', ')})`);
	const hero = names.some((n) => PICTURES[n]!.kind !== 'og') ? await heroFiles(root) : [];
	const cache = new Map<string, string>();
	const fileDigest = async (rel: string) => {
		let d = cache.get(rel);
		if (d === undefined) {
			const f = Bun.file(path.join(root, rel));
			d = (await f.exists()) ? sha256(new Uint8Array(await f.arrayBuffer())) : 'missing';
			cache.set(rel, d);
		}
		return d;
	};
	const out: Record<string, Snap> = {};
	for (const name of names) {
		const recipe = PICTURES[name]!;
		const files =
			recipe.kind === 'still' || recipe.kind === 'state'
				? [...hero, 'scripts/hero-shot.ts']
				: recipe.kind === 'art'
					? [...hero, 'scripts/hero-shot.ts', 'scripts/world-art.ts']
					: recipe.kind === 'video'
						? [...hero, 'scripts/hero-shot.ts', 'scripts/og-video.ts', 'scripts/og-card.ts', ...recipe.fonts]
						: ['scripts/world-art.ts', 'scripts/og-card.ts', recipe.still, ...recipe.fonts];
		const inputs: Record<string, string> = {};
		for (const f of [...new Set(files)].sort()) inputs[f] = await fileDigest(f);
		if (recipe.kind === 'og' || recipe.kind === 'video') {
			const home = (await import(path.join(root, 'gen/home.ts'))) as typeof import('../gen/home');
			inputs['gen/home.ts#flameSvg()'] = sha256(home.flameSvg());
		}
		out[name] = { recipe, inputs, digest: sha256(JSON.stringify({ recipe, inputs: Object.entries(inputs).sort(([a], [b]) => (a < b ? -1 : 1)) })) };
	}
	return out;
}

const readManifest = async (root: string): Promise<Manifest> => {
	const f = Bun.file(path.join(root, MANIFEST));
	return (await f.exists()) ? ((await f.json()) as Manifest) : {};
};

/**
 * Records pictures just rendered from the inputs `before` holds (taken before the render began). Refuses when the
 * inputs changed while rendering (another lane saved a hero file): such a picture is of no one tree.
 */
export async function record(root: string, before: Record<string, Snap>): Promise<void> {
	const names = Object.keys(before);
	const now = await snapshot(root, names);
	const moved = names.filter((n) => now[n]!.digest !== before[n]!.digest);
	if (moved.length) throw new Error(`pictures: the inputs of ${moved.join(', ')} changed while rendering; not recorded (render from a commit: site-ship does)`);
	const m = await readManifest(root);
	for (const n of names) {
		const file = PICTURES[n]!.file;
		const bytes = new Uint8Array(await Bun.file(path.join(root, file)).arrayBuffer());
		m[n] = { file, command: commandOf(n), ...before[n]!, sha256: sha256(bytes), bytes: bytes.length };
	}
	// In the table's order, so the file's diff is the pictures that changed.
	const ordered = Object.fromEntries(Object.keys(PICTURES).filter((n) => m[n]).map((n) => [n, m[n]!]));
	await Bun.write(path.join(root, MANIFEST), `${JSON.stringify(ordered, null, '\t')}\n`);
}

export type Stale = { name: string; file: string; command: string; why: string[] };

/** The stale pictures of the tree at `root`, each with why. */
export async function stale(root: string = SITE): Promise<Stale[]> {
	const names = Object.keys(PICTURES);
	const now = await snapshot(root, names);
	const m = await readManifest(root);
	const bad = new Map<string, string[]>();
	for (const n of names) {
		const e = m[n];
		const s = now[n]!;
		const why: string[] = [];
		const f = Bun.file(path.join(root, PICTURES[n]!.file));
		if (!e) why.push(`not in ${MANIFEST}`);
		else if (e.digest !== s.digest) {
			if (JSON.stringify(e.recipe) !== JSON.stringify(s.recipe)) why.push('its recipe changed (scripts/pictures.ts)');
			const keys = [...new Set([...Object.keys(e.inputs), ...Object.keys(s.inputs)])].sort();
			const changed = keys.flatMap((k) => (e.inputs[k] === s.inputs[k] ? [] : [`${k} ${e.inputs[k] === undefined ? 'new' : s.inputs[k] === undefined ? 'gone' : 'changed'}`]));
			why.push(...changed.slice(0, 6), ...(changed.length > 6 ? [`and ${changed.length - 6} more inputs`] : []));
		}
		if (!(await f.exists())) why.push('its file is missing');
		else if (e && sha256(new Uint8Array(await f.arrayBuffer())) !== e.sha256) why.push('its file is not the render recorded (written by something else)');
		if (why.length) bad.set(n, why);
	}
	// What is made from a stale picture is stale too (in table order, so a chain resolves in one pass).
	for (const n of names) {
		const r = PICTURES[n]!;
		const deps = r.kind === 'og' ? r.after.filter((d) => bad.has(d)) : [];
		if (deps.length) bad.set(n, [...(bad.get(n) ?? []), ...deps.map((d) => `${d} is stale`)]);
	}
	return [...bad].map(([name, why]) => ({ name, file: PICTURES[name]!.file, command: commandOf(name), why }));
}

/** Spawns a generator in `root` with a timeout; throws with its output's tail. */
async function generate(root: string, cmd: string[], timeoutMs: number): Promise<void> {
	const p = Bun.spawn(cmd, { cwd: root, stdout: 'inherit', stderr: 'pipe' });
	const timer = setTimeout(() => p.kill(), timeoutMs);
	const err = await new Response(p.stderr).text();
	const code = await p.exited;
	clearTimeout(timer);
	if (code !== 0) throw new Error(`pictures: ${cmd.join(' ')} exited ${code}${p.signalCode ? ` (killed after ${timeoutMs} ms)` : ''}: ${err.trim().split('\n').slice(-6).join(' | ')}`);
}

/**
 * Renders the stale pictures of the tree at `root` (or exactly `want`, stale or not), stills first, then the manual's art,
 * then og (which is made from a still), then og's loop. Returns the names rendered and the seconds each kind took.
 */
export async function render(root: string, want?: string[]): Promise<{ rendered: string[]; seconds: Record<string, number> }> {
	const rendered: string[] = [];
	const seconds: Record<string, number> = {};
	for (const kind of ['still', 'art', 'og', 'video'] as const) {
		const stalen = new Set((await stale(root)).map((s) => s.name));
		// (The opening's record is made with the stills, by the same command.)
		const names = Object.keys(PICTURES).filter((n) => (PICTURES[n]!.kind === kind || (kind === 'still' && PICTURES[n]!.kind === 'state')) && (want ? want.includes(n) : stalen.has(n)));
		if (!names.length) continue;
		const t0 = performance.now();
		if (kind === 'still') await generate(root, ['bun', 'scripts/hero-shot.ts', '--brand', names.join(',')], 300_000);
		else if (kind === 'video') await generate(root, ['bun', 'scripts/og-video.ts'], 600_000);
		else await generate(root, ['bun', 'scripts/world-art.ts', '--only', names.join(',')], 600_000);
		seconds[kind] = Math.round((performance.now() - t0) / 100) / 10;
		rendered.push(...names);
	}
	return { rendered, seconds };
}

if (import.meta.main) {
	const argv = process.argv.slice(2);
	const val = (k: string) => {
		const i = argv.indexOf(`--${k}`);
		return i >= 0 ? argv[i + 1] : undefined;
	};
	if (argv.includes('--render')) {
		const only = val('only')?.split(',');
		const t0 = performance.now();
		// (This tree's one writer, then one of the Mac's heavy slots: scripts/heavy.ts.)
		const { rendered, seconds } = await exclusive(treeLock(SITE), 'pictures --render', () => heavy('pictures --render', () => render(SITE, argv.includes('--all') ? Object.keys(PICTURES) : only)));
		const left = await stale(SITE);
		console.log(JSON.stringify({ rendered, seconds, totalSeconds: Math.round((performance.now() - t0) / 100) / 10, stale: left.map((s) => s.name) }));
		if (left.length) process.exit(1);
	} else {
		const t0 = performance.now();
		const bad = await stale(SITE);
		if (argv.includes('--json')) for (const s of bad) console.log(JSON.stringify(s));
		else if (bad.length) {
			console.error(`pictures: ${bad.length} of ${Object.keys(PICTURES).length} pictures are stale (their inputs differ from ${MANIFEST}):`);
			for (const s of bad) console.error(`  ${s.file}  (${s.why.join('; ')})\n      ${s.command}`);
			console.error('site-ship re-renders them from the commit it ships; `bun scripts/site-ship.ts --pictures-only` does only that.');
			process.exit(1);
		} else console.log(`pictures: all ${Object.keys(PICTURES).length} fresh (${Math.round(performance.now() - t0)} ms)`);
	}
}

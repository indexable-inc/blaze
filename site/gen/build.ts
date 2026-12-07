/**
 * Builds the site into dist/ with the Rust renderer's two wasm modules (renderer/README.md): every page is static.
 * Nothing here is native: the modules are platform-independent build outputs (`uv run --script renderer/build.py`, or fetched with renderer/fetch.py).
 *
 * 1. Runs content/*.flecs under Flecs (flecs/flecs-doc.wasm, gen/tree.ts) to bake what the renderer leaves to TS:
 *    highlighted code (highlight.js) and lessons' glyphs (gen/glyphs.ts), by entity path.
 * 2. site-snapshot.wasm runs the same scripts with the baked HTML set, and returns the snapshot.
 * 3. site.wasm loads it and renders every page into dist/.
 * 4. Bundles client/*.ts, concatenates styles/, copies static/ and builds the code graph page (graph/build.ts:
 *    dist/graph.html and dist/graph/). For the worker, under .gen/:
 *
 *      build.json             {assets}: a hash of the client scripts' and styles' sources (client/nav.ts, worker/http.ts)
 *      site.json              {origin, base}: where the site is served (`Served` on `site` in content/site.flecs)
 *
 *    and, for renderer/serve (the wasi:http demo), site.cbor, the snapshot.
 *
 *    and dist/sitemap.xml, every page but the 404 at its full URL (origin + base + path), dist/install.sh and
 *    dist/install.ps1, the repo's installers, and dist/search.json, what the sidebar's search (client/side.ts) looks through.
 *
 * SITE_WASM_DIR names another directory holding site.wasm and site-snapshot.wasm (default renderer/target/site/).
 *
 *   bun gen/build.ts           # once
 *   bun gen/build.ts --watch   # again on every change under content/, gen/, client/, styles/, static/, graph/
 */
import { createHash } from 'node:crypto';
import { cpSync, existsSync, mkdirSync, readdirSync, readFileSync, rmSync, statSync, watch, writeFileSync } from 'node:fs';
import path from 'node:path';
import { buildExplorePage } from '../explore/build';
import { buildGraphPage } from '../graph/build';
import { highlight } from './highlight';
import { readFilm } from './film';
import { renderCharterHtml, renderHomeHtml } from './home';
import { Site, snapshot, type Page, type SnapshotInput } from './site-wasm';
import { dedent, load, prose, type Node } from './tree';

const root = path.join(import.meta.dirname, '..');
const content = path.join(root, 'content');
const dist = path.join(root, 'dist');
const gen = path.join(root, '.gen');
const modules = process.env.SITE_WASM_DIR ? path.resolve(process.env.SITE_WASM_DIR) : path.join(root, 'renderer/target/site');

/** Every .flecs file under content/, relative to it: schema.flecs, refs.flecs and nav.flecs first, then the rest in path order. */
function scripts(): string[] {
	const files = readdirSync(content, { recursive: true, encoding: 'utf8' }).filter((f) => f.endsWith('.flecs'));
	const rank = (f: string) => (f === 'schema.flecs' ? 0 : f === 'refs.flecs' ? 1 : f === 'nav.flecs' ? 2 : 3);
	return files.sort((a, b) => rank(a) - rank(b) || (a < b ? -1 : a > b ? 1 : 0));
}

/** The page's entity path: `/rfcs/capabilities` is `site.rfcs.capabilities`, `/` is `site.index`. */
const entityOf = (p: Page) => (p.url === '/' ? 'site.index' : `site${p.url.replaceAll('/', '.')}`);

const STYLES = ['fonts.css', 'tokens.css', 'doc-code.css', 'base.css', 'site.css', 'shell.css'];

type Baked = SnapshotInput['bakes'];

/**
 * What the renderer leaves to TS: highlighting (Code and Command, set as `Highlighted {html}`). By entity path.
 */
function bake(all: Map<string, Node>): Baked {
	const baked: Baked = {};
	for (const n of all.values()) {
		const code = n.values.get('Code');
		if (code) {
			const lang = String(code.lang ?? '');
			const text = dedent(String(code.text ?? ''));
			if (lang === 'rust' || lang === 'toml' || lang === 'bash') (baked[n.path] ??= {}).highlighted = highlight(text, lang);
		}
		const cmd = n.values.get('Command');
		if (cmd) (baked[n.path] ??= {}).highlighted = highlight(prose(String(cmd.text ?? '')), 'bash');
	}
	return baked;
}

/** A module from renderer/build.py, or the command that gets it. */
function wasmModule(file: string): WebAssembly.Module {
	const p = path.join(modules, file);
	if (!existsSync(p)) {
		throw new Error(
			`${p}: missing. These are build outputs of the Rust renderer, not built on this machine. Fetch them (from site/):\n` +
				'  uv run --script renderer/fetch.py                 # from the latest green CI run of the site workflow\n' +
				'  uv run --script renderer/fetch.py --scp HOST:DIR  # or from a machine that ran renderer/build.py\n' +
				'or build them with the Rust toolchain: uv run --script renderer/build.py',
		);
	}
	return new WebAssembly.Module(readFileSync(p));
}

/** `Served` on `site` (content/site.flecs): the origin and the base path every page sits under; empty when unset. */
function served(tree: Map<string, Node>): { origin: string; base: string } {
	const v = tree.get('site')?.values.get('Served');
	return { origin: String(v?.origin ?? ''), base: String(v?.base ?? '') };
}

/** Text of an HTML fragment: tags (and buttons and forms with what is in them) out, entities in, spaces collapsed. */
function textOf(html: string): string {
	return html
		.replace(/<(script|style|svg|button|form)\b[\s\S]*?<\/\1>/g, ' ')
		.replace(/<[^>]+>/g, ' ')
		.replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&quot;/g, '"').replace(/&#39;/g, "'").replace(/&amp;/g, '&')
		.replace(/\s+/g, ' ')
		.trim();
}

/**
 * search.json: per page (not the 404), one entry for the page (its text before the first section) and one per
 * top-level section, from the page as rendered: `{u: URL with the base, t: page title, h: section title, x: text}`.
 */
function searchIndex(pages: Page[], html: Map<string, string>, tree: Map<string, Node>, base: string) {
	const out: { u: string; t: string; h: string; x: string }[] = [];
	for (const p of pages) {
		if (p.url === '/404') continue;
		const page = html.get(p.url) ?? '';
		const main = /<main\b[^>]*>([\s\S]*)<\/main>/.exec(page)?.[1] ?? '';
		const title = String(tree.get(entityOf(p))?.values.get('Title')?.text ?? p.url);
		const parts = main.split(/(?=<section id=")/);
		const href = (hash: string) => `${base}${p.url}${hash}`;
		out.push({ u: href(''), t: title, h: '', x: textOf(parts[0]!.replace(/<nav class="pager"[\s\S]*$/, '')).slice(0, 800) });
		for (const part of parts.slice(1)) {
			const id = /^<section id="([^"]+)"/.exec(part)?.[1];
			const h = /<h2[^>]*>([\s\S]*?)<\/h2>/.exec(part)?.[1];
			if (!id || h === undefined) continue;
			const body = part.replace(/<h2[^>]*>[\s\S]*?<\/h2>/, '').replace(/<nav class="pager"[\s\S]*$/, '');
			out.push({ u: href(`#${id}`), t: title, h: textOf(h), x: textOf(body).slice(0, 800) });
		}
	}
	return out;
}

const xmlEsc = (s: string) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');

/**
 * The file at site path `p` (built into dist/, or in static/) also under a name of its bytes, `/_/<sha-256, 16 hex>.<ext>`
 * in dist/, which worker/http.ts serves as immutable: a visit after the first asks for it again never, not even to
 * revalidate. Returns that path. The home page names its opening's files so (gen/home.ts `renderHomeHtml`).
 */
function immutable(p: string): string {
	const built = path.join(dist, p);
	const bytes = readFileSync(existsSync(built) ? built : path.join(root, 'static', p));
	if (path.extname(p) === '.js') {
		const text = bytes.toString('utf8');
		const badRelative = /\bimport\.meta\.url\b/.test(text)
			? 'import.meta.url'
			: /\bimport\(\s*["']\.\.?\//.exec(text)?.[0] ?? /\bfrom\s*["']\.\.?\//.exec(text)?.[0];
		if (badRelative) {
			throw new Error(
				`${p}: hashed immutable JS assets are served under /_/<hash>.js, so relative reference \`${badRelative}\` will 404 in production; pass sibling asset URLs via data-* attributes using opening(...) instead.`,
			);
		}
	}
	const named = `/_/${createHash('sha256').update(bytes).digest('hex').slice(0, 16)}${path.extname(p)}`;
	write(path.join(dist, named), bytes);
	return named;
}

function write(file: string, data: string | Uint8Array) {
	mkdirSync(path.dirname(file), { recursive: true });
	writeFileSync(file, data);
}

async function build() {
	const t0 = performance.now();
	const files = scripts();
	const tree = await load(content, files.map((f) => path.join(content, f)), ['site', 'refs', 'nav', 'film']);
	const film = readFilm(tree);
	const input: SnapshotInput = {
		scripts: files.map((name) => ({ name, code: readFileSync(path.join(content, name), 'utf8') })),
		bakes: bake(tree),
	};
	const snap = snapshot(wasmModule('site-snapshot.wasm'), input);
	const site = Site.load(wasmModule('site.wasm'), snap);
	const pages = site.pages();
	// dist/ and .gen/ hold exactly this build: nothing a page, script or module of an earlier one left behind.
	for (const d of [dist, gen]) rmSync(d, { recursive: true, force: true });

	const client = readdirSync(path.join(root, 'client')).filter((f) => f.endsWith('.ts')).map((f) => path.join(root, 'client', f));
	// What the pages run and look with: the client router swaps in a page only when its build had the same (nav.ts).
	const assetsHash = createHash('sha256');
	for (const dir of ['client', 'styles']) {
		for (const f of (readdirSync(path.join(root, dir), { recursive: true }) as string[]).sort()) {
			const file = path.join(root, dir, f);
			if (statSync(file).isFile()) assetsHash.update(`${dir}/${f}`).update(readFileSync(file));
		}
	}
	const assets = assetsHash.digest('hex').slice(0, 16);
	// `root` keeps the output flat (dist/js/<name>.js).
	const bundled = await Bun.build({
		entrypoints: client,
		root: path.join(root, 'client'),
		outdir: path.join(dist, 'js'),
		minify: true,
		target: 'browser',
		define: { BLAZE_ASSETS: JSON.stringify(assets) },
	});
	if (!bundled.success) throw new AggregateError(bundled.logs, 'client bundle failed');

	const at = served(tree);
	const repoRoot = path.join(root, '..');
	const rendered = new Map<string, string>();
	for (const p of pages) {
		const html =
			p.url === '/'
				? renderHomeHtml(repoRoot, at.base, at.origin, film, immutable)
				: p.url === '/charter'
					? renderCharterHtml(repoRoot, at.base, at.origin)
					: site.render(p.url);
		rendered.set(p.url, html);
		write(path.join(dist, p.file), html);
	}
	writeFileSync(path.join(dist, 'site.css'), STYLES.map((s) => readFileSync(path.join(root, 'styles', s), 'utf8')).join('\n'));
	// `/` and `/charter` load this one sheet: the faces (fonts.css, their one home) and then the pages' own system.
	writeFileSync(path.join(dist, 'blaze-home.css'), ['fonts.css', 'home.css'].map((s) => readFileSync(path.join(root, 'styles', s), 'utf8')).join('\n'));
	cpSync(path.join(root, 'static'), dist, { recursive: true });
	// The code graph page, at <base>/graph, standalone (graph/README.md).
	await buildGraphPage(dist);
	// The live explore page, at <base>/explore, standalone (site/explore/).
	await buildExplorePage(dist);
	// The installers, at <base>/install.sh and <base>/install.ps1, from site/; the worker also answers <base>/ with
	// install.sh for curl (`curl -fsSL https://ix.dev/blaze | sh`).
	cpSync(path.join(root, 'install.sh'), path.join(dist, 'install.sh'));
	cpSync(path.join(root, 'install.ps1'), path.join(dist, 'install.ps1'));
	// <base>/paper.pdf always ships the latest compiled paper from docs/paper/blaze.pdf.
	cpSync(path.join(repoRoot, 'docs/paper/blaze.pdf'), path.join(dist, 'paper.pdf'));

	write(path.join(gen, 'site.cbor'), snap);
	write(path.join(gen, 'site.json'), JSON.stringify(at, null, '\t'));
	if (at.origin) {
		const urls = pages.filter((p) => p.url !== '/404').map((p) => `<url><loc>${xmlEsc(at.origin + at.base + p.url)}</loc></url>`);
		write(path.join(dist, 'sitemap.xml'), `<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n${urls.join('\n')}\n</urlset>\n`);
	}
	write(path.join(dist, 'search.json'), JSON.stringify(searchIndex(pages, rendered, tree, at.base)));
	write(path.join(gen, 'build.json'), JSON.stringify({ assets }));
	console.log(`built ${pages.length} pages (snapshot ${snap.length} bytes) in ${Math.round(performance.now() - t0)} ms`);
}

await build();
if (process.argv.includes('--watch')) {
	let timer: Timer | undefined;
	for (const dir of ['content', 'gen', 'client', 'styles', 'static', 'graph']) {
		if (!existsSync(path.join(root, dir))) continue;
		watch(path.join(root, dir), { recursive: true }, () => {
			clearTimeout(timer);
			timer = setTimeout(() => build().catch((e) => console.error(String(e))), 50);
		});
	}
}

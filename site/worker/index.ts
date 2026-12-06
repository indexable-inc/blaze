/**
 * The blaze site worker, at https://ix.dev/blaze/ (worker/base.ts). Every request comes here first
 * (wrangler.jsonc `routes`, `run_worker_first: true`). While the redesign is opt-in (worker/versions.ts), a visitor
 * who has not chosen it has the request passed to the previous site's worker unchanged (`v1` below); for the rest an
 * old host or the bare base is redirected, the base is taken off the path, and then, by site path:
 *
 *   /          the home page (the intro), or install.sh for a client that doesn't ask for HTML (curl, wget) and is
 *              no link preview's fetcher
 *   /usage     a 301 to /start: its content moved into lesson 1
 *   /e         POST: an analytics event batch from client/lib/track.ts, stored in the EVENTS bucket (worker/events.ts)
 *   /e/export  GET with the EVENTS_TOKEN: a day's stored batches as ndjson, for scripts/events.ts
 *   /latest.json   blaze's newest releases and its yanked ones, from the RELEASES bucket (docs/release.md), which
 *              every blaze daemon reads every few minutes with If-None-Match
 *
 * The home page's HTML is the one response shaped per visitor: its A/B arms and audience (worker/ab.ts,
 * worker/experiments.ts) are written in by HTMLRewriter, so it is private to the browser. Every other page is static.
 * Anything else is dist/ (built by `bun gen/build.ts`) through the ASSETS binding, with the headers `assetHeaders` adds (Workers does not apply a `_headers` file to what a worker returns), a range of it when one is asked (`ranged`: video).
 */
import { EXPERIMENTS_TAG, cryptoRandom, homeVariant, rewriteHome } from './ab';
import { BASE, enter, isLocal, outer } from './base';
import type { Env } from './env';
import { collect, exportEvents } from './events';
import { assetHeaders, plain, ranged } from './http';
import { choose } from './versions';

async function route(request: Request, env: Env): Promise<Response> {
	const url = new URL(request.url);
	const p = url.pathname;
	if (
		p === '/usage' ||
		p === '/usage/' ||
		p === '/start' ||
		p === '/start/' ||
		p === '/learn' ||
		p.startsWith('/learn/') ||
		p === '/updates' ||
		p.startsWith('/updates/')
	) {
		return new Response(null, { status: 301, headers: { location: `${outer('/')}${url.search}`, 'cache-control': 'public, max-age=3600' } });
	}
	if (p === '/' && !acceptsHtml(request) && !previewer(request)) return installer(request, env, url);
	if (p === '/') return home(request, env);
	if (p === '/e') return collect(request, env, new Date());
	if (p === '/e/export') return exportEvents(request, env, url);
	if (p === '/latest.json') return latest(request, env);
	if (p === '/github.json') return githubRepo();
	return ranged(request, assetHeaders(await env.ASSETS.fetch(request), p));
}

/**
 * The home page for a browser, with this visitor's A/B arms and audience written in (worker/ab.ts). Private to the
 * browser and revalidated each time; its ETag names the variant, so a revalidation of the same variant is a 304.
 */
async function home(request: Request, env: Env): Promise<Response> {
	const plainRequest = new Request(request);
	plainRequest.headers.delete('if-none-match');
	plainRequest.headers.delete('if-modified-since');
	const res = assetHeaders(await env.ASSETS.fetch(plainRequest), '/');
	if (res.status !== 200 || !(res.headers.get('content-type') ?? '').startsWith('text/html')) {
		res.headers.append('vary', 'Accept, User-Agent');
		return res;
	}
	const v = homeVariant(request, new URL(request.url).host, BASE || '/', cryptoRandom);
	const base = res.headers.get('etag');
	const etag = base ? `"${base.replace(/^W\//, '').replace(/"/g, '')}-${EXPERIMENTS_TAG}-${v.meta}"` : null;
	const headers = new Headers(res.headers);
	headers.set('cache-control', 'private, no-cache');
	headers.set('vary', 'Accept, Cookie, User-Agent');
	headers.delete('last-modified');
	headers.delete('content-length');
	if (etag) headers.set('etag', etag);
	else headers.delete('etag');
	if (v.cookie) headers.append('set-cookie', v.cookie);
	if (etag && (request.headers.get('if-none-match') ?? '').split(',').some((t) => t.trim() === etag)) {
		await res.body?.cancel();
		return new Response(null, { status: 304, headers });
	}
	return rewriteHome(new Response(res.body, { status: 200, headers }), v.slots, `site=next;${v.meta}`);
}

/** A browser loading a page always asks for HTML; curl and wget ask for anything. */
const acceptsHtml = (request: Request) => (request.headers.get('accept') ?? '').includes('text/html');

/**
 * A link preview's fetcher, which reads the page's og: tags (og.png, og.mp4) but may ask for anything: Meta's
 * (Facebook, Instagram, Messenger, and Messages on Apple devices, whose agent carries its tokens) and LinkedIn's send
 * `Accept: *\/*` and so were sent install.sh, no preview at all (checked against the live site 2026-12-06).
 */
const PREVIEWERS = /facebookexternalhit|Facebot|Twitterbot|Discordbot|Slackbot|WhatsApp|TelegramBot|LinkedInBot|Mastodon|Bluesky|Iframely|Embedly/i;
const previewer = (request: Request) => PREVIEWERS.test(request.headers.get('user-agent') ?? '');

/** The home page for a shell: `curl -fsSL https://ix.dev/blaze | sh` gets install.sh, as browsers get the page. */
async function installer(request: Request, env: Env, url: URL): Promise<Response> {
	const res = assetHeaders(await env.ASSETS.fetch(new Request(new URL('/install.sh', url), request)));
	res.headers.append('vary', 'Accept, User-Agent');
	return res;
}

/**
 * `latest.json` from the RELEASES bucket, with its ETag: a request whose If-None-Match names it gets a 304 and no
 * body, so a daemon's check of an unchanged file costs a few bytes. Cached for a minute at most, as a release can be
 * yanked.
 */
async function latest(request: Request, env: Env): Promise<Response> {
	if (request.method !== 'GET' && request.method !== 'HEAD') return plain('latest.json is read with GET.', 405, { allow: 'GET, HEAD' });
	const object = await env.RELEASES.get('latest.json', { onlyIf: request.headers });
	if (object === null) return plain('No latest.json yet: release.yaml writes it when it publishes a release.', 404);
	const headers = new Headers({ 'content-type': 'application/json; charset=utf-8', 'cache-control': 'public, max-age=60', etag: object.httpEtag });
	// R2 returns the object without its body when a condition of onlyIf (here If-None-Match) does not hold.
	if (!('body' in object) || request.method === 'HEAD') return new Response(null, { status: 'body' in object ? 200 : 304, headers });
	return new Response(object.body, { headers });
}

/** Live GitHub metadata for indexable-inc/blaze, cached at Cloudflare's edge so the client keeps connect-src 'self'. */
async function githubRepo(): Promise<Response> {
	try {
		const res = await fetch('https://api.github.com/repos/indexable-inc/blaze', {
			headers: { accept: 'application/vnd.github+json', 'user-agent': 'blaze-site' },
			cf: { cacheTtl: 600, cacheEverything: true },
		});
		if (!res.ok) return new Response(null, { status: 502 });
		const d = (await res.json()) as {
			stargazers_count?: number;
			forks_count?: number;
			pushed_at?: string;
		};
		return new Response(
			JSON.stringify({
				stars: d.stargazers_count ?? 0,
				forks: d.forks_count ?? 0,
				pushed_at: d.pushed_at ?? '',
			}),
			{
				headers: {
					'content-type': 'application/json; charset=utf-8',
					'cache-control': 'public, max-age=600',
				},
			},
		);
	} catch {
		return new Response(null, { status: 502 });
	}
}

/** The answer to `?site=<version>`: on to the same address without the parameter, with the choice kept in the cookie. */
function chosen(location: string, cookie: string): Response {
	return new Response(null, { status: 302, headers: { location, 'set-cookie': cookie, 'cache-control': 'no-store' } });
}

/** The mark on the ETag of v1's home page as this worker sends it: without the film's entry. */
const NO_FILM = '-nofilm';

/**
 * A request for the previous site, answered by its own worker (`V1`, worker/versions.ts) and passed back as it is.
 *
 * One change is made on the way: its home page loses the film's entry (`[data-film-wrap]`, "Watch blaze work"),
 * which the owner took off the page on 2026-12-05. That site's source was never committed, so the entry is removed
 * from the page it serves. The page's ETag gets a mark, and only a marked one is passed on as If-None-Match, so a
 * browser holding the page with the entry is sent the page without it.
 */
async function v1(request: Request, env: Env): Promise<Response> {
	if (new URL(request.url).pathname !== outer('/') || !acceptsHtml(request)) return env.V1.fetch(request);
	const asked = new Request(request);
	const held = (request.headers.get('if-none-match') ?? '')
		.split(',')
		.map((t) => t.trim())
		.filter((t) => t.endsWith(`${NO_FILM}"`))
		.map((t) => `${t.slice(0, -NO_FILM.length - 1)}"`);
	if (held.length) asked.headers.set('if-none-match', held.join(', '));
	else asked.headers.delete('if-none-match');
	asked.headers.delete('if-modified-since');
	const res = await env.V1.fetch(asked);
	const page = res.status === 200 && (res.headers.get('content-type') ?? '').startsWith('text/html');
	if (!page && res.status !== 304) return res;
	const headers = new Headers(res.headers);
	const etag = res.headers.get('etag');
	if (etag) headers.set('etag', etag.replace(/"$/, `${NO_FILM}"`));
	if (!page) return new Response(null, { status: 304, headers });
	headers.delete('content-length');
	return new HTMLRewriter()
		.on('[data-film-wrap]', {
			element(el) {
				el.remove();
			},
		})
		.transform(new Response(res.body, { status: 200, headers }));
}

export default {
	async fetch(request, env) {
		try {
			const url = new URL(request.url);
			const pick = choose(url, request.method, request.headers.get('cookie'), BASE || '/', isLocal(url.hostname));
			if (pick.kind === 'chosen') return chosen(pick.location, pick.cookie);
			if (pick.version === 'v1') return await v1(request, env);
			const inner = enter(request);
			return inner instanceof Response ? inner : await route(inner, env);
		} catch (e) {
			console.error('unhandled', request.method, new URL(request.url).pathname, e instanceof Error ? e.stack : String(e));
			return plain('Server error.', 500);
		}
	},
} satisfies ExportedHandler<Env>;

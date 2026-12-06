/**
 * A/B arms and audiences for the home page (worker/experiments.ts has the experiments and how to add one).
 *
 * Per HTML request of `/`: the audience comes from the request (`audienceOf`), each experiment's arm from the `bz_ab`
 * cookie or, the first time, a weighted random pick (`assignArms`); `rewriteHome` then swaps each `data-ab` slot's
 * inner HTML for the arm's and puts `<meta name="bz-ab" content="hero=b;aud=rust">` in the head.
 *
 * Everything but `rewriteHome` is plain functions of their inputs (randomness is passed in), so they are tested without
 * a worker.
 */
import { AUDIENCES, type Audience, EXPERIMENTS, type Experiment } from './experiments';

export const COOKIE = 'bz_ab';
const COOKIE_MAX_AGE = 90 * 24 * 3600;

/** Where a request came from: an audience, or `internal` for a page of this site (the client router, a link). */
export type Source = Audience | 'internal';

const RUST_HOSTS = ['users.rust-lang.org', 'internals.rust-lang.org', 'this-week-in-rust.org', 'rust-lang.zulipchat.com', 'lobste.rs'];

const isHost = (host: string, name: string) => host === name || host.endsWith(`.${name}`);

/** A referring host (and path, for reddit) to its audience. */
export function audienceOfHost(host: string, path = ''): Audience {
	host = host.toLowerCase();
	if (isHost(host, 'reddit.com') && /^\/r\/rust(\/|$)/i.test(path)) return 'rust';
	if (RUST_HOSTS.some((h) => isHost(host, h))) return 'rust';
	if (isHost(host, 'x.com') || isHost(host, 'twitter.com') || host === 't.co') return 'x';
	if (host === 'news.ycombinator.com') return 'hn';
	if (isHost(host, 'github.com')) return 'github';
	if (/(^|\.)(google|bing|duckduckgo|kagi)\./.test(host)) return 'search';
	return 'other';
}

/** A `utm_source` or `ref` value (`hn`, `twitter`, `r/rust`, `news.ycombinator.com`) to its audience. */
export function audienceOfTag(tag: string): Audience {
	const t = tag.trim().toLowerCase();
	if (/^(rust|r\/rust|reddit-rust|rust-reddit|lobsters|lobste\.rs|twir|this-week-in-rust|zulip|urlo|irlo)$/.test(t)) return 'rust';
	if (/^(x|twitter|tweet|t\.co)$/.test(t)) return 'x';
	if (/^(hn|hackernews|hacker-news|ycombinator)$/.test(t)) return 'hn';
	if (/^(gh|github)$/.test(t)) return 'github';
	if (/^(google|bing|duckduckgo|ddg|kagi|search)$/.test(t)) return 'search';
	if (t.includes('.')) {
		try {
			const u = new URL(t.includes('://') ? t : `https://${t}`);
			return audienceOfHost(u.host, u.pathname);
		} catch {
			return 'other';
		}
	}
	return 'other';
}

/** The request's source: `utm_source` or `ref` first, else the Referer's host; `direct` with neither. */
export function sourceOf(url: URL, referer: string | null, ownHost: string): Source {
	const tag = url.searchParams.get('utm_source') ?? url.searchParams.get('ref');
	if (tag) return audienceOfTag(tag);
	if (!referer) return 'direct';
	let ref: URL;
	try {
		ref = new URL(referer);
	} catch {
		return 'other';
	}
	if (ref.host === ownHost) return 'internal';
	return audienceOfHost(ref.host, ref.pathname);
}

const isAudience = (s: string | null): s is Audience => s !== null && (AUDIENCES as readonly string[]).includes(s);

/**
 * The audience the page is shown to: the request's own source when it names one, else the one the cookie kept from
 * an earlier visit (a reload, the client router, a return visit), else `direct`.
 */
export function audienceOf(source: Source, kept: string | null): Audience {
	if (source !== 'direct' && source !== 'internal') return source;
	return isAudience(kept) ? kept : 'direct';
}

/** The `bz_ab` cookie's pairs (`hero=b&aud=rust`), empty when it is missing or unreadable. */
export function readCookie(header: string | null): URLSearchParams {
	for (const part of (header ?? '').split(';')) {
		const eq = part.indexOf('=');
		if (eq > 0 && part.slice(0, eq).trim() === COOKIE) return new URLSearchParams(part.slice(eq + 1).trim());
	}
	return new URLSearchParams();
}

/** A weighted pick of an experiment's arm, `r` uniform in [0, 1). */
export function pickArm(arms: Record<string, number>, r: number): string {
	const entries = Object.entries(arms);
	const total = entries.reduce((s, [, w]) => s + w, 0);
	let x = r * total;
	for (const [arm, w] of entries) {
		if (x < w) return arm;
		x -= w;
	}
	return entries[entries.length - 1]![0];
}

/** Each experiment's arm: the cookie's when it is still an arm of it, else a fresh pick. */
export function assignArms(kept: URLSearchParams, random: () => number, experiments: readonly Experiment[] = EXPERIMENTS): Record<string, string> {
	const out: Record<string, string> = {};
	for (const e of experiments) {
		const arm = kept.get(e.id);
		out[e.id] = arm !== null && arm in e.arms ? arm : pickArm(e.arms, random());
	}
	return out;
}

/** The cookie value (`hero=b&aud=rust`) and the meta content (`hero=b;aud=rust`) for arms and an audience. */
export const cookieValue = (arms: Record<string, string>, aud: Audience) => new URLSearchParams({ ...arms, aud }).toString();
export const metaContent = (arms: Record<string, string>, aud: Audience) =>
	[...Object.entries(arms).map(([id, arm]) => `${id}=${arm}`), `aud=${aud}`].join(';');

export function setCookie(value: string, path: string): string {
	return `${COOKIE}=${value}; Max-Age=${COOKIE_MAX_AGE}; Path=${path}; SameSite=Lax; Secure`;
}

/** Slot name to the HTML its arm shows this audience; slots whose arm keeps the control are absent. */
export function slotHtml(arms: Record<string, string>, aud: Audience, experiments: readonly Experiment[] = EXPERIMENTS): Map<string, string> {
	const out = new Map<string, string>();
	for (const e of experiments) {
		const arm = arms[e.id];
		if (arm === undefined) continue;
		for (const [slot, byArm] of Object.entries(e.slots)) {
			const html = byArm[arm];
			if (html === undefined) continue;
			out.set(slot, typeof html === 'string' ? html : (html[aud] ?? html.default));
		}
	}
	return out;
}

export interface Variant {
	/** `hero=b;aud=rust`: the meta tag's content, also part of the page's ETag. */
	meta: string;
	slots: Map<string, string>;
	/** A Set-Cookie value when the cookie must change, else null. */
	cookie: string | null;
}

/** What the home page shows this request: its arms, audience and slots, and the cookie that keeps them. */
export function homeVariant(request: Request, ownHost: string, cookiePath: string, random: () => number): Variant {
	const kept = readCookie(request.headers.get('cookie'));
	const aud = audienceOf(sourceOf(new URL(request.url), request.headers.get('referer'), ownHost), kept.get('aud'));
	const arms = assignArms(kept, random);
	const value = cookieValue(arms, aud);
	return {
		meta: metaContent(arms, aud),
		slots: slotHtml(arms, aud),
		cookie: value === kept.toString() ? null : setCookie(value, cookiePath),
	};
}

const escapeAttr =(s: string) => s.replace(/&/g, '&amp;').replace(/"/g, '&quot;').replace(/</g, '&lt;');

/** The page with its slots rewritten and the `bz-ab` meta tag in its head. */
export function rewriteHome(res: Response, slots: Map<string, string>, meta: string): Response {
	return new HTMLRewriter()
		.on('head', {
			element(el) {
				el.prepend(`<meta name="bz-ab" content="${escapeAttr(meta)}">`, { html: true });
			},
		})
		.on('[data-ab]', {
			element(el) {
				const html = slots.get(el.getAttribute('data-ab') ?? '');
				if (html !== undefined) el.setInnerContent(html, { html: true });
			},
		})
		.transform(res);
}

/** A short hash of the experiments' data, in the home page's ETag: a changed experiment is a changed page. */
export const EXPERIMENTS_TAG = (() => {
	let h = 0x811c9dc5;
	for (const c of JSON.stringify(EXPERIMENTS)) h = Math.imul(h ^ c.charCodeAt(0), 0x01000193) >>> 0;
	return h.toString(36);
})();

/** A uniform number in [0, 1) from the platform's CSPRNG. */
export const cryptoRandom = (): number => crypto.getRandomValues(new Uint32Array(1))[0]! / 2 ** 32;

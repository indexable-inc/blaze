/**
 * Two versions of the site at one address. The redesign (`next`) is the default since 2026-12-05 17:30 PST; the
 * previous site stays one parameter away.
 *
 *   v1     the site as it was deployed on 2026-12-05 (the worker `ra-jit`, version b6d233d1), which nobody redeploys:
 *          it was built from work that was never committed, so that deployment is the only copy. Bound here as `V1`.
 *   next   this tree.
 *
 * A visitor gets `DEFAULT` unless the cookie `bz_site` says otherwise. `?site=next` on any page sets the cookie and
 * `?site=v1` clears it; both answer with a redirect to the same address without the parameter, so the address a
 * reader copies never carries the choice. Under `wrangler dev` there is no v1 to bind, so localhost is always `next`.
 *
 * Whoever is on v1 has every request passed to `V1` as it came (worker/index.ts): pages, files, the installer that
 * `curl -fsSL https://ix.dev/blaze | sh` fetches, an event batch, latest.json.
 *
 * To make the previous site the default again: set `DEFAULT` to `v1` and redeploy. To end the two versions: move the
 * custom domains of `ra-jit` here, delete this file, the `V1` binding and `v1` in worker/index.ts.
 *
 * `choose` is a plain function of its inputs: scripts/versions-check.ts runs it without a worker.
 */
export type Version = 'v1' | 'next';

export const DEFAULT: Version = 'next';
export const PARAM = 'site';
export const COOKIE = 'bz_site';
const COOKIE_MAX_AGE = 30 * 24 * 3600;

export type Choice =
	/** Serve the request with this version. */
	| { kind: 'serve'; version: Version }
	/** The request named a version: answer with a redirect to `location` that sets `cookie`. */
	| { kind: 'chosen'; version: Version; location: string; cookie: string };

const isVersion = (s: string | null): s is Version => s === 'v1' || s === 'next';

/** The `bz_site` cookie's version, or null when it is missing or names no version. */
export function cookieVersion(header: string | null): Version | null {
	for (const part of (header ?? '').split(';')) {
		const eq = part.indexOf('=');
		if (eq > 0 && part.slice(0, eq).trim() === COOKIE) {
			const v = part.slice(eq + 1).trim();
			return isVersion(v) ? v : null;
		}
	}
	return null;
}

/** The Set-Cookie that keeps a choice: the cookie for the one that is not the default, its removal for the default. */
export function setCookie(version: Version, path: string): string {
	return version === DEFAULT
		? `${COOKIE}=; Max-Age=0; Path=${path}; SameSite=Lax; Secure`
		: `${COOKIE}=${version}; Max-Age=${COOKIE_MAX_AGE}; Path=${path}; SameSite=Lax; Secure`;
}

/**
 * What to do with a request: `url` and `method` are the request's, `cookie` its Cookie header, `cookiePath` the
 * site's base (`/blaze`), `local` whether it came to localhost.
 */
export function choose(url: URL, method: string, cookie: string | null, cookiePath: string, local: boolean): Choice {
	if (local) return { kind: 'serve', version: 'next' };
	const asked = url.searchParams.get(PARAM);
	if (isVersion(asked) && (method === 'GET' || method === 'HEAD')) {
		const to = new URL(url);
		to.searchParams.delete(PARAM);
		return { kind: 'chosen', version: asked, location: to.pathname + to.search, cookie: setCookie(asked, cookiePath) };
	}
	return { kind: 'serve', version: cookieVersion(cookie) ?? DEFAULT };
}

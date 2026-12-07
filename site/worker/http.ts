/** Small helpers shared by the routes: plain responses and the headers every asset gets. */
import buildJson from '../.gen/build.json';
import { csp } from './csp';

export function plain(body: string, status: number, headers: HeadersInit = {}): Response {
	const h = new Headers(headers);
	h.set('content-type', 'text/plain; charset=utf-8');
	h.set('cache-control', 'no-store');
	return new Response(body, { status, headers: h });
}

/** The code graph page (site/graph/), under the base: it compiles its layout simulation's wasm. */
const GRAPH = '/graph';
/** The live explore page (site/explore/), under the base: streams live runs from the local viewer. */
const EXPLORE = '/explore';

/**
 * The build of the client scripts and styles the site's pages run with (gen/build.ts). Sent with every page as
 * `x-blaze-assets`: the client router (client/nav.ts) swaps a page in only when it matches its own, so after a deploy
 * an open tab's next click is a load.
 */
export const ASSETS_HEADER = 'x-blaze-assets';
export const ASSETS = buildJson.assets;

/** A static file (the ASSETS binding) with the headers every page gets: the CSP above, nosniff, the referrer policy. */
export function assetHeaders(res: Response, path = ''): Response {
	const out = new Response(res.body, res);
	out.headers.set(ASSETS_HEADER, ASSETS);
	out.headers.set('content-security-policy', csp({ wasm: path === GRAPH, localViewer: path === EXPLORE, pdf: path.endsWith('.pdf') }));
	out.headers.set('x-content-type-options', 'nosniff');
	out.headers.set('referrer-policy', 'strict-origin-when-cross-origin');
	// PowerShell `irm https://ix.dev/blaze/install.ps1 | iex` and browsers both expect UTF-8 plain text.
	if (path === '/install.ps1' && res.status === 200) out.headers.set('content-type', 'text/plain; charset=utf-8');
	// A file named by its bytes (gen/build.ts `immutable`): another name for other bytes, so it never changes.
	if (path.startsWith('/_/') && res.status === 200) out.headers.set('cache-control', 'public, max-age=31536000, immutable');
	return out;
}

/**
 * A static file's answer to a `Range` request (RFC 9110 14): 206 with the bytes asked for, 416 for bytes the file
 * does not have. Safari, and Messages' link preview with it, play a video (static/og.mp4, the film) only from a server
 * that answers ranges, and the ASSETS binding answers a range with the whole file and a 200. Every 200 says
 * `accept-ranges: bytes`. A request without a range, with several, with one this does not parse, or whose If-Range is
 * not the file's ETag gets the whole file, as the RFC lets a server do.
 */
export async function ranged(request: Request, res: Response): Promise<Response> {
	if (res.status !== 200) return res;
	res.headers.set('accept-ranges', 'bytes');
	const asked = request.headers.get('range');
	const m = asked ? /^bytes=(\d*)-(\d*)$/.exec(asked.trim()) : null;
	if (request.method !== 'GET' || !m || (m[1] === '' && m[2] === '')) return res;
	const ifRange = request.headers.get('if-range');
	if (ifRange && ifRange !== res.headers.get('etag')) return res;
	const body = new Uint8Array(await res.arrayBuffer());
	const size = body.length;
	const [start, end] = m[1] === '' ? [Math.max(0, size - Number(m[2])), size - 1] : [Number(m[1]), m[2] === '' ? size - 1 : Math.min(Number(m[2]), size - 1)];
	const headers = new Headers(res.headers);
	if (m[1] === '' ? Number(m[2]) === 0 : start >= size || start > end) {
		headers.set('content-range', `bytes */${size}`);
		headers.delete('content-length');
		return new Response(null, { status: 416, headers });
	}
	headers.set('content-range', `bytes ${start}-${end}/${size}`);
	headers.set('content-length', String(end - start + 1));
	return new Response(body.subarray(start, end + 1), { status: 206, headers });
}

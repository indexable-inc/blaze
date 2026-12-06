/**
 * First-party analytics: the collector (`POST /e`) and its export (`GET /e/export`).
 *
 * client/lib/track.ts sends batches of events with sendBeacon. Each valid batch becomes one object in the R2 bucket
 * `blaze-site-events` (binding EVENTS), key `v1/YYYY-MM-DD/HH/<sid>-<seq>-<pv>.json` (UTC; the page-load id `pv`
 * keeps two tabs that share a session, a duplicated tab, from overwriting each other), holding the batch as sent plus
 * what only the server knows: the time, the country and colo from Cloudflare, and a coarse reading of the User-Agent.
 * No IP address, no full User-Agent, no cookie is stored.
 *
 * The export streams one stored batch per line (ndjson) for a day or an hour, to `Authorization: Bearer <EVENTS_TOKEN>`
 * only; scripts/events.ts reads it and writes a digest for a person or an LLM.
 */
import type { Env } from './env';
import { plain } from './http';

const MAX_BODY = 64 * 1024;
const MAX_EVENTS = 200;
const MAX_VALUE = 300;
const ID = /^[0-9a-f]{16,32}$/;
const NAME = /^[a-z0-9_.:-]{1,48}$/;
const TOUCH_KEYS = ['ref', 'utm_source', 'utm_medium', 'utm_campaign', 'ref_param', 'landing', 'at'] as const;

export type Prop = string | number | boolean | null;
export type Touch = Partial<Record<(typeof TOUCH_KEYS)[number], string | null>>;

/** A batch as client/lib/track.ts sends it. */
export interface Batch {
	v: 1;
	/** Session (one tab), visitor (one browser) and page-load ids: hex. */
	sid: string;
	vid: string;
	pv: string;
	/** The flush's number in this session, from 0. */
	seq: number;
	/** The page's path when the batch was sent. */
	page: string;
	/** The `bz-ab` meta tag's content (`hero=b;aud=rust`), or '' on a page without one. */
	ab: string;
	/** The first touch this browser had with the site, and this page load's. */
	src: { first: Touch; cur: Touch };
	events: { t: number; n: string; p?: Record<string, Prop> }[];
}

/** A stored object: the batch and the server's fields. */
export interface Stored extends Batch {
	at: string;
	country: string | null;
	colo: string | null;
	ua: { browser: string; os: string; mobile: boolean };
}

type Check<T> = { ok: true; value: T } | { ok: false; why: string };
const bad = (why: string): { ok: false; why: string } => ({ ok: false, why });

const isRecord = (x: unknown): x is Record<string, unknown> => typeof x === 'object' && x !== null && !Array.isArray(x);
const shortString = (x: unknown, max = MAX_VALUE): x is string => typeof x === 'string' && x.length <= max;

function checkTouch(x: unknown, where: string): Check<Touch> {
	if (!isRecord(x)) return bad(`${where} is not an object`);
	const out: Touch = {};
	for (const [k, v] of Object.entries(x)) {
		if (!(TOUCH_KEYS as readonly string[]).includes(k)) return bad(`${where}.${k} is not a known field`);
		if (v !== null && !shortString(v)) return bad(`${where}.${k} is not a string of at most ${MAX_VALUE}`);
		out[k as (typeof TOUCH_KEYS)[number]] = v;
	}
	return { ok: true, value: out };
}

/** The batch in `body`, checked field by field, or why it is refused. */
export function checkBatch(body: unknown): Check<Batch> {
	if (!isRecord(body)) return bad('body is not a JSON object');
	const { v, sid, vid, pv, seq, page, ab, src, events } = body;
	if (v !== 1) return bad('v is not 1');
	for (const [k, id] of [['sid', sid], ['vid', vid], ['pv', pv]] as const) {
		if (typeof id !== 'string' || !ID.test(id)) return bad(`${k} is not 16 to 32 hex digits`);
	}
	if (typeof seq !== 'number' || !Number.isInteger(seq) || seq < 0 || seq > 100_000) return bad('seq is not an integer in 0..100000');
	if (!shortString(page) || !page.startsWith('/')) return bad('page is not a path');
	if (!shortString(ab, 200)) return bad('ab is not a string of at most 200');
	if (!isRecord(src)) return bad('src is not an object');
	const first = checkTouch(src.first, 'src.first');
	if (!first.ok) return first;
	const cur = checkTouch(src.cur, 'src.cur');
	if (!cur.ok) return cur;
	if (!Array.isArray(events) || events.length === 0 || events.length > MAX_EVENTS) return bad(`events is not a list of 1 to ${MAX_EVENTS}`);
	const out: Batch['events'] = [];
	for (const [i, e] of events.entries()) {
		if (!isRecord(e)) return bad(`events[${i}] is not an object`);
		if (typeof e.t !== 'number' || !Number.isFinite(e.t) || e.t < 0 || e.t > 1e10) return bad(`events[${i}].t is not a time in ms`);
		if (typeof e.n !== 'string' || !NAME.test(e.n)) return bad(`events[${i}].n is not a name of [a-z0-9_.:-], at most 48`);
		for (const k of Object.keys(e)) if (k !== 't' && k !== 'n' && k !== 'p') return bad(`events[${i}].${k} is not a known field`);
		if (e.p === undefined) {
			out.push({ t: Math.round(e.t), n: e.n });
			continue;
		}
		if (!isRecord(e.p)) return bad(`events[${i}].p is not an object`);
		const p: Record<string, Prop> = {};
		for (const [k, val] of Object.entries(e.p)) {
			if (!NAME.test(k)) return bad(`events[${i}].p key ${JSON.stringify(k.slice(0, 48))} is not a name`);
			if (val === null || typeof val === 'boolean' || (typeof val === 'number' && Number.isFinite(val)) || shortString(val)) p[k] = val;
			else return bad(`events[${i}].p.${k} is not a string of at most ${MAX_VALUE}, a finite number, a boolean or null`);
		}
		out.push({ t: Math.round(e.t), n: e.n, p });
	}
	return { ok: true, value: { v: 1, sid: sid as string, vid: vid as string, pv: pv as string, seq, page, ab, src: { first: first.value, cur: cur.value }, events: out } };
}

/** A coarse reading of a User-Agent: the browser family, the OS family, and whether it is a phone. */
export function readUa(ua: string): Stored['ua'] {
	const browser = /bot|crawl|spider|slurp|headless|lighthouse|preview/i.test(ua)
		? 'bot'
		: /Edg\//.test(ua)
			? 'edge'
			: /OPR\/|Opera/.test(ua)
				? 'opera'
				: /Firefox\/|FxiOS/.test(ua)
					? 'firefox'
					: /Chrome\/|CriOS|Chromium/.test(ua)
						? 'chrome'
						: /Safari\//.test(ua)
							? 'safari'
							: 'other';
	const os = /iPhone|iPad|iPod/.test(ua)
		? 'ios'
		: /Android/.test(ua)
			? 'android'
			: /CrOS/.test(ua)
				? 'chromeos'
				: /Mac OS X|Macintosh/.test(ua)
					? 'macos'
					: /Windows/.test(ua)
						? 'windows'
						: /Linux/.test(ua)
							? 'linux'
							: 'other';
	return { browser, os, mobile: /Mobi|iPhone|Android.*Mobile/.test(ua) };
}

/** `v1/2026-12-05/14/<sid>-<seq>-<pv>.json` for a batch received at `now`. */
export function objectKey(now: Date, b: Pick<Batch, 'sid' | 'seq' | 'pv'>): string {
	const iso = now.toISOString();
	return `v1/${iso.slice(0, 10)}/${iso.slice(11, 13)}/${b.sid}-${b.seq}-${b.pv}.json`;
}

/** `POST /e`: check the batch and store it. 204 when stored, 400 with the reason when not. */
export async function collect(request: Request, env: Env, now: Date): Promise<Response> {
	if (request.method !== 'POST') return plain('Events are sent with POST.', 405, { allow: 'POST' });
	const client = request.headers.get('cf-connecting-ip') ?? 'unknown';
	if (!(await env.EVENTS_LIMIT.limit({ key: client })).success) return plain('Too many event batches; slow down.', 429);
	const declared = Number(request.headers.get('content-length') ?? '0');
	if (declared > MAX_BODY) return plain(`Body over ${MAX_BODY} bytes.`, 413);
	const bytes = await request.arrayBuffer();
	if (bytes.byteLength > MAX_BODY) return plain(`Body over ${MAX_BODY} bytes.`, 413);
	let body: unknown;
	try {
		body = JSON.parse(new TextDecoder().decode(bytes));
	} catch {
		return plain('Body is not JSON.', 400);
	}
	const checked = checkBatch(body);
	if (!checked.ok) return plain(`Bad batch: ${checked.why}.`, 400);
	const batch = checked.value;
	const cf = request.cf;
	const stored: Stored = {
		...batch,
		at: now.toISOString(),
		country: typeof cf?.country === 'string' ? cf.country : null,
		colo: typeof cf?.colo === 'string' ? cf.colo : null,
		ua: readUa(request.headers.get('user-agent') ?? ''),
	};
	await env.EVENTS.put(objectKey(now, batch), JSON.stringify(stored), {
		httpMetadata: { contentType: 'application/json' },
	});
	return new Response(null, { status: 204, headers: { 'cache-control': 'no-store' } });
}

/** Objects one export response reads; the rest is behind the cursor in its last line. */
const EXPORT_PAGE = 500;
/** R2 reads in flight at once. */
const PARALLEL = 25;

/**
 * `GET /e/export?day=YYYY-MM-DD[&hour=HH][&cursor=...]`: the stored batches as ndjson, one per line, oldest key first.
 * A response holds at most EXPORT_PAGE batches; when more remain, its last line is `{"next":"<cursor>"}`, to pass back
 * as `cursor`.
 */
export async function exportEvents(request: Request, env: Env, url: URL): Promise<Response> {
	if (request.method !== 'GET') return plain('The export is read with GET.', 405, { allow: 'GET' });
	if (!env.EVENTS_TOKEN) return plain('EVENTS_TOKEN is not set on the worker.', 503);
	if (!(await tokenMatches(request.headers.get('authorization') ?? '', env.EVENTS_TOKEN))) {
		return plain('Send Authorization: Bearer <EVENTS_TOKEN>.', 401, { 'www-authenticate': 'Bearer' });
	}
	const day = url.searchParams.get('day') ?? '';
	const hour = url.searchParams.get('hour');
	if (!/^\d{4}-\d{2}-\d{2}$/.test(day)) return plain('day is YYYY-MM-DD.', 400);
	if (hour !== null && !/^([01]\d|2[0-3])$/.test(hour)) return plain('hour is 00 to 23.', 400);
	const prefix = `v1/${day}/${hour === null ? '' : `${hour}/`}`;
	const listed = await env.EVENTS.list({ prefix, cursor: url.searchParams.get('cursor') ?? undefined, limit: EXPORT_PAGE });
	const keys = listed.objects.map((o) => o.key);
	const lines: string[] = [];
	for (let i = 0; i < keys.length; i += PARALLEL) {
		const got = await Promise.all(keys.slice(i, i + PARALLEL).map((k) => env.EVENTS.get(k)));
		for (const o of got) if (o !== null) lines.push((await o.text()).replace(/\n/g, ' '));
	}
	if (listed.truncated) lines.push(JSON.stringify({ next: listed.cursor }));
	return new Response(lines.length ? `${lines.join('\n')}\n` : '', {
		headers: { 'content-type': 'application/x-ndjson; charset=utf-8', 'cache-control': 'no-store' },
	});
}

/** Whether `header` is `Bearer <token>`, compared in constant time over SHA-256 digests (equal lengths). */
async function tokenMatches(header: string, token: string): Promise<boolean> {
	const m = /^Bearer (.+)$/.exec(header);
	if (!m) return false;
	const enc = new TextEncoder();
	const [a, b] = await Promise.all([crypto.subtle.digest('SHA-256', enc.encode(m[1])), crypto.subtle.digest('SHA-256', enc.encode(token))]);
	return crypto.subtle.timingSafeEqual(a, b);
}

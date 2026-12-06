/**
 * First-party analytics: events batched and sent with sendBeacon to this site's own worker (`POST /e`,
 * worker/events.ts), which stores each batch in R2 for scripts/events.ts to read. No third party, no cookie (the
 * worker's A/B cookie aside), no IP stored; a browser sending Global Privacy Control or Do Not Track sends nothing.
 *
 * `startTracking` (once; later calls do nothing) records:
 * - `view`: the page, the viewport, the device's preferences; again after each client-router swap (client/nav.ts);
 * - `section` the first time a `section[id]` or `[data-track-view]` element is at least 40% in view (prop `id`);
 * - `click` on an element with `data-track` (prop `id`) and on a link to another host (prop `href`);
 * - `scroll` at 25, 50, 75 and 100% of the page, once each (prop `depth`);
 * - `engaged` with each flush: milliseconds the page was visible with an interaction in the last 30 s (prop `ms`).
 * `track(name, props)` adds any other event (`film.play`, `film.chapter`, ...).
 *
 * Every batch carries the visitor (`bz.vid`, localStorage), the session (`bz.sid`, one tab, sessionStorage), the page
 * load, the A/B arms and audience the worker served (`<meta name="bz-ab" content="hero=b;aud=rust">`) and the source:
 * the browser's first touch (`bz.src`, kept) and this load's.
 */
import { PAGE } from './page';

export type Prop = string | number | boolean | null;
type Event = { t: number; n: string; p?: Record<string, Prop> };
type Touch = {
	ref: string | null;
	utm_source: string | null;
	utm_medium: string | null;
	utm_campaign: string | null;
	ref_param: string | null;
	landing: string;
	at: string;
};

const MAX_VALUE = 300;
const MAX_BATCH = 150;
const FLUSH_MS = 20_000;
const IDLE_MS = 30_000;
const NAME = /^[a-z0-9_.:-]{1,48}$/;

const optedOut = (): boolean => {
	const nav = navigator as Navigator & { globalPrivacyControl?: boolean };
	return nav.globalPrivacyControl === true || navigator.doNotTrack === '1';
};

let state: {
	endpoint: string;
	base: Omit<Batch, 'seq' | 'events' | 'page'>;
	queue: Event[];
} | null = null;
/** Before startTracking (a module's top level), events wait here. */
const early: Event[] = [];

type Batch = {
	v: 1;
	sid: string;
	vid: string;
	pv: string;
	seq: number;
	page: string;
	ab: string;
	src: { first: Touch; cur: Touch };
	events: Event[];
};

const hex = (bytes: number) => Array.from(crypto.getRandomValues(new Uint8Array(bytes)), (b) => b.toString(16).padStart(2, '0')).join('');

/** A stored id, made the first time; a fresh one each call when the storage is refused (private mode, blocked). */
function storedId(storage: () => Storage, key: string): string {
	try {
		const s = storage();
		const got = s.getItem(key);
		if (got && /^[0-9a-f]{32}$/.test(got)) return got;
		const id = hex(16);
		s.setItem(key, id);
		return id;
	} catch {
		return hex(16);
	}
}

const clip = (v: Prop): Prop => (typeof v === 'string' && v.length > MAX_VALUE ? v.slice(0, MAX_VALUE) : v);

/** Record an event. Names are `[a-z0-9_.:-]`, at most 48; string props are cut to 300 characters. */
export function track(name: string, props?: Record<string, Prop>): void {
	if (optedOut() || !NAME.test(name)) return;
	const e: Event = { t: Math.round(performance.now()), n: name };
	if (props) {
		const p: Record<string, Prop> = {};
		for (const [k, v] of Object.entries(props)) if (NAME.test(k)) p[k] = clip(v);
		e.p = p;
	}
	if (!state) {
		if (early.length < MAX_BATCH) early.push(e);
		return;
	}
	state.queue.push(e);
	if (state.queue.length >= MAX_BATCH) flush();
}

function touch(): Touch {
	const q = new URLSearchParams(location.search);
	let ref: string | null = null;
	try {
		ref = document.referrer ? new URL(document.referrer).host : null;
	} catch {}
	return {
		ref,
		utm_source: q.get('utm_source'),
		utm_medium: q.get('utm_medium'),
		utm_campaign: q.get('utm_campaign'),
		ref_param: q.get('ref'),
		landing: location.pathname,
		at: new Date().toISOString().slice(0, 10),
	};
}

/** The browser's first touch, kept in localStorage; this load's when none is kept or storage is refused. */
function firstTouch(cur: Touch): Touch {
	try {
		const kept = localStorage.getItem('bz.src');
		if (kept) return JSON.parse(kept) as Touch;
		localStorage.setItem('bz.src', JSON.stringify(cur));
	} catch {}
	return cur;
}

// Engagement: time visible with an interaction in the last IDLE_MS, counted lazily up to `counted`.
let engaged = 0;
let sentEngaged = -1;
let lastInput: number | null = null;
let counted = 0;
/** Kept by the visibilitychange handler, which must count the visible stretch before it flips. */
let visible = document.visibilityState === 'visible';

function account(now: number): void {
	if (lastInput === null || !visible) return;
	const end = Math.min(now, lastInput + IDLE_MS);
	if (end > counted) {
		engaged += end - counted;
		counted = end;
	}
}

function poke(): void {
	const now = performance.now();
	account(now);
	if (!visible) return;
	lastInput = now;
	counted = Math.max(counted, now);
}

let seq = 0;

function nextSeq(): number {
	try {
		const n = Number(sessionStorage.getItem('bz.seq') ?? '0');
		sessionStorage.setItem('bz.seq', String(n + 1));
		return n;
	} catch {
		return seq++;
	}
}

/** Send what is queued, with the engagement so far. */
function flush(): void {
	if (!state) return;
	account(performance.now());
	const ms = Math.round(engaged);
	if (ms !== sentEngaged && ms > 0) {
		state.queue.push({ t: Math.round(performance.now()), n: 'engaged', p: { ms } });
		sentEngaged = ms;
	}
	if (state.queue.length === 0) return;
	const events = state.queue.splice(0, MAX_BATCH);
	const batch: Batch = { ...state.base, seq: nextSeq(), page: location.pathname, events };
	if (typeof navigator.sendBeacon === 'function') {
		navigator.sendBeacon(state.endpoint, new Blob([JSON.stringify(batch)], { type: 'application/json' }));
	}
	if (state.queue.length) flush();
}

function view(): void {
	const mq = (q: string) => matchMedia(q).matches;
	track('view', {
		path: location.pathname,
		hash: location.hash || null,
		w: innerWidth,
		h: innerHeight,
		dpr: devicePixelRatio,
		scheme: mq('(prefers-color-scheme: dark)') ? 'dark' : 'light',
		reduced_motion: mq('(prefers-reduced-motion: reduce)'),
		webgpu: 'gpu' in navigator,
		lang: navigator.language,
		tz: Intl.DateTimeFormat().resolvedOptions().timeZone ?? null,
		touch: mq('(pointer: coarse)'),
	});
}

// Sections seen, by id, once per page view.
let seen = new Set<string>();
let observer: IntersectionObserver | null = null;

function observeSections(): void {
	observer?.disconnect();
	seen = new Set();
	observer = new IntersectionObserver(
		(entries) => {
			for (const e of entries) {
				const el = e.target as HTMLElement;
				const id = el.dataset.trackView || el.id;
				if (!id || seen.has(id) || !e.isIntersecting) continue;
				// 40% of the element, or 40% of the viewport for one taller than 2.5 screens.
				if (e.intersectionRatio >= 0.4 || e.intersectionRect.height >= 0.4 * innerHeight) {
					seen.add(id);
					track('section', { id });
				}
			}
		},
		{ threshold: Array.from({ length: 11 }, (_, i) => i / 10) },
	);
	for (const el of document.querySelectorAll('section[id], [data-track-view]')) observer.observe(el);
}

let depths = new Set<number>();

function onScroll(): void {
	const doc = document.documentElement;
	const frac = (scrollY + innerHeight) / Math.max(doc.scrollHeight, 1);
	for (const d of [25, 50, 75, 100]) {
		if (frac * 100 >= d - 0.5 && !depths.has(d)) {
			depths.add(d);
			track('scroll', { depth: d });
		}
	}
}

function onClick(ev: MouseEvent): void {
	const target = ev.target instanceof Element ? ev.target : null;
	if (!target) return;
	const tagged = target.closest<HTMLElement>('[data-track]');
	const link = target.closest<HTMLAnchorElement>('a[href]');
	let href: string | null = null;
	if (link) {
		try {
			const u = new URL(link.href, location.href);
			if ((u.protocol === 'http:' || u.protocol === 'https:') && u.host !== location.host) href = u.href;
		} catch {}
	}
	if (tagged || href) track('click', { id: tagged?.dataset.track ?? null, href });
}

/** Start recording and sending to `endpoint` (`/blaze/e`). Idempotent; does nothing under GPC or Do Not Track. */
export function startTracking(opts: { endpoint: string }): void {
	if (state || optedOut()) return;
	const meta = document.querySelector<HTMLMetaElement>('meta[name="bz-ab"]')?.content ?? '';
	const cur = touch();
	state = {
		endpoint: opts.endpoint,
		base: {
			v: 1,
			sid: storedId(() => sessionStorage, 'bz.sid'),
			vid: storedId(() => localStorage, 'bz.vid'),
			pv: hex(8),
			ab: meta.slice(0, 200),
			src: { first: firstTouch(cur), cur },
		},
		queue: early.splice(0),
	};
	poke();
	view();
	observeSections();
	onScroll();

	const passive = { passive: true, capture: true };
	for (const type of ['pointerdown', 'keydown', 'wheel', 'touchstart'] as const) addEventListener(type, poke, passive);
	let lastMove = 0;
	addEventListener(
		'pointermove',
		() => {
			const now = performance.now();
			if (now - lastMove > 1000) {
				lastMove = now;
				poke();
			}
		},
		passive,
	);
	addEventListener('scroll', () => (poke(), onScroll()), passive);
	addEventListener('click', onClick, { capture: true });
	document.addEventListener('visibilitychange', () => {
		if (document.visibilityState === 'hidden') {
			account(performance.now());
			visible = false;
			lastInput = null;
			flush();
		} else {
			visible = true;
			poke();
		}
	});
	addEventListener('pagehide', flush);
	addEventListener(PAGE, () => {
		depths = new Set();
		view();
		observeSections();
		onScroll();
	});
	setInterval(() => {
		if (state?.queue.length) flush();
	}, FLUSH_MS);
}

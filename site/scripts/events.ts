/**
 * Read the site's analytics for a day (or an hour) and print a digest for a person or an LLM.
 *
 *   bun site/scripts/events.ts --day 2026-12-05 [--hour 14] [--raw] [--origin https://ix.dev/blaze]
 *
 * Fetches `GET <origin>/e/export` (worker/events.ts) with the token in /Volumes/Projects/api/blaze-site-events-token
 * (or $EVENTS_TOKEN), following its cursor. `--raw` prints the stored batches as ndjson; otherwise a markdown digest:
 * totals, then per audience and per A/B arm the sessions, median engaged time, sections reached, clicks, the film and
 * the copy buttons, then sources, countries, devices, and one line per session.
 */
import { parseArgs } from 'node:util';

type Prop = string | number | boolean | null;
type Touch = Partial<Record<'ref' | 'utm_source' | 'utm_medium' | 'utm_campaign' | 'ref_param' | 'landing' | 'at', string | null>>;
type Stored = {
	sid: string;
	vid: string;
	pv: string;
	seq: number;
	page: string;
	ab: string;
	src: { first: Touch; cur: Touch };
	events: { t: number; n: string; p?: Record<string, Prop> }[];
	at: string;
	country: string | null;
	ua: { browser: string; os: string; mobile: boolean };
};

const { values: args } = parseArgs({
	options: {
		day: { type: 'string' },
		hour: { type: 'string' },
		raw: { type: 'boolean', default: false },
		origin: { type: 'string', default: 'https://ix.dev/blaze' },
		'token-file': { type: 'string', default: '/Volumes/Projects/api/blaze-site-events-token' },
	},
});
if (!args.day) throw new Error('usage: bun site/scripts/events.ts --day YYYY-MM-DD [--hour HH] [--raw] [--origin URL]');
const token = (process.env.EVENTS_TOKEN ?? (await Bun.file(args['token-file']!).text())).trim();

async function fetchAll(): Promise<Stored[]> {
	const out: Stored[] = [];
	let cursor: string | null = null;
	for (let page = 0; page < 1000; page++) {
		const q = new URLSearchParams({ day: args.day! });
		if (args.hour) q.set('hour', args.hour.padStart(2, '0'));
		if (cursor) q.set('cursor', cursor);
		const res = await fetch(`${args.origin}/e/export?${q}`, {
			headers: { authorization: `Bearer ${token}` },
			signal: AbortSignal.timeout(60_000),
		});
		if (!res.ok) throw new Error(`export: ${res.status} ${await res.text()}`);
		cursor = null;
		for (const line of (await res.text()).split('\n')) {
			if (!line) continue;
			const row = JSON.parse(line) as Stored | { next: string };
			if ('next' in row) cursor = row.next;
			else out.push(row);
		}
		if (!cursor) return out;
	}
	throw new Error('export: over 1000 pages');
}

const batches = await fetchAll();
if (args.raw) {
	for (const b of batches) console.log(JSON.stringify(b));
	process.exit(0);
}

type Session = {
	sid: string;
	vid: string;
	start: string;
	aud: string;
	arms: Map<string, string>;
	first: Touch;
	country: string;
	device: string;
	events: { n: string; p: Record<string, Prop> }[];
	engagedMs: number;
};

/** `hero=b;aud=rust` to its pairs. */
const pairs = (ab: string) => new Map(ab.split(';').filter(Boolean).map((kv) => kv.split('=', 2) as [string, string]));

function sessions(): Session[] {
	const bySid = new Map<string, Stored[]>();
	for (const b of batches) bySid.set(b.sid, [...(bySid.get(b.sid) ?? []), b]);
	const out: Session[] = [];
	for (const [sid, list] of bySid) {
		list.sort((a, b) => a.at.localeCompare(b.at) || a.seq - b.seq);
		const head = list[0]!;
		const ab = pairs(list.find((b) => b.ab)?.ab ?? '');
		const aud = ab.get('aud') ?? 'none';
		ab.delete('aud');
		// Events in page-load order (by each load's first batch), then by time within the load.
		const loads = [...new Set(list.map((b) => b.pv))];
		const events = list
			.flatMap((b) => b.events.map((e) => ({ load: loads.indexOf(b.pv), t: e.t, n: e.n, p: e.p ?? {} })))
			.sort((a, b) => a.load - b.load || a.t - b.t);
		const engaged = new Map<number, number>();
		for (const e of events) if (e.n === 'engaged' && typeof e.p.ms === 'number') engaged.set(e.load, Math.max(engaged.get(e.load) ?? 0, e.p.ms));
		out.push({
			sid,
			vid: head.vid,
			start: head.at,
			aud,
			arms: ab,
			first: head.src.first,
			country: head.country ?? '?',
			device: `${head.ua.mobile ? 'mobile' : 'desktop'} ${head.ua.os}/${head.ua.browser}`,
			events: events.map(({ n, p }) => ({ n, p })),
			engagedMs: [...engaged.values()].reduce((s, x) => s + x, 0),
		});
	}
	return out.sort((a, b) => a.start.localeCompare(b.start));
}

const all = sessions();
const pct = (n: number, d: number) => (d ? `${Math.round((100 * n) / d)}%` : '-');
const median = (xs: number[]) => {
	if (!xs.length) return 0;
	const s = [...xs].sort((a, b) => a - b);
	return s.length % 2 ? s[(s.length - 1) / 2]! : (s[s.length / 2 - 1]! + s[s.length / 2]!) / 2;
};
const has = (s: Session, n: string, pred: (p: Record<string, Prop>) => boolean = () => true) => s.events.some((e) => e.n === n && pred(e.p));
const chapterOf = (p: Record<string, Prop>) => [p.index, p.chapter, p.i].find((x): x is number => typeof x === 'number');
const maxChapter = (s: Session) => Math.max(-1, ...s.events.filter((e) => e.n === 'film.chapter').map((e) => chapterOf(e.p) ?? -1));
const clickIds = (s: Session) => new Set(s.events.filter((e) => e.n === 'click' && typeof e.p.id === 'string').map((e) => e.p.id as string));
const sectionIds = (s: Session) => new Set(s.events.filter((e) => e.n === 'section' && typeof e.p.id === 'string').map((e) => e.p.id as string));
const counts = <T>(xs: T[]) => [...xs.reduce((m, x) => m.set(x, (m.get(x) ?? 0) + 1), new Map<T, number>())].sort((a, b) => b[1] - a[1]);
const row = (cells: (string | number)[]) => `| ${cells.join(' | ')} |`;
const table = (head: string[], rows: (string | number)[][]) => [row(head), row(head.map(() => '---')), ...rows.map(row)];

/** The per-group tables: summary, sections reached, clicks. */
function groupTables(title: string, key: (s: Session) => string): string[] {
	const groups = counts(all.map(key)).map(([g]) => g);
	const of = (g: string) => all.filter((s) => key(s) === g);
	const lines = [`## By ${title}`, ''];
	lines.push(
		...table(
			[title, 'sessions', 'median engaged s', 'scroll 50%', 'film.play', 'median max chapter', 'film.end', 'copy'],
			groups.map((g) => {
				const ss = of(g);
				const chapters = ss.filter((s) => has(s, 'film.play')).map(maxChapter);
				return [
					g,
					ss.length,
					(median(ss.map((s) => s.engagedMs)) / 1000).toFixed(1),
					pct(ss.filter((s) => has(s, 'scroll', (p) => Number(p.depth) >= 50)).length, ss.length),
					pct(ss.filter((s) => has(s, 'film.play')).length, ss.length),
					chapters.length ? median(chapters) : '-',
					pct(ss.filter((s) => has(s, 'film.end')).length, ss.length),
					pct(ss.filter((s) => [...clickIds(s)].some((id) => id === 'copy-install' || id === 'copy-agent')).length, ss.length),
				];
			}),
		),
		'',
	);
	const sections = counts(all.flatMap((s) => [...sectionIds(s)])).map(([id]) => id);
	if (sections.length) {
		lines.push(`Sections reached (% of sessions):`, '');
		lines.push(...table(['section', ...groups], sections.map((id) => [id, ...groups.map((g) => pct(of(g).filter((s) => sectionIds(s).has(id)).length, of(g).length))])), '');
	}
	const clicks = counts(all.flatMap((s) => [...clickIds(s)])).slice(0, 15).map(([id]) => id);
	if (clicks.length) {
		lines.push(`Clicks by id (% of sessions, top 15):`, '');
		lines.push(...table(['click', ...groups], clicks.map((id) => [id, ...groups.map((g) => pct(of(g).filter((s) => clickIds(s).has(id)).length, of(g).length))])), '');
	}
	return lines;
}

/** A session's events as one line: runs of the same name merged, ids and depths kept. */
function story(s: Session): string {
	const label = (e: Session['events'][number]): string => {
		if (e.n === 'click') return `click:${e.p.id ?? URL.parse(String(e.p.href))?.host ?? '?'}`;
		if (e.n === 'section') return `§${e.p.id}`;
		if (e.n === 'scroll') return `scroll${e.p.depth}`;
		if (e.n === 'film.chapter') return `film.ch${chapterOf(e.p) ?? '?'}`;
		if (e.n === 'view') return `view${e.p.path === '/' || e.p.path === '/blaze/' ? '' : `:${e.p.path}`}`;
		return e.n;
	};
	const parts: string[] = [];
	let last = '';
	let n = 0;
	for (const e of s.events.filter((e) => e.n !== 'engaged').map(label)) {
		if (e === last) n++;
		else {
			if (last) parts.push(n > 1 ? `${last}×${n}` : last);
			last = e;
			n = 1;
		}
	}
	if (last) parts.push(n > 1 ? `${last}×${n}` : last);
	const src = s.first.utm_source ?? s.first.ref_param ?? s.first.ref ?? 'direct';
	const arms = [...s.arms].map(([k, v]) => `${k}=${v}`);
	return `- ${s.start.slice(11, 16)} ${src} [${[s.aud, ...arms].join(' ')}] ${s.country} ${s.device} ${Math.round(s.engagedMs / 1000)}s: ${parts.join(' → ')}`;
}

const out: string[] = [];
out.push(`# blaze site events, ${args.day}${args.hour ? ` ${args.hour}h` : ''} UTC`, '');
out.push(
	`${all.length} sessions, ${new Set(all.map((s) => s.vid)).size} visitors, ${new Set(batches.map((b) => b.pv)).size} page loads, ${batches.length} batches, ${batches.reduce((n, b) => n + b.events.length, 0)} events.`,
	'',
	'Audience is what the worker served from the source (rust, x, hn, github, search, direct, other); arms are the A/B',
	'assignment (worker/experiments.ts). Engaged = visible with input in the last 30 s.',
	'',
);
out.push(...groupTables('audience', (s) => s.aud));
for (const exp of [...new Set(all.flatMap((s) => [...s.arms.keys()]))]) {
	out.push(...groupTables(`${exp} arm`, (s) => s.arms.get(exp) ?? 'none'));
	out.push(`### ${exp} arm × audience (sessions, median engaged s)`, '');
	const auds = counts(all.map((s) => s.aud)).map(([a]) => a);
	const arms = counts(all.map((s) => s.arms.get(exp) ?? 'none')).map(([a]) => a);
	out.push(
		...table(
			['arm', ...auds],
			arms.map((arm) => [
				arm,
				...auds.map((aud) => {
					const ss = all.filter((s) => s.aud === aud && (s.arms.get(exp) ?? 'none') === arm);
					return ss.length ? `${ss.length}, ${(median(ss.map((s) => s.engagedMs)) / 1000).toFixed(1)}` : '-';
				}),
			]),
		),
		'',
	);
}
const top = (title: string, xs: string[], n = 12) => {
	out.push(`## ${title}`, '', ...counts(xs).slice(0, n).map(([k, c]) => `- ${k}: ${c}`), '');
};
top('First-touch referrer hosts', all.map((s) => s.first.ref ?? 'none'));
top('First-touch utm_source / ref', all.map((s) => s.first.utm_source ?? s.first.ref_param ?? 'none'), 8);
top('Countries', all.map((s) => s.country));
top('Devices', all.map((s) => s.device), 10);
out.push(`## Sessions${all.length > 40 ? ` (first 40 of ${all.length})` : ''}`, '', 'time source [audience arms] country device engaged: events', '');
out.push(...all.slice(0, 40).map(story));
console.log(out.join('\n'));

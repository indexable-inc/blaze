/**
 * The home page's A/B experiments, as data. worker/ab.ts assigns each visitor one arm of each experiment (sticky in
 * the `bz_ab` cookie) and rewrites the page's `data-ab="<slot>"` elements before it leaves the worker, so there is no
 * flicker and no client code. The arm and the audience reach the page as `<meta name="bz-ab" content="hero=b;aud=rust">`,
 * which client/lib/track.ts sends with every event batch, and scripts/events.ts splits its digest by both.
 *
 * To add an experiment: add an entry below with its arms' weights and, per slot, the HTML each non-control arm shows
 * (one string, or one per audience with a `default`), then mark the element in the page with `data-ab="<slot>"`. An arm
 * with no entry for a slot keeps the HTML the page ships (the control). Ending one: delete its entry; the cookie's
 * stale `id=arm` pair is dropped on the next visit.
 */

/** Where a visitor came from: worker/ab.ts `audienceOf`. */
export const AUDIENCES = ['rust', 'x', 'hn', 'github', 'search', 'direct', 'other'] as const;
export type Audience = (typeof AUDIENCES)[number];

/** One arm's HTML for a slot: the same for everyone, or by audience with `default` for the rest. */
export type SlotHtml = string | ({ default: string } & Partial<Record<Audience, string>>);

export interface Experiment {
	/** Short and stable: it is the cookie's key and the meta tag's (`[a-z0-9]+`). */
	id: string;
	/** Arm name (`[a-z0-9]+`) to its relative weight. The first arm is the control. */
	arms: Record<string, number>;
	/** Slot name (the page's `data-ab`) to arm to HTML. A missing arm keeps the page's own HTML. */
	slots: Record<string, Record<string, SlotHtml>>;
}

/** None is running: the `hero` headline experiment ended on 2026-12-05, when the page was redesigned around one headline. */
export const EXPERIMENTS: readonly Experiment[] = [];

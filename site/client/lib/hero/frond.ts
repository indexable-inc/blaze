/**
 * A fern's frond: leaflets in pairs along an arching stem, each a triangle from its foot on the stem out to its tip,
 * which stands a little off the stem's arch. One home for the shape: plants.ts builds the frond's card from it, and
 * the trample solve (trample.wgsl.ts) keeps those same triangles out of a body, so a frond clears a body as drawn,
 * not as a flat ribbon down its middle that its leaflets stand off.
 *
 * All of it in the frond's own measure: its height is 1, `y` up it, the arch (local z) the way it leans out.
 */
import { Math } from './dmath';

export const FROND = {
	/** The middle line's arch: at height y it leans out `arch * y * y`. */
	arch: 0.55,
	/** How far a leaflet's tip stands off the arch, further out along it. */
	lift: 0.03,
	/** Pairs of leaflets. */
	n: 7,
	/** The longest leaflet. */
	spread: 0.34,
	/** The lowest leaflet's foot. */
	from: 0.1,
} as const;
/** How far up the stem a leaflet reaches from its foot. */
export const FROND_DY = (1 - FROND.from) / FROND.n;
/** Its middle line's arch at height y. */
export const frondArch = (y: number) => FROND.arch * y * y;
/** Each pair of leaflets: its foot's height `y` on the stem and its length `l` (out from the stem each way). */
export const FROND_LEAFLETS = Array.from({ length: FROND.n }, (_, k) => ({
	y: FROND.from + (k * (1 - FROND.from)) / FROND.n,
	l: FROND.spread * Math.sin((Math.PI * (k + 1.2)) / (FROND.n + 1.6)),
}));

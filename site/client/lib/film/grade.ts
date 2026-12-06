/**
 * The grade of each region of the film: what the final pass (client/lib/film/post.wgsl.ts) does to the formed
 * picture after the tone map, beside a World's `tint`, `sat`, `contrast` and `vignette`. A scene sets
 * `World.grade` to one of `LOOK` (or a `mixGrade` of two, as the light changes); renderer.ts packs it into the
 * post block's uniform slots 84..87.
 */
import type { Rgb } from './math';

export type Grade = {
	/** The colour drawn into the shadows and into the highlights ([1, 1, 1]: none); the brightness is left as it was. */
	shadows: Rgb;
	highlights: Rgb;
	/** The brightness (0..1 of the display) about which the shadows' colour hands over to the highlights'. */
	balance: number;
	/** The black point: this much of the display's range at the bottom goes to black (0.01 is a clean, deep black). */
	black: number;
	/** How far the accent (the spark's fire, orange) keeps its saturation where `sat` holds the rest back (0..1). */
	accent: number;
	/** Sharpening of the upscale from the render size (0.5 if unset; 0 for none). */
	sharpen?: number;
	/** The picture's aspect when wider than the screen (bars above and below), 0 or unset for the whole screen. */
	letterbox?: number;
	/** How warm the bloom turns as it spreads (film's halation), 0..1; 0.35 if unset. */
	halation?: number;
};

export const NEUTRAL: Grade = { shadows: [1, 1, 1], highlights: [1, 1, 1], balance: 0.35, black: 0, accent: 0 };

/** One look per region, in the film's order. */
export const LOOK = {
	/** Dawn above the clouds: rose and amber light over cool, clean shadows. */
	dawn: { shadows: [0.86, 0.94, 1.16], highlights: [1.1, 0.97, 0.9], balance: 0.3, black: 0.012, accent: 0.8 },
	/** The coast in late afternoon: dusty gold, the shadows a little green-blue. */
	gold: { shadows: [0.88, 0.97, 1.12], highlights: [1.05, 1, 0.91], balance: 0.34, black: 0.01, accent: 0.6 },
	/** The same coast at blue hour. */
	blue: { shadows: [0.8, 0.94, 1.22], highlights: [0.96, 0.99, 1.08], balance: 0.36, black: 0.014, accent: 1 },
	/** The storm: near-monochrome steel teal; only the lantern is warm. */
	storm: { shadows: [0.78, 1, 1.1], highlights: [0.9, 1.02, 1.05], balance: 0.4, black: 0.016, accent: 1 },
	/** The glacier at dawn: clean and cold, a little warmth only where the sun lands. */
	comet: { shadows: [0.88, 0.97, 1.14], highlights: [1.03, 1, 0.96], balance: 0.34, black: 0.01, accent: 0.7 },
	/** The summit above the cloud: crystalline blue-white. */
	spire: { shadows: [0.84, 0.95, 1.18], highlights: [0.98, 1, 1.04], balance: 0.36, black: 0.012, accent: 0.8 },
	/** The night of the aurora: greens and violets on black. */
	peaks: { shadows: [0.9, 0.96, 1.14], highlights: [0.96, 1.03, 1], balance: 0.3, black: 0.02, accent: 0.9 },
	/** The descent at golden hour: warm amber, soft brown shadows. */
	descent: { shadows: [0.92, 0.97, 1.1], highlights: [1.06, 1, 0.9], balance: 0.36, black: 0.01, accent: 0.5 },
	/** The end: indigo falling to black. */
	end: { shadows: [0.84, 0.9, 1.22], highlights: [1.02, 0.98, 1.04], balance: 0.3, black: 0.02, accent: 1 },
} satisfies Record<string, Grade>;

/** The grade a share `t` of the way from `a` to `b`. */
export function mixGrade(a: Grade, b: Grade, t: number): Grade {
	const k = Math.min(1, Math.max(0, t));
	const m = (x: number, y: number) => x + (y - x) * k;
	const c = (x: Rgb, y: Rgb): Rgb => [m(x[0], y[0]), m(x[1], y[1]), m(x[2], y[2])];
	return {
		shadows: c(a.shadows, b.shadows),
		highlights: c(a.highlights, b.highlights),
		balance: m(a.balance, b.balance),
		black: m(a.black, b.black),
		accent: m(a.accent, b.accent),
		sharpen: m(a.sharpen ?? 0.5, b.sharpen ?? 0.5),
		letterbox: m(a.letterbox ?? 0, b.letterbox ?? 0),
		halation: m(a.halation ?? 0.35, b.halation ?? 0.35),
	};
}

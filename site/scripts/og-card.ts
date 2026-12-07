/**
 * The link preview's card, one markup for both: static/og.png (scripts/world-art.ts: the ending's night still under
 * it) and static/og.mp4 (scripts/og-video.ts: the same card with nothing under it, laid over each frame of the loop).
 * The logo, the page's headline and its address over a shade that darkens the right, in the page's faces: Jersey 10
 * for the headline (one of its pixels 5 px here, a 2 px ring and a hard drop; styles/home.css `--title-cast`),
 * Departure Mono for the logo and the address. `HEADLINE` is gen/home.ts `headline`: keep them the same.
 */
export const HEADLINE = 'The Rust compiler built for AI agents.';
/** Where a taller picture is cut to the card's height: this percent of what is cut off is above (CSS `object-position`). */
export const STILL_Y = 62;

export type CardOpts = {
	size: [number, number];
	/** The fonts' URLs: Inter, Departure Mono, Jersey 10 (scripts/pictures.ts's `fonts`, in that order). */
	fonts: string[];
	/** The logo's flame (gen/home.ts `flameSvg()`). */
	flame: string;
	/** The picture under the card, fitted as og.png fits it; none leaves the page clear (a screenshot without a background). */
	still?: string;
};

/** The card as a whole page, for Chrome to set and screenshot at `size`. */
export function cardHtml(o: CardOpts): string {
	const [w, h] = o.size;
	const [fontInter, fontDeparture, fontJersey] = o.fonts;
	const ring = [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [-1, -1], [1, -1], [-1, 1]].map(([x, y]) => [x! * 2, y! * 2]);
	const drop = [2, 4, 5].flatMap((d) => [[d - 2, d + 2], [d, d + 2], [d + 2, d + 2], [d + 2, d], [d + 2, d - 2]]);
	const cast = [...ring, ...drop].map(([x, y]) => `${x}px ${y}px 0 #0b100e`).join(', ');
	return `<!doctype html><meta charset="utf-8"><style>
@font-face { font-family: Inter; src: url(${fontInter}) format('woff2'); font-weight: 100 900; }
@font-face { font-family: Departure; src: url(${fontDeparture}) format('woff2'); }
@font-face { font-family: Jersey; src: url(${fontJersey}) format('woff2'); }
html, body { margin: 0; width: ${w}px; height: ${h}px; overflow: hidden; background: ${o.still ? '#121713' : 'transparent'}; }
.still { position: absolute; inset: 0; width: ${w}px; height: ${h}px; object-fit: cover; object-position: 50% ${STILL_Y}%; }
.shade { position: absolute; inset: 0; background: linear-gradient(90deg, rgba(12,16,13,0) 40%, rgba(12,16,13,.5) 70%); }
.logo { position: absolute; left: 56px; top: 44px; display: flex; align-items: flex-end; gap: 16px; color: #fff6dc; font: 400 55px/1 Departure; text-shadow: 5px 0 0 #121713, -5px 0 0 #121713, 0 -5px 0 #121713, 0 5px 0 #121713, 5px 5px 0 #121713, -5px 5px 0 #121713, 5px -5px 0 #121713, -5px -5px 0 #121713, 0 10px 0 #121713, 5px 10px 0 #121713, -5px 10px 0 #121713; }
.logo svg { width: 55px; height: 70px; margin-bottom: 5px; filter: drop-shadow(5px 0 0 #121713) drop-shadow(-5px 0 0 #121713) drop-shadow(0 5px 0 #121713) drop-shadow(0 -5px 0 #121713); }
.words { position: absolute; right: 24px; top: 150px; width: 620px; }
h1 { margin: 0; font: 400 calc(5px * 56 / 3) / 80px Jersey; color: #fbf1d4; text-shadow: ${cast}; -webkit-font-smoothing: none; }
p { margin: 26px 0 0; font: 400 22px/1 Departure; letter-spacing: 0.02em; color: #f6c55a; text-shadow: 2px 2px 0 #0b100e; }
</style>
${o.still ? `<img class="still" src="${o.still}">` : ''}<div class="shade"></div>
<div class="logo">${o.flame}<span>blaze</span></div>
<div class="words"><h1>${HEADLINE}</h1><p>ix.dev/blaze</p></div>`;
}

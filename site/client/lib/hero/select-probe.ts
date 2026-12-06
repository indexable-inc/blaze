/**
 * What scripts/hero-select-check.ts asks of the picture, run in the browser: one thing that can be pointed at, drawn
 * close up with the pointer over it and without, read back from the engine's own targets (Engine.readTargets: the
 * composed picture, each pixel's WHO and the selection pass), and measured against what the thing is: the pixels
 * whose WHO is its own. Then a pick at the middle of what is seen of it, which must name it.
 */
import type { Who } from './mesh';
import { WHO } from './mesh';
import { type StillOpts, still, stillDone, stillShown } from './mount';

export type SelectRun = { who: Who; time: number; zoom: [number, number, number]; follow?: 'fox' | 'robot'; at?: [number, number, number]; plant: boolean };
export type SelectResult = {
	/** Art pixels where the thing is seen. */
	seen: number;
	/** Art pixels of the whole selection (seen or behind something). */
	selected: number;
	/** Pixels of the thing seen that the selection leaves out: must be 0. */
	uncovered: number;
	/** Pixels of the thing seen that the pointer changed (ink on the thing itself): must be 0. */
	onThing: number;
	/** Pixels changed that are neither the selection nor beside it (ink off the line): must be 0. */
	offLine: number;
	/** Pixels just outside where the thing is seen that are not inked (a gap in the closed line): must be 0. */
	gaps: number;
	/** Of those just outside it, how many. */
	ring: number;
	/** Pixels just outside where it is hidden, and how many of them are inked (the dotted line: about half). */
	dotted: number;
	dottedInked: number;
	/** Pixels that changed between the two drawings (the line and the ghost). */
	changed: number;
	/** What a pick at the middle of what is seen of it answered (its WHO, 0 nothing), and what it should. */
	picked: number;
	want: number;
	/** The art pixel picked at (internal), and where the first few faults are, for a look. */
	pickAt: [number, number];
	faults: string[];
};

export async function selectProbe(run: SelectRun): Promise<SelectResult> {
	const canvas = document.createElement('canvas');
	const base: StillOpts = { phone: false, width: 1200, height: 675, time: run.time, zoom: run.zoom, follow: run.follow, at: run.at };
	const take = async (o: StillOpts) => {
		const why = await still(canvas, o);
		if (why) throw new Error(why);
		const s = stillShown()!;
		const t = await s.engine.readTargets();
		const picked = s.picked ? await s.picked : -1;
		const shadow = s.view.shadow;
		await stillDone();
		return { t, picked, shadow };
	};
	const H = WHO[run.who];
	const on = await take({ ...base, hover: run.who, plantSel: run.plant });
	const { w, h, who, sel } = on.t;
	// The middle of what is seen of it: the seen pixel farthest from anything not it (city-block, two sweeps).
	const far = new Int32Array(w * h);
	for (let y = 0; y < h; y++)
		for (let x = 0; x < w; x++) {
			const i = y * w + x;
			far[i] = who[i] !== H ? 0 : Math.min(x > 0 ? far[i - 1] + 1 : 1, y > 0 ? far[i - w] + 1 : 1);
		}
	let best = -1;
	for (let y = h - 1; y >= 0; y--)
		for (let x = w - 1; x >= 0; x--) {
			const i = y * w + x;
			if (who[i] !== H) continue;
			far[i] = Math.min(far[i], x < w - 1 ? far[i + 1] + 1 : 1, y < h - 1 ? far[i + w] + 1 : 1);
			if (best < 0 || far[i] > far[best]) best = i;
		}
	const bx = best % w;
	const by = Math.floor(best / w);
	const [side, sx, sy] = on.shadow;
	const off = await take({ ...base, pick: [(bx + 0.5) * side - sx, (by + 0.5) * side - sy] });
	const a = on.t.comp;
	const b = off.t.comp;
	const diff = (i: number) => a[i * 4] !== b[i * 4] || a[i * 4 + 1] !== b[i * 4 + 1] || a[i * 4 + 2] !== b[i * 4 + 2];
	// The ink's colour: the commonest among the changed pixels outside the selection.
	const counts = new Map<number, number>();
	for (let i = 0; i < w * h; i++) if (!sel[i] && diff(i)) counts.set((a[i * 4] << 16) | (a[i * 4 + 1] << 8) | a[i * 4 + 2], (counts.get((a[i * 4] << 16) | (a[i * 4 + 1] << 8) | a[i * 4 + 2]) ?? 0) + 1);
	const ink = [...counts].sort((p, q) => q[1] - p[1])[0]?.[0] ?? -1;
	const inked = (i: number) => ((a[i * 4] << 16) | (a[i * 4 + 1] << 8) | a[i * 4 + 2]) === ink;
	const r: SelectResult = { seen: 0, selected: 0, uncovered: 0, onThing: 0, offLine: 0, gaps: 0, ring: 0, dotted: 0, dottedInked: 0, changed: 0, picked: off.picked, want: H, pickAt: [bx, by], faults: [] };
	const fault = (what: string, x: number, y: number) => {
		if (r.faults.length < 8) r.faults.push(`${what} at ${x},${y}`);
	};
	for (let y = 1; y < h - 1; y++)
		for (let x = 1; x < w - 1; x++) {
			const i = y * w + x;
			const nb = [i - 1, i + 1, i - w, i + w];
			if (sel[i]) r.selected++;
			if (diff(i)) r.changed++;
			if (who[i] === H) {
				r.seen++;
				if (!sel[i]) (r.uncovered++, fault('uncovered', x, y));
				if (diff(i)) (r.onThing++, fault('ink on the thing', x, y));
				continue;
			}
			if (sel[i]) continue;
			const besideSeen = nb.some((q) => sel[q] && who[q] === H);
			const besideHidden = nb.some((q) => sel[q]);
			if (besideSeen) {
				r.ring++;
				if (!inked(i)) (r.gaps++, fault('gap', x, y));
			} else if (besideHidden) {
				r.dotted++;
				if (inked(i)) r.dottedInked++;
			} else if (diff(i)) {
				r.offLine++;
				fault('ink off the line', x, y);
			}
		}
	return r;
}

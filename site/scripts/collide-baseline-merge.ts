/**
 * The git merge driver for scripts/hero-collide-baseline.json (site/.gitattributes names it; site/README.md says how to
 * set it up): a three-way merge entry by entry, keyed as the ratchet keys a breach (kind, who, part, into), so two lanes
 * that each moved some breaches merge without a text conflict over the JSON.
 *
 *   bun site/scripts/collide-baseline-merge.ts <ancestor %O> <ours %A> <theirs %B>   (the result is written over ours)
 *
 * An entry one side changed and the other left takes the change (an edit, an addition or a removal). An entry both
 * changed takes the looser of the two, since the ratchet fails on a breach missing or deeper than its entry: the
 * deeper worst (with its `at`) and both sides' acts; one side removed and the other changed keeps the changed one.
 * Each such choice is printed. A side that is not a baseline (conflict markers, say) fails the merge, naming it.
 */
type Entry = { kind: string; who: string; part: string; into: string; worst: number; at: string; acts: string[]; note?: string };

const [baseFile, oursFile, theirsFile] = Bun.argv.slice(2);
if (!theirsFile) throw new Error('collide-baseline-merge: give <ancestor> <ours> <theirs> (git: %O %A %B)');

const read = async (file: string, side: string): Promise<Entry[]> => {
	const text = await Bun.file(file).text();
	if (side === 'ancestor' && !text.trim()) return []; // (added on both sides: git hands an empty ancestor)
	try {
		return (JSON.parse(text) as { breaches: Entry[] }).breaches;
	} catch (e) {
		console.error(`collide-baseline-merge: ${side} (${file}) is not a baseline: ${(e as Error).message}`);
		process.exit(1);
	}
};
const [base, ours, theirs] = await Promise.all([read(baseFile, 'ancestor'), read(oursFile, 'ours'), read(theirsFile, 'theirs')]);

const key = (e: Entry) => `${e.kind} | ${e.who} ${e.part} | ${e.into}`;
const same = (a: Entry, b: Entry) => JSON.stringify(a) === JSON.stringify(b);
const [B, O, T] = [base, ours, theirs].map((l) => new Map(l.map((e) => [key(e), e])));

const merged: Entry[] = [];
// (The ancestor's order, then additions sorted: a merge and the rebase the other way round write the same file.)
for (const k of new Set([...B.keys(), ...[...O.keys(), ...T.keys()].sort()])) {
	const [b, o, t] = [B.get(k), O.get(k), T.get(k)];
	if (!o && !t) continue; // removed on both sides
	if (o && t) {
		if (same(o, t) || (b && same(b, t))) merged.push(o);
		else if (b && same(b, o)) merged.push(t);
		else {
			const deeper = t.worst > o.worst ? t : o;
			merged.push({ ...deeper, acts: [...new Set([...o.acts, ...t.acts])].sort() });
			console.error(`collide-baseline-merge: ${k}: changed on both sides, kept ${deeper.worst} mm and both sides' acts`);
		}
		continue;
	}
	const kept = (o ?? t) as Entry;
	if (!b) merged.push(kept); // added on one side
	else if (!same(b, kept)) {
		merged.push(kept);
		console.error(`collide-baseline-merge: ${k}: removed on one side and changed on the other, kept the change`);
	} // else removed on one side, untouched on the other: gone
}
await Bun.write(oursFile, `${JSON.stringify({ breaches: merged }, null, '\t')}\n`);

/**
 * What the robot and the fox of the home scene do, and when: one line each time either changes its act, its gait or
 * its posture, with the second, the place and the heading. It runs the simulation the stills run (seed 1, nobody
 * touching anything, clear weather held), headless, in well under a second: the way to find the second to hand
 * `hero-shot.ts --times` when a walk, a trot, a sit or an errand is to be looked at, instead of guessing. (A still
 * asked for more than three days, 216 s, past where the last one stood starts the simulation afresh a day before
 * it, story.ts `simAt`: the seconds here match a sheet whose first frame is inside the first 216 s.)
 *   bun scripts/hero-timeline.ts --near -0.6,-1.2,0.9    # only while the fox is within 0.9 m of that point (x, z)
 *
 *   bun scripts/hero-timeline.ts                         # the first day (72 s)
 *   bun scripts/hero-timeline.ts --from 40 --to 62       # the first night
 *   bun scripts/hero-timeline.ts --to 600 --only kettle  # only the lines that name `kettle` (an act, a gait, a posture)
 *   bun scripts/hero-timeline.ts --weather rain          # under a weather held all day (hero-shot's `12:rain`)
 *   bun scripts/hero-timeline.ts --who fox               # one of them
 *   bun scripts/hero-timeline.ts --rehearse "stretch:1.5@edge:2.36;wave:1.4@edge" --who robot --to 40
 *                                                        # the seconds of hero-shot's `--rehearse` acts, the same text
 *
 * `--strikes` lists the lightning instead (sky.ts `strikesAt`), one line a stroke: the second, the hour (seconds into
 * the 72 s day, and how much night), the distance, the return strokes (ms after the first), whether the stroke is in
 * front of the eye (`ahead`, `side`, `behind`: engine.ts `boltPlace`), and what the picture shows: `bolt` (its
 * brightness a few ms in, and where across the picture), `sheet` (too far for a bolt) or `light` (behind the eye).
 *   bun scripts/hero-timeline.ts --strikes --weather storm --to 600 [--seed 1] [--near-m 1200] [--bolt]
 *                                                        # a held storm (hero-shot's `t:storm`); without --weather a
 *                                                        # visit's own weather; --near-m: only strokes nearer; --bolt:
 *                                                        # only those that draw one. Hand `--times <second + 0.01>:storm`.
 */
import { boltPlace } from '../client/lib/hero/engine';
import { DT, Sim, rehearsal } from '../client/lib/hero/behave';
import { PITCH, YAW } from '../client/lib/hero/mount';
import { layWorld } from '../client/lib/hero/scene';
import { BOLT_FAR, DAY, type Spell, type Strike, hour, strikesAt, weatherAt } from '../client/lib/hero/sky';
import { REST } from '../client/lib/hero/story';

const arg = (name: string) => {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
};
const from = Number(arg('from') ?? 0);
const to = Number(arg('to') ?? 72);
const only = arg('only');
const who = arg('who');
const near = arg('near')?.split(',').map(Number);
const force = arg('weather') as Spell['force'];

if (process.argv.includes('--strikes')) {
	const spell: Spell = { seed: Number(arg('seed') ?? 1), origin: 0, force };
	const nearM = Number(arg('near-m') ?? Number.POSITIVE_INFINITY);
	const seen = new Map<number, Strike>();
	// (strikesAt gives the cell `time` falls in; a step under any cell's length finds every one.)
	for (let t = Math.max(0, from - 64); t < to; t += 2) for (const st of strikesAt(t, spell)) seen.set(st.at, st);
	let n = 0;
	for (const st of [...seen.values()].sort((a, b) => a.at - b.at)) {
		if (st.at < from || st.at >= to || st.distance >= nearM) continue;
		const place = boltPlace(st.bearing, YAW, PITCH);
		// A few ms in: the first return stroke at its full (as hero-shot's frames of it).
		const bolt = weatherAt(st.at + 0.008, spell).bolt * place.face;
		if (process.argv.includes('--bolt') && bolt <= 0) continue;
		const d = ((st.at % DAY) + DAY) % DAY;
		const facing = place.face >= 1 ? 'ahead' : place.face > 0 ? 'side' : 'behind';
		const shows = bolt > 0 ? `bolt ${bolt.toFixed(2)} at x ${place.x.toFixed(2)}` : st.distance >= BOLT_FAR ? 'sheet' : 'light';
		const strokes = st.strokes.map((k) => Math.round(k.at * 1000)).join(',');
		console.log(`${st.at.toFixed(3).padStart(9)}  day ${d.toFixed(1).padStart(4)} night ${hour(d).night.toFixed(2)}  ${String(Math.round(st.distance)).padStart(5)} m  ${st.strokes.length} strokes (${strokes} ms)  ${facing.padEnd(6)}  ${shows}`);
		n++;
	}
	console.log(`${n} strokes from ${from} to ${to} s (seed ${spell.seed}, ${force ?? "a visit's own weather"})`);
	process.exit(0);
}

// The clearing as the page lays it: the crowns give the shelter the two look for in rain.
layWorld();
const sim = new Sim(1);
// (As story.ts `simAt` begins one for hero-shot's `--rehearse`.)
const rehearse = arg('rehearse');
if (rehearse) sim.rehearse(rehearsal(rehearse));
const last = ['', ''];
for (let i = 0; i < to / DT; i++) {
	// (As the stills are stepped, mount.ts `shot`: the weather held, clear unless another is named.)
	sim.step({ ...REST, weather: weatherAt(sim.time, { seed: 1, origin: 0, force: force ?? 'clear' }) });
	const r = sim.robot;
	const f = sim.fox;
	const now = [
		`${r.act || '-'} ${r.mover.v > 0.05 ? 'walk' : r.mover.face !== null ? 'turn' : 'still'}${r.down ? ' down' : ''}`,
		`${f.act || '-'} ${f.posture} ${f.mover.v > 0.95 ? 'trot' : f.mover.v > 0.05 ? 'walk' : 'still'}${f.asleep ? ' asleep' : ''}`,
	];
	[r, f].forEach((w, k) => {
		const name = k ? 'fox' : 'robot';
		const changed = now[k] !== last[k];
		last[k] = now[k];
		if (near && Math.hypot(f.mover.x - near[0], f.mover.z - near[1]) > (near[2] ?? 0.9)) return;
		if (!changed || sim.time < from || (who && who !== name) || (only && !now[k].includes(only))) return;
		console.log(`${sim.time.toFixed(2).padStart(8)}  ${name.padEnd(5)}  ${now[k].padEnd(28)}  at (${w.mover.x.toFixed(2)}, ${w.mover.z.toFixed(2)}) heading ${w.mover.h.toFixed(2)}`);
	});
}

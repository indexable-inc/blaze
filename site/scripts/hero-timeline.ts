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
 */
import '../client/lib/hero/engine';
import { DT, Sim, rehearsal } from '../client/lib/hero/behave';
import { layWorld } from '../client/lib/hero/scene';
import { type Spell, weatherAt } from '../client/lib/hero/sky';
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

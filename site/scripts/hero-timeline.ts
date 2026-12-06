/**
 * What the robot and the fox of the home scene do, and when: one line each time either changes its act, its gait or
 * its posture, with the second, the place and the heading. It runs the simulation the stills run (seed 1, nobody
 * touching anything, clear weather held), headless, in well under a second: the way to find the second to hand
 * `hero-shot.ts --times` when a walk, a trot, a sit or an errand is to be looked at, instead of guessing. (A still
 * asked for more than three days, 216 s, past where the last one stood starts the simulation afresh a day before
 * it, story.ts `simAt`: the seconds here match a sheet whose first frame is inside the first 216 s.) It runs in Bun,
 * the stills in Chrome, the same to the bit (the simulation's Math is dmath.ts; hero-same-check.ts holds it).
 *   bun scripts/hero-timeline.ts --near -0.6,-1.2,0.9    # only while the fox is within 0.9 m of that point (x, z)
 *
 *   bun scripts/hero-timeline.ts                         # the first day (72 s)
 *   bun scripts/hero-timeline.ts --from 40 --to 62       # the first night
 *   bun scripts/hero-timeline.ts --to 600 --only kettle  # only the lines that name `kettle` (an act, a gait, a posture)
 *   bun scripts/hero-timeline.ts --weather rain          # under a weather held all day (hero-shot's `12:rain`)
 *   bun scripts/hero-timeline.ts --seed 3 --weather own --who works --to 420
 *                                                        # a visit as the page plays it (its own weather); the works'
 *                                                        # beats (projects.ts) and the birds down at the feeder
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
 * `--sparks` lists the splice's fizzes the same way (sky.ts `fizzesAt`, world.ts `PLACES.splice`), one line each: the
 * second, the hour, its cracks (ms after the first), its size `k`, the rain and wetness then, the nearest stroke (s
 * away; none within 4 s by construction) and whether it glows (`calm`: reduced motion, heard but not drawn).
 *   bun scripts/hero-timeline.ts --sparks --weather storm --to 600 [--seed 1] [--double]
 *                                                        # --double: only those that crack twice. Hand
 *                                                        # `--times <second + 0.02>:storm` (the sparks are out for 0.5 s).
 * The scenes the two act between their routines (behave.ts `SceneName`: pet, comfort, greet, sleep, tailFire,
 * visitor) are lines too: `scene` when one begins, moves on a phase or ends, and `beat` at each of its moments (the
 * `SimEvent`s of kind `scene` the ear gets: fox_beg, pet_stroke, douse ...); a night visitor's eyes `on` and `off`
 * (`visitor`), and the fox's `voice` at it (`hackles`, `growl`, `bark`).
 *   bun scripts/hero-timeline.ts --scene visitor@40 --from 40 --to 62   # the visitor, the first night
 *   bun scripts/hero-timeline.ts --to 1440 --scenes      # only the scenes: which, when, over twenty days
 *   bun scripts/hero-timeline.ts --scene pet@100 --from 100 --to 140
 * The red squirrel (squirrel.ts) is a line each leg it begins: a run, a leap, what it does still (sit, forage, bury,
 * eat, scold ...), and `gone` as it leaves; where, and on what (ground, rail, crate).
 *   bun scripts/hero-timeline.ts --to 600 --who squirrel  # its visits; `--scene squirrel@80` asks for one
 *                                                        # a scene asked for (`name@second`, `,` between: begun at the
 *                                                        # first moment from then that one may begin); hero-shot's `--scene`
 */
import { boltPlace } from '../client/lib/hero/engine';
import { DT, Sim, type SimEvent, askedScenes, rehearsal } from '../client/lib/hero/behave';
import { PITCH, YAW } from '../client/lib/hero/frames';
import { layWorld } from '../client/lib/hero/scene';
import { BOLT_FAR, DAY, type Fizz, type Spell, type Strike, fizzesAt, hour, strikesAt, weatherAt } from '../client/lib/hero/sky';
import { legAt } from '../client/lib/hero/squirrel';
import { REST } from '../client/lib/hero/story';
import { PROJECTS } from '../client/lib/hero/projects';

const arg = (name: string) => {
	const i = process.argv.indexOf(`--${name}`);
	return i >= 0 ? process.argv[i + 1] : undefined;
};
// --rev <git rev>: the timeline of the site as it is at that commit (git archive into a temporary folder, run there
// with the rest of the arguments), as hero-shot's `--rev`: a commit's timeline beside the working tree's.
const rev = arg('rev');
if (rev) {
	const { mkdtemp, rm, symlink } = await import('node:fs/promises');
	const { tmpdir } = await import('node:os');
	const path = await import('node:path');
	const site = path.join(import.meta.dirname, '..');
	const top = (await Bun.$`git -C ${site} rev-parse --show-toplevel`.text()).trim();
	const sub = path.relative(top, site);
	const dir = await mkdtemp(path.join(tmpdir(), 'hero-timeline-rev-'));
	try {
		await Bun.$`git -C ${top} archive ${rev} ${sub} | tar -x -C ${dir}`;
		await symlink(path.join(site, 'node_modules'), path.join(dir, sub, 'node_modules'));
		const i = process.argv.indexOf('--rev');
		const rest = process.argv.slice(2).filter((_, j) => j + 2 !== i && j + 2 !== i + 1);
		const run = Bun.spawnSync(['bun', path.join(dir, sub, 'scripts/hero-timeline.ts'), ...rest], { stdout: 'inherit', stderr: 'inherit' });
		process.exitCode = run.exitCode;
	} finally {
		await rm(dir, { recursive: true, force: true });
	}
	process.exit();
}
const from = Number(arg('from') ?? 0);
const to = Number(arg('to') ?? 72);
const only = arg('only');
const who = arg('who');
const near = arg('near')?.split(',').map(Number);
/** `--weather own`: the visit's own weather (as the page has it), not a weather held; `--seed`: the visit's seed (1). */
const weatherArg = arg('weather');
const own = weatherArg === 'own';
const force = (own ? undefined : weatherArg) as Spell['force'];
const seed = Number(arg('seed') ?? 1);
const scenesOnly = process.argv.includes('--scenes');

if (process.argv.includes('--sparks')) {
	const spell: Spell = { seed: Number(arg('seed') ?? 1), origin: 0, force };
	const seen = new Map<number, Fizz>();
	const strokes = new Map<number, number>();
	// (fizzesAt gives the cells round `time`, strikesAt the cell `time` is in: a 2 s step finds every one.)
	for (let t = Math.max(0, from - 64); t < to + 8; t += 2) {
		for (const f of fizzesAt(t, spell)) seen.set(f.at, f);
		for (const st of strikesAt(t, spell)) strokes.set(st.at, st.at);
	}
	let n = 0;
	for (const f of [...seen.values()].sort((a, b) => a.at - b.at)) {
		if (f.at < from || f.at >= to) continue;
		if (process.argv.includes('--double') && f.pops.length < 2) continue;
		const w = weatherAt(f.at, spell);
		const d = ((f.at % DAY) + DAY) % DAY;
		let near = Number.POSITIVE_INFINITY;
		for (const a of strokes.values()) if (Math.abs(a - f.at) < Math.abs(near)) near = a - f.at;
		const pops = f.pops.map((x) => Math.round(x * 1000)).join(',');
		const stroke = Number.isFinite(near) ? `stroke ${near >= 0 ? '+' : ''}${near.toFixed(1)} s` : 'no stroke';
		console.log(`${f.at.toFixed(3).padStart(9)}  day ${d.toFixed(1).padStart(4)} night ${hour(d).night.toFixed(2)}  ${f.pops.length} crack${f.pops.length > 1 ? 's' : ' '} (${pops} ms)  k ${f.k.toFixed(2)}  rain ${w.rain.toFixed(2)} wet ${w.wet.toFixed(2)}  ${stroke.padEnd(16)}  ${f.glow > 0 ? 'glows' : 'calm'}`);
		n++;
	}
	console.log(`${n} fizzes from ${from} to ${to} s (seed ${spell.seed}, ${force ?? "a visit's own weather"})`);
	process.exit(0);
}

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
const sim = new Sim(seed);
// (As story.ts `simAt` begins one for hero-shot's `--rehearse`.)
const rehearse = arg('rehearse');
if (rehearse) sim.rehearse(rehearsal(rehearse));
const askedText = arg('scene');
if (askedText) sim.asked = askedScenes(askedText);
const last = ['', ''];
let lastLeg: object | null = null;
let lastScene = '';
const heard = new Set<SimEvent>();
let worksBusy = false;
const birdsSeen = new Set<object>();
const counts: Record<string, number> = {};
const line = (who: string, what: string, x: number, z: number) => {
	if (sim.time >= from) console.log(`${sim.time.toFixed(2).padStart(8)}  ${who.padEnd(5)}  ${what.padEnd(28)}  at (${x.toFixed(2)}, ${z.toFixed(2)})`);
};
for (let i = 0; i < to / DT; i++) {
	// (As the stills are stepped, mount.ts `shot`: the weather held, clear unless another is named, or the visit's own.)
	sim.step({ ...REST, weather: weatherAt(sim.time, { seed, origin: 0, force: own ? undefined : (force ?? 'clear') }) });
	const r = sim.robot;
	const f = sim.fox;
	// The scene: begun, a phase, ended; and its moments.
	const sc = sim.scene;
	const nowScene = sc.name ? `${sc.name} ${sc.phase}` : '';
	if (nowScene !== lastScene) {
		if (sc.name && !lastScene.startsWith(`${sc.name} `)) counts[sc.name] = (counts[sc.name] ?? 0) + 1;
		line('scene', nowScene || `end ${sc.last}`, f.mover.x, f.mover.z);
		lastScene = nowScene;
	}
	for (const e of sim.events) {
		if (heard.has(e)) continue;
		if (e.kind === 'scene') line('beat', `${e.beat} (${e.who}${e.dur ? `, ${e.dur} s` : ''})`, e.x, e.z);
		else if (e.kind === 'visitor') line('visitor', `eyes ${e.what} (${e.y.toFixed(2)} m up)`, e.x, e.z);
		else if (e.kind === 'squirrel' && !scenesOnly) line('squirrel', `heard: ${e.what}`, e.x, e.z);
		else if (e.kind === 'fox' && (e.act === 'hackles' || e.act === 'growl' || e.act === 'bark')) line('voice', `${e.act} (fox, ${e.dur} s)`, e.x, e.z);
		else continue;
		heard.add(e);
	}
	// The works (projects.ts): a beat begun or over (what is next, `done` when the project is), a bird down at the feeder.
	const w = sim.works;
	if (w.busy !== worksBusy) {
		const next = PROJECTS[w.project];
		if (!who || who === 'works') line('works', `${w.busy ? 'begin' : 'end, next'} ${next ? `${next.name} ${next.beats[w.beat]}` : 'done'}`, r.mover.x, r.mover.z);
		worksBusy = w.busy;
	}
	// (The Sim's bird moves are trimmed as they age: a visit is told by the move itself, not its index.)
	for (const m of sim.birdMoves) {
		if (m.on !== 'feeder' || birdsSeen.has(m)) continue;
		birdsSeen.add(m);
		if (!who || who === 'works') line('works', `${m.bird ? 'tit' : 'robin'} to the feeder`, m.to?.[0] ?? 0, m.to?.[2] ?? 0);
	}
	if (scenesOnly) continue;
	// The squirrel: a line each leg it begins.
	const leg = legAt(sim.squirrel.legs, sim.time);
	if (leg && leg !== lastLeg && (!lastLeg || leg.kind !== 'gone' || (lastLeg as typeof leg).kind !== 'gone')) {
		const p = leg.pts[0];
		const what = leg.kind === 'still' ? `${leg.act}${leg.nut ? ' (nut)' : ''}` : `${leg.kind}${leg.kind === 'run' ? ` ${(leg.t1 - leg.t0).toFixed(2)} s` : ''}${leg.nut ? ' (nut)' : ''}`;
		if (sim.time >= from && (!who || who === 'squirrel') && (!only || what.includes(only))) console.log(`${sim.time.toFixed(2).padStart(8)}  squirrel  ${what.padEnd(22)}  at (${p[0].toFixed(2)}, ${p[1].toFixed(2)}, ${p[2].toFixed(2)}) on ${leg.where}`);
	}
	lastLeg = leg;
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
if (scenesOnly) console.log(`scenes begun: ${Object.entries(counts).map(([k, v]) => `${k} ${v}`).join(', ') || 'none'} in ${to} s`);

/**
 * The proof that nobody in "First fire" passes through anybody or anything: the behaviour simulation (behave.ts) run
 * headless for simulated minutes over several seeds, with the visit's weather and a visitor's presses, pokes and
 * pointer (as hero-nav-check.ts throws them), and every step the bodies posed as the picture poses them (rig.ts
 * `robotBones`, `foxBones`) into their capsules (hull.ts `Hull`: fitted from the meshes the picture draws, every
 * vertex inside them). Every step it measures:
 *
 *   pair    every capsule of the robot against every capsule of the fox (arms, hands, legs, shoes, barrel, head,
 *           aerial against chest, belly, legs, head, ears, every link of the tail): how far one is into the other
 *   world   every capsule of each against every solid of the world at its height (body.ts `bodySolids`: the desk's
 *           crate and terminal, the cabinets, drums, crates, stove, post, logs, rocks...), the broadphase a tree of
 *           boxes over the solids
 *   ground  every capsule but the soles' (the robot's shoes and legs, the fox's lower legs: hero-nav-check holds a
 *           planted foot to the ground) against the ground under it
 *   smooth  what the resolution does to the motion, the pose as drawn against the pose as asked for (body.ts
 *           `Give.drawnPts` against `Give.posedPts`: the robot's two hands and its lean, the fox's nose and its tail's
 *           tip; and the fox's trunk raised off the ground, behave.ts `Fox.trunkLift`, against none): no pop (a second
 *           difference in a step more than `POP` over the pose's own) and no shake (a part turning back where its pose
 *           does not, more than `TURNS` times a second). The pose's own motion is the animation's (a shake of the
 *           head, a tail flicked round to be touched, a pose that jumps and that the giving way smooths): only what the
 *           resolution adds is held here
 * Each breach is a record: its kind (`into`: a capsule's mesh into another's, a solid or the ground; `pop`; `shake`),
 * who and which part, what it is into, how bad at worst (metres, or turns a second) and where, and every act it
 * happened in (the robot's act, or idle or walking; the fox's posture and act): what to fix it in.
 *
 * Absolute (the default) it fails (exit 1) on any breach: more than `LIMIT` (2 mm) into anything, a pop or a shake.
 * As a ratchet (`--ratchet`, check:hero) it runs the minutes and seeds of scripts/hero-collide-baseline.json, the
 * breaches known when it was written, and fails on a breach that is not in it (a part into something it was never
 * into), or one worse than its entry by more than `SLACK`, or an entry that no longer happens: a fixed entry is taken out (`--shrink` writes the file without
 * it, and each entry no worse than measured), so the baseline only ever shrinks. Fix an entry where it comes from
 * (the act's pose keys, timing or approach), one entry a commit. It also times the hull (posing it, the broadphase
 * and every query) per step: the CPU cost of collision in a frame.
 *
 *   bun scripts/hero-collide-check.ts --ratchet       against the baseline (check:hero)
 *   bun scripts/hero-collide-check.ts --ratchet --shrink
 *                                                     and the baseline written without what no longer happens
 *   bun scripts/hero-collide-check.ts --ratchet --plant tail
 *                                                     the fox's tail ignores the solids (behave.ts `Sim.fault('tail')`):
 *                                                     breaches not in the baseline, must FAIL
 *   bun scripts/hero-collide-check.ts                 10 simulated minutes each of seeds 1, 2, 3, 4, every breach
 *   bun scripts/hero-collide-check.ts --quick         3 minutes each of seeds 1, 2
 *   bun scripts/hero-collide-check.ts --minutes 30 --seeds 5,6
 *   bun scripts/hero-collide-check.ts --scene bird@600 --minutes 15 --seeds 1
 *                                                     those scenes asked for, as hero-timeline.ts `--scene` asks
 *   --why  with each breach, what the two were doing;  --top 12  how many breaches to print a seed
 */
// (engine.ts first: world.ts and shaders.wgsl.ts import each other through it.)
import '../client/lib/hero/engine';
import { DT, Sim, type SimInput, askedScenes, groundAt } from '../client/lib/hero/behave';
import { bodySolids } from '../client/lib/hero/body';
import { Hull, WHO_HULL } from '../client/lib/hero/hull';
import { type Give } from '../client/lib/hero/body';
import { type M4, type V3, rng } from '../client/lib/hero/math';
import { ABONE, foxBones, robotBones } from '../client/lib/hero/rig';
import { weatherAt } from '../client/lib/hero/sky';
import { layWorld } from '../client/lib/hero/scene';
import { FLOOR, WALK, heightAt, slabAt } from '../client/lib/hero/world';

const arg = (name: string): string | undefined => {
	const i = process.argv.indexOf(`--${name}`);
	return i < 0 ? undefined : (process.argv[i + 1] ?? '');
};
const has = (name: string) => process.argv.includes(`--${name}`);
/**
 * The breaches known when the ratchet was set (`--ratchet`): the run's minutes and seeds, and each breach at its
 * worst over them. Only ever smaller (`--shrink`).
 */
type Baseline = { minutes: number; seeds: number[]; breaches: Breach[] };
const BASELINE = new URL('./hero-collide-baseline.json', import.meta.url).pathname;
const RATCHET = has('ratchet');
const base: Baseline | null = RATCHET ? await Bun.file(BASELINE).json() : null;
if (base && (arg('minutes') || arg('seeds') || has('quick'))) throw new Error('--ratchet runs the baseline\'s minutes and seeds: give neither --minutes, --seeds nor --quick');
const QUICK = has('quick');
const MINUTES = base?.minutes ?? Number(arg('minutes') ?? (QUICK ? 3 : 10));
const SEEDS = base?.seeds ?? (arg('seeds') ?? (QUICK ? '1,2' : '1,2,3,4')).split(',').map(Number);
const PLANT = arg('plant');
if (PLANT && PLANT !== 'tail') throw new Error(`--plant: tail (got ${PLANT})`);
const WHY = has('why');
const TOP = Number(arg('top') ?? 8);
/** `--trace head|tail|armL|armR|lean@from-to`: that solver (the fox's head or tail, the robot's arms or lean), step by step, between two times (seconds). */
const TRACE = arg('trace')?.match(/^(head|tail|armL|armR|lean)@([\d.]+)-([\d.]+)$/) ?? null;
const traced = (sim: Sim, w: string): Give => (w === 'head' ? sim.fox.head : w === 'tail' ? sim.fox.tail : w === 'lean' ? sim.robot.lean : sim.robot.armGives[w === 'armL' ? 0 : 1]);
/** Nothing may be further than this into anything, in any step. */
const LIMIT = 0.002;
/** A step whose second difference of a part as drawn is over this more than its pose's own is a pop. */
const POP = 0.012;
/** And turning back (its velocity reversed, both ways over 0.1 m/s) more than this many times a second, over a second, is a shake. */
const TURNS = 6;
/**
 * How much worse than its baseline entry a breach may be before the ratchet fails: a tenth, and at least this much
 * (metres into or of a pop, turns a second). Any change to what the two do sends their minutes another way, and a
 * breach a little deeper by that is not a new one; a part into something new is, however shallow.
 */
const SLACK = { into: 0.001, pop: 0.003, shake: 1 };
const slack = (b: Breach) => Math.max(SLACK[b.kind], b.worst * 0.1);
/**
 * A breach: a kind, who, which part, what it is into (`into`: a capsule of the other body, a solid, the ground), how
 * bad at worst (metres; a shake's turns a second) and where that was, and the acts it happened in (both bodies' for
 * the two in each other).
 */
type Breach = { kind: 'into' | 'pop' | 'shake'; who: string; part: string; into: string; worst: number; at: string; acts: string[] };
const keyOf = (b: Breach) => `${b.kind} | ${b.who} ${b.part} | ${b.into}`;
const show = (b: Breach) => `${b.kind === 'into' ? `${b.who} ${b.part} into ${b.into}` : `${b.kind} of ${b.who} ${b.part}`}: ${b.kind === 'shake' ? `${b.worst} turns/s` : `${(b.worst * 1000).toFixed(1)} mm`}`;
/** The two as one, worst of both, every act of both. */
const merge = (a: Breach | undefined, b: Breach): Breach => {
	if (!a) return b;
	const w = b.worst > a.worst ? b : a;
	return { ...w, acts: [...new Set([...a.acts, ...b.acts])].sort() };
};

layWorld();
const solids = bodySolids();
const hull = new Hull().setWorld(solids);
const caps = hull.caps;
/**
 * The ground as drawn: a slab's top within its drawn edge (`slabAt`'s own margin), the earth elsewhere (behave.ts
 * `groundAt` reaches a slab's top a few centimetres past its edge, for the feet; a tail lying past the edge is on the
 * earth).
 */
const drawnGround = (x: number, z: number) => (slabAt(x, z) ? FLOOR : Math.max(heightAt(x, z), -0.02));
const pieceIx = new Map(hull.pieces.map((p, i) => [p.bone, i]));
const WHO = ['robot', 'fox', 'bird A', 'bird B'];
/** What each body is at: the robot's act (or idle, walking), the fox's posture and act. */
const actOf = (sim: Sim, who: number) => {
	const w = who === WHO_HULL.robot ? sim.robot : sim.fox;
	const act = w.act || (w.mover.still ? 'idle' : 'walking');
	return who === WHO_HULL.robot ? `robot ${act}` : `fox ${sim.fox.posture} ${act}`;
};
/** The soles: the robot's shoes and legs, the fox's lower legs and paws (they stand on the ground: hero-nav-check). */
const SOLE = new Set<number>([ABONE.robotFootL, ABONE.robotFootR, ABONE.foxLFl, ABONE.foxRFl, ABONE.foxLHl, ABONE.foxRHl]);
/**
 * Meant contacts with the world: the robot's arms in the stove or the machine while it reaches in there (the kettle
 * on the stove, the gauge: behave.ts `Robot.into`, the one place that says so; the machine's footprint is the
 * walkers' padded step-around, not its shape).
 */
const ARMS = new Set<number>([ABONE.robotArmL, ABONE.robotArmR, ABONE.robotForeL, ABONE.robotForeR]);
const meant = (sim: Sim) => (i: number, s: { name: string }) => caps[i].who === WHO_HULL.robot && ARMS.has(caps[i].bone) && s.name === sim.robot.into;
/**
 * Each part held to no pop and no shake: where it was drawn this step, and where its pose alone would have put it
 * (the same where nothing gave way).
 */
const SMOOTH: { who: number; name: string; at: (sim: Sim) => [drawn: V3, posed: V3] }[] = [
	...(['hand L', 'hand R'] as const).map((name, i) => ({ who: WHO_HULL.robot, name, at: (sim: Sim) => both(sim.robot.armGives[i], 2) })),
	{ who: WHO_HULL.robot, name: 'lean', at: (sim: Sim) => both(sim.robot.lean) },
	{ who: WHO_HULL.fox, name: 'nose', at: (sim: Sim) => both(sim.fox.head) },
	{ who: WHO_HULL.fox, name: 'tail', at: (sim: Sim) => both(sim.fox.tail) },
];
/** A solver's point `j` (its last: the tail's tip, the head's nose; an arm's hand is its third) as drawn and as posed. */
function both(g: Give, j = -1): [V3, V3] {
	const posed = g.posedPts();
	const drawn = g.drawnPts();
	if (!posed || !drawn) return [[0, 0, 0], [0, 0, 0]];
	return [drawn.at(j) as V3, posed.at(j) as V3];
}

function run(seed: number) {
	const sim = new Sim(seed);
	if (PLANT === 'tail') sim.fault('tail');
	if (arg('scene')) sim.asked = askedScenes(arg('scene') ?? '');
	const r = rng(seed * 31 + 5);
	const input: SimInput = { pointer: [0, -50, 0], push: 0, pressed: -1e9, poked: [-1e9, -1e9] };
	let nextPress = 50 + 90 * r();
	let nextPoke = 20 + 60 * r();
	let nextCopy = 45 + 100 * r();
	let nextSend = 15 + 40 * r();
	let ptrUntil = 0;
	let ptrFrom = 10;
	const ptr: V3 = [0, 0.1, 2];
	const steps = Math.round((MINUTES * 60) / DT);
	const bones: M4[] = [];
	const worst = new Map<string, Breach>();
	const breach = (b: Omit<Breach, 'at' | 'acts'>, act: string, at: string) => {
		const k = keyOf({ ...b, at, acts: [] });
		const w = worst.get(k);
		if (w && b.worst <= w.worst && w.acts.includes(act)) return;
		worst.set(k, merge(w, { ...b, at, acts: [act] }));
	};
	let cost = 0;
	let costMax = 0;
	let near = 0;
	// Smoothness: each part's last three places, as drawn and as posed, and its turns of its own.
	const hist = SMOOTH.map(() => [] as [V3, V3][]);
	const turns = SMOOTH.map(() => [] as number[]);
	const contacts: ReturnType<Hull['pairs']> = [];
	for (let k = 0; k < steps; k++) {
		const t = (k + 1) * DT;
		input.weather = weatherAt(t, { seed, origin: 0 });
		if (t > nextPress) {
			input.pressed = t;
			nextPress = t + 60 + 140 * r();
		}
		if (t > nextCopy) {
			input.copied = t;
			nextCopy = t + 70 + 160 * r();
		}
		if (t > nextPoke) {
			input.poked = r() < 0.5 ? [t, input.poked[1]] : [input.poked[0], t];
			nextPoke = t + 25 + 90 * r();
		}
		if (t > nextSend) {
			input.sent = [WALK.x0 + 1 + r() * (WALK.x1 - WALK.x0 - 2), WALK.z0 + 0.5 + r() * (WALK.z1 - WALK.z0 - 1), t];
			nextSend = t + 20 + 70 * r();
		}
		if (t > ptrFrom && t > ptrUntil) {
			ptrUntil = t + 3 + 8 * r();
			ptrFrom = ptrUntil + 5 + 25 * r();
		}
		const on = t < ptrUntil;
		ptr[0] = -1 + 3 * Math.sin(t * 0.7 + seed) + Math.sin(t * 2.1);
		ptr[2] = 1.5 + 2 * Math.cos(t * 0.5) + 0.5 * Math.sin(t * 1.7);
		input.pointer = on ? ptr : [0, -50, 0];
		input.push = on ? 0.6 : 0;
		if (TRACE) traced(sim, TRACE[1]).log = t >= Number(TRACE[2]) && t <= Number(TRACE[3]) ? (l) => console.log(`${t.toFixed(3)} ${l}`) : null;
		sim.step(input);

		robotBones(sim.robot.pose, bones);
		foxBones(sim.fox.pose, bones);
		const c0 = performance.now();
		hull.pose(bones, [WHO_HULL.robot, WHO_HULL.fox]);
		contacts.length = 0;
		hull.pairs(0.02, contacts);
		const dc = performance.now() - c0;
		cost += dc;
		costMax = Math.max(costMax, dc);
		// The meshes themselves where their bounds meet: the two bodies, each against the world's solids, the ground.
		const found: { a: number; into: string; acts: string; depth: number; p: V3 }[] = [];
		const both2 = `${actOf(sim, WHO_HULL.robot)}; ${actOf(sim, WHO_HULL.fox)}`;
		if (contacts.some((c) => c.depth > 0)) {
			const md = hull.meshDepth(WHO_HULL.robot, WHO_HULL.fox);
			if (md.depth > 0) found.push({ a: md.a, into: `${WHO[hull.pieces[md.b].who]} ${hull.pieces[md.b].part}`, acts: both2, depth: md.depth, p: md.p });
		}
		const touching: ReturnType<Hull['pairs']> = [];
		hull.world(0, touching, meant(sim));
		for (const c of touching) {
			if (!c.solid) continue;
			const cap = caps[c.i];
			for (const b of cap.bone === cap.bone2 ? [cap.bone] : [cap.bone, cap.bone2]) {
				const pi = pieceIx.get(b) as number;
				const m = hull.meshInSolid(pi, c.solid);
				if (m.depth > 0) found.push({ a: pi, into: c.solid.name, acts: actOf(sim, hull.pieces[pi].who), depth: m.depth, p: m.p });
			}
		}
		const g = hull.meshGround(drawnGround, (pi) => !SOLE.has(hull.pieces[pi].bone));
		if (g.depth > 0) found.push({ a: g.a, into: 'the ground', acts: actOf(sim, hull.pieces[g.a].who), depth: g.depth, p: g.p });
		const doing = () => `robot "${sim.robot.act}" ${sim.robot.mover.still ? 'still' : 'walking'} at (${sim.robot.mover.x.toFixed(2)}, ${sim.robot.mover.z.toFixed(2)}); fox ${sim.fox.posture} "${sim.fox.act}" ${sim.fox.mover.still ? 'still' : 'walking'} at (${sim.fox.mover.x.toFixed(2)}, ${sim.fox.mover.z.toFixed(2)}); story ${sim.story.phase}`;
		for (const c of contacts) if (c.depth > -0.02) near++;
		const when = () => `seed ${seed}, ${sim.time.toFixed(2)} s${WHY ? ` [${doing()}]` : ''}`;
		for (const c of found)
			if (c.depth > LIMIT) {
				const pc = hull.pieces[c.a];
				breach({ kind: 'into', who: WHO[pc.who], part: pc.part, into: c.into, worst: c.depth }, c.acts, `(${c.p.map((v) => v.toFixed(2)).join(', ')}), ${when()}`);
			}
		// Smoothness: what the resolution does to each part's motion.
		SMOOTH.forEach((w, n) => {
			const h = hist[n];
			h.push(w.at(sim));
			if (h.length > 3) h.shift();
			if (h.length < 3) return;
			const acc = (k: 0 | 1) => Math.hypot(h[2][k][0] - 2 * h[1][k][0] + h[0][k][0], h[2][k][1] - 2 * h[1][k][1] + h[0][k][1], h[2][k][2] - 2 * h[1][k][2] + h[0][k][2]);
			const a = acc(0) - acc(1);
			if (a > POP) breach({ kind: 'pop', who: WHO[w.who], part: w.name, into: '', worst: a }, actOf(sim, w.who), when());
			const back = (k: 0 | 1) => {
				const v0: V3 = [h[1][k][0] - h[0][k][0], h[1][k][1] - h[0][k][1], h[1][k][2] - h[0][k][2]];
				const v1: V3 = [h[2][k][0] - h[1][k][0], h[2][k][1] - h[1][k][1], h[2][k][2] - h[1][k][2]];
				return Math.hypot(...v0) / DT > 0.1 && Math.hypot(...v1) / DT > 0.1 && v0[0] * v1[0] + v0[1] * v1[1] + v0[2] * v1[2] < 0;
			};
			if (back(0) && !back(1)) turns[n].push(sim.time);
			while (turns[n].length && turns[n][0] < sim.time - 1) turns[n].shift();
			if (turns[n].length > TURNS) breach({ kind: 'shake', who: WHO[w.who], part: w.name, into: '', worst: turns[n].length }, actOf(sim, w.who), `the second to ${when()}`);
		});
	}
	return { worst, cost: cost / steps, costMax, near: near / steps, steps };
}

const t0 = performance.now();
console.log(`hull: ${caps.length} capsules (robot ${caps.filter((c) => c.who === 0).length}, fox ${caps.filter((c) => c.who === 1).length}, birds ${caps.filter((c) => c.who >= 2).length}), ${solids.length} solids in the tree`);
/** Every breach of the run, at its worst over the seeds. */
const all = new Map<string, Breach>();
for (const seed of SEEDS) {
	const t = performance.now();
	const { worst, cost, costMax, near, steps } = run(seed);
	const bad = [...worst.values()].sort((a, b) => (b.kind === 'shake' ? b.worst / 1000 : b.worst) - (a.kind === 'shake' ? a.worst / 1000 : a.worst));
	for (const b of bad) all.set(keyOf(b), merge(all.get(keyOf(b)), b));
	console.log(`${RATCHET ? '    ' : bad.length ? 'FAIL' : 'ok  '} seed ${seed}: ${MINUTES} simulated minutes (${steps} steps) in ${((performance.now() - t) / 1000).toFixed(1)} s; ${bad.length} breach(es); hull ${(cost * 1000).toFixed(0)} us a step on average, ${(costMax * 1000).toFixed(0)} us at most; ${near.toFixed(1)} capsule pairs within 2 cm a step`);
	if (!RATCHET) for (const b of bad.slice(0, TOP)) console.log(`       ${show(b)} at ${b.at}; in ${b.acts.join(', ')}`);
}
let failed = false;
if (!base) failed = all.size > 0;
else {
	const known = new Map(base.breaches.map((b) => [keyOf(b), b]));
	const fresh = [...all].filter(([k]) => !known.has(k)).map(([, b]) => b);
	const worse = [...all].filter(([k, b]) => known.has(k) && b.worst > (known.get(k) as Breach).worst + slack(known.get(k) as Breach)).map(([, b]) => b);
	const gone = [...known].filter(([k]) => !all.has(k)).map(([, b]) => b);
	for (const b of fresh) console.log(`  NEW   ${show(b)} at ${b.at}; in ${b.acts.join(', ')}`);
	for (const b of worse) console.log(`  WORSE ${show(b)} at ${b.at}; the baseline's ${show(known.get(keyOf(b)) as Breach)}`);
	for (const b of gone) console.log(`  GONE  ${show(b)}: take it out of the baseline (--shrink)`);
	console.log(`ratchet: ${all.size} breach(es) against ${known.size} in the baseline: ${fresh.length} new, ${worse.length} worse, ${gone.length} gone`);
	failed = fresh.length + worse.length > 0 || (gone.length > 0 && !has('shrink'));
	if (has('shrink') && !fresh.length && !worse.length) {
		// (Each left as measured now, but no worse than it was.)
		const kept = base.breaches.flatMap((b) => {
			const now = all.get(keyOf(b));
			return now ? [now.worst > b.worst ? { ...now, worst: b.worst, at: b.at } : now] : [];
		});
		await Bun.write(BASELINE, `${JSON.stringify({ ...base, breaches: kept }, null, '\t')}\n`);
		console.log(`baseline: ${kept.length} breach(es) left in ${BASELINE}`);
	}
}
if (has('write-baseline')) {
	if (await Bun.file(BASELINE).exists()) throw new Error(`${BASELINE} exists: it only shrinks (--ratchet --shrink)`);
	await Bun.write(BASELINE, `${JSON.stringify({ minutes: MINUTES, seeds: SEEDS, breaches: [...all.values()] }, null, '\t')}\n`);
	console.log(`baseline: ${all.size} breach(es) written to ${BASELINE}`);
	failed = false;
}
console.log(`${failed ? 'FAIL' : 'PASS'}: ${SEEDS.length} seed(s) x ${MINUTES} min in ${((performance.now() - t0) / 1000).toFixed(1)} s${PLANT ? ` (planted ${PLANT}: a FAIL is the right answer)` : ''}`);
process.exit(failed ? 1 : 0);

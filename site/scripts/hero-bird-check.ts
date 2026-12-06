/**
 * The proof that the birds (client/lib/hero/birds.ts) fly clear of what stands in "First fire" and sit on their
 * perches, not in them. Every sixtieth of a second over two of their 36 s rounds (each bird's daily trip out and its
 * landing back), and through every flush the Sim can ask for (a threat at each of 12 bearings, 1 and 2.5 m off, at
 * three seconds of the round) and a hop and a flutter on the perch, the body is a ball (radius `R` about its middle,
 * as it pitches and banks), and each wing's tip (birds.ts `WING_TIP` where its hand's bone puts it, a ball of
 * radius `TIP_R`), measured against:
 *
 *   solids   the air's solids (flow.ts `airSolids`: what stands on the ground at its height, the machine's masses, the
 *            trunks)
 *   machine  the machine's exact parts (world.ts `ivySolids`: the catwalk's beams, posts and rails, the boiler, the
 *            drum, the cabinets, the firebox, the pipes)
 *   ground   the ground (or the pad) under it
 *
 * and fails (exit 1) if anything is more than `LIMIT` into anything. It also measures each perch a bird can land on
 * (each home, birds.ts `SAFE`): the feet must be on a surface, between `LIMIT` in and `TOUCH` above it (the wire
 * and the lamp post's tip are placed from their own meshes; they are printed as such).
 *
 *   bun scripts/hero-bird-check.ts            (about a second)
 *   bun scripts/hero-bird-check.ts --plant    a planted trunk across the robin's way out: must FAIL
 *
 * --render instead holds a flying bird to its own colours. Each bird's flight is drawn close, followed frame by frame
 * (hero-shot --burst --follow --track, `RENDER_S` seconds a sixtieth apart), once as it is and once with the birds
 * left out (--no-birds); the pixels round the middle that differ, with their four neighbours (a lone pixel of the
 * ground's or the air's can come out a step apart between two drawings), are the bird's, and each must be one of
 * shaders.wgsl.ts `BIRD_PALETTE` (a bird's pixels are quantised to those alone). Quantised to the whole palette, a
 * bird's dim browns came out olive and yellow one frame and plum and pink the next. It also asserts that the bird was
 * there to see (at least `MIN_BIRD` of its pixels a frame).
 *
 *   bun scripts/hero-bird-check.ts --render               (about a minute: four bursts)
 *   bun scripts/hero-bird-check.ts --render --src <dir>   the client of <dir> (a planted case: shaders.wgsl.ts as it
 *                                                          was before BIRD_PALETTE, must FAIL)
 */
// (engine.ts first: world.ts and shaders.wgsl.ts import each other through it.)
import '../client/lib/hero/engine';
import { BIRD_BONES, BIRD_KINDS, type BirdMove, SAFE, WING_TIP, birdBones, birdLegs, birdPose } from '../client/lib/hero/birds';
import { BIRD_PALETTE } from '../client/lib/hero/shaders.wgsl';
import { solidDist3 } from '../client/lib/hero/body';
import { airSolids } from '../client/lib/hero/flow';
import { colliderDist } from '../client/lib/hero/ivy';
import { type M4, type V3, chain, ident, rotY, translate, xform } from '../client/lib/hero/math';
import { layWorld } from '../client/lib/hero/scene';
import { FLOOR, PLACES, type Solid, heightAt, ivySolids, slabAt } from '../client/lib/hero/world';
import type { WetAt } from '../client/lib/hero/worms';

const LIMIT = 0.005;
const TOUCH = 0.02;
/** The body's ball: about its middle, as wide as the egg (actors.ts `bird`: 0.085 across, 0.1 up). */
const R = 0.075;
const MID: V3 = [0, 0.1, 0];
const TIP_R = 0.01;
const plant = process.argv.includes('--plant');

/** --render: each bird's flight, from these seconds (its daily trip out, in the air). */
const FLIGHTS: [string, number][] = [['robin', 21.0], ['tit', 2.0]];
const RENDER_S = 0.4;
/** The box round the middle of the picture (1440x810, the look six times closer) the bird keeps to as it is followed. */
const BOX = { x: 560, y: 290, w: 320, h: 240 };
const MIN_BIRD = 400;
if (process.argv.includes('--render')) {
	const { mkdtemp } = await import('node:fs/promises');
	const { tmpdir } = await import('node:os');
	const pathMod = await import('node:path');
	const si = process.argv.indexOf('--src');
	const src = si >= 0 ? ['--src', process.argv[si + 1]] : [];
	const tmp = await mkdtemp(pathMod.join(tmpdir(), 'hero-bird-render-'));
	const n = Math.round(RENDER_S * 60) + 1;
	const ours = new Set(BIRD_PALETTE.map((h) => parseInt(h.slice(1), 16)));
	const shot = async (out: string, from: number, bird: string, hide: boolean) => {
		const args = ['bun', pathMod.join(import.meta.dirname, 'hero-shot.ts'), ...src, '--burst', `${from},${RENDER_S},60`, '--zoom', '0,0,6', '--follow', bird, '--track', '--strip', String(n), '--size', '1440x810', '--out', out, ...(hide ? ['--no-birds'] : [])];
		const p = Bun.spawn(args, { stdout: 'pipe', stderr: 'pipe' });
		if ((await p.exited) !== 0) throw new Error(`hero-shot ${args.slice(2).join(' ')}: ${(await new Response(p.stderr).text()).slice(-600)}`);
	};
	const box = (png: string) => {
		const p = Bun.spawnSync(['magick', png, '-crop', `${BOX.w}x${BOX.h}+${BOX.x}+${BOX.y}`, '+repage', '-depth', '8', 'rgb:-']);
		if (p.exitCode !== 0) throw new Error(`magick ${png}: ${p.stderr.toString()}`);
		return p.stdout;
	};
	const t0 = performance.now();
	let bad = 0;
	for (const [bird, from] of FLIGHTS) {
		const on = pathMod.join(tmp, `${bird}-on.png`);
		const off = pathMod.join(tmp, `${bird}-off.png`);
		await Promise.all([shot(on, from, bird, false), shot(off, from, bird, true)]);
		let pixels = 0;
		let fewest = Infinity;
		const strays = new Map<number, number>();
		for (let k = 0; k < n; k++) {
			const name = (f: string) => `${f.slice(0, -4)}-strip-${String(k).padStart(2, '0')}.png`;
			const a = box(name(on));
			const b = box(name(off));
			const diff = new Uint8Array(BOX.w * BOX.h);
			for (let i = 0; i < diff.length; i++) diff[i] = a[i * 3] !== b[i * 3] || a[i * 3 + 1] !== b[i * 3 + 1] || a[i * 3 + 2] !== b[i * 3 + 2] ? 1 : 0;
			let here = 0;
			for (let y = 1; y < BOX.h - 1; y++) for (let x = 1; x < BOX.w - 1; x++) {
				const i = y * BOX.w + x;
				if (!(diff[i] && diff[i - 1] && diff[i + 1] && diff[i - BOX.w] && diff[i + BOX.w])) continue;
				here++;
				const j = i * 3;
				const c = (a[j] << 16) | (a[j + 1] << 8) | a[j + 2];
				if (!ours.has(c)) strays.set(c, (strays.get(c) ?? 0) + 1);
			}
			pixels += here;
			fewest = Math.min(fewest, here);
		}
		const stray = [...strays.values()].reduce((x, y) => x + y, 0);
		const ok = stray === 0 && fewest >= MIN_BIRD;
		if (!ok) bad++;
		const top = [...strays.entries()].sort((x, y) => y[1] - x[1]).slice(0, 6).map(([c, k]) => `#${c.toString(16).padStart(6, '0')} ${k}`).join(', ');
		console.log(`${ok ? 'ok  ' : 'FAIL'} ${bird.padEnd(5)} in flight from ${from} s, ${n} frames: ${pixels} of its pixels (fewest in a frame ${fewest}, at least ${MIN_BIRD}), ${stray} outside BIRD_PALETTE${top ? ` (${top})` : ''}`);
	}
	console.log(`hero-bird-check --render: ${bad ? `${bad} birds off their colours` : 'a flying bird keeps to its own colours'} (${Math.round(performance.now() - t0)} ms; frames in ${tmp})`);
	process.exit(bad ? 1 : 0);
}

layWorld();
const solids: Solid[] = airSolids();
const machine = ivySolids();
if (plant) {
	// A trunk standing where the robin is 1.5 s into its way out (at 20 s).
	if (!birdLegs(0, 20, DRY).some((l) => l.t0 === 20 && l.kind === 'fly')) throw new Error('--plant: no robin leg out at 20 s');
	const at = birdPose(0, 21.5, DRY).at;
	solids.push({ name: 'planted', x: at[0], z: at[2], hx: 0.4, hz: 0.4, yaw: 0, r: 0.4, h: 12 });
}
const ground = (x: number, z: number) => (slabAt(x, z) ? FLOOR : heightAt(x, z));

type Hit = { depth: number; what: string; t: number; bird: number; case: string; at: V3 };
let worst: Hit | null = null;
let breaches = 0;
let samples = 0;
let closest = Infinity;
const note = (depth: number, what: string, t: number, bird: number, c: string, at: V3) => {
	if (depth > LIMIT) breaches++;
	if (!worst || depth > worst.depth) worst = { depth, what, t, bird, case: c, at };
};
const probe = (p: V3, r: number, t: number, bird: number, c: string) => {
	for (const s of solids) {
		const d = solidDist3(s, p) - r;
		closest = Math.min(closest, d);
		if (d < 0) note(-d, `solid ${s.name}`, t, bird, c, p);
	}
	for (const [k, m] of machine.entries()) {
		const d = colliderDist(m, p[0], p[1], p[2]) - r;
		closest = Math.min(closest, d);
		if (d < 0) note(-d, `machine #${k} ${m.k}`, t, bird, c, p);
	}
	const g = p[1] - r - ground(p[0], p[2]);
	if (g < 0) note(-g, 'ground', t, bird, c, p);
};
/** Dry ground (no worm is up: the robin keeps to its wire), and after rain (worms.ts: up wherever they come). */
const DRY: WetAt = () => 0;
const WET: WetAt = () => 1;
const bones: M4[] = Array.from({ length: 64 }, () => ident());
const run = (bird: number, from: number, to: number, moves: BirdMove[], c: string, wet: WetAt = DRY) => {
	// The mesh is built at the home perch: a bone takes it from there.
	const { at, yaw } = PLACES.perches[bird];
	const built = chain(translate(at[0], at[1], at[2]), rotY(yaw));
	const B = BIRD_BONES[bird];
	for (let t = from; t < to; t += 1 / 60) {
		const p = birdPose(bird, t, wet, moves);
		if (!p.flying) continue;
		samples++;
		probe(xform(p.body, MID), R, t, bird, c);
		birdBones(bones, t, wet, moves);
		for (const s of [-1, 1]) probe(xform(bones[s < 0 ? B.handL : B.handR], xform(built, WING_TIP(s))), TIP_R, t, bird, `${c}, ${s < 0 ? 'left' : 'right'} wing tip`);
	}
};

const t0 = performance.now();
for (const bird of [0, 1]) {
	run(bird, 0, 72, [], 'rounds');
	run(bird, 0, 36 * 24, [], 'rounds after rain', WET);
	const home = PLACES.perches[bird].at;
	for (const at of [4, 15, 33]) {
		for (let k = 0; k < 12; k++)
			for (const far of [1, 2.5]) {
				const a = (k / 12) * 2 * Math.PI;
				const from: V3 = [home[0] + far * Math.cos(a), ground(home[0] + far * Math.cos(a), home[2] + far * Math.sin(a)), home[2] + far * Math.sin(a)];
				run(bird, at, at + 24, [{ bird, at, kind: 'flush', from }], `flush at ${at} from bearing ${k * 30}° ${far} m`);
			}
		run(bird, at, at + 3, [{ bird, at, kind: 'flutter' }], `flutter at ${at}`);
		run(bird, at, at + 2, [{ bird, at, kind: 'hop' }], `hop at ${at}`);
	}
}

// The perches: the feet's height over the surface under them.
const f = (x: number) => x.toFixed(3);
const perches: [string, V3][] = [...PLACES.perches.map((p, i): [string, V3] => [`home ${i}`, p.at]), ...SAFE.map((s, i): [string, V3] => [`SAFE[${i}]`, s.at])];
let badPerch = 0;
for (const [name, at] of perches) {
	let near = Infinity;
	let by = '';
	for (const [k, m] of machine.entries()) {
		const d = colliderDist(m, at[0], at[1], at[2]);
		if (d < near) [near, by] = [d, `machine #${k} ${m.k}`];
	}
	const onWire = Math.abs(at[0] - PLACES.perches[0].at[0]) < 1e-3 && Math.abs(at[2] - PLACES.perches[0].at[2]) < 1e-3;
	const onPost = Math.abs(at[0] - (-5.2 + 3.4 * Math.sin(0.11))) < 1e-3 && Math.abs(at[1] - (0.1 + 3.4 * Math.cos(0.11))) < 1e-3;
	const ok = onWire || onPost || (near > -LIMIT && near < TOUCH);
	if (!ok) badPerch++;
	console.log(`${ok ? 'ok  ' : 'FAIL'} perch ${name.padEnd(8)} (${at.map(f).join(', ')}): ${onWire ? 'on the wire (placed on its mesh, world.ts props)' : onPost ? "on the lamp post's tip (placed on its mesh)" : `feet ${f(near)} m over ${by}`}`);
}

const w = worst as Hit | null;
console.log(`${breaches ? 'FAIL' : 'ok  '} flight: ${samples} poses in the air, body and wing tips (bird kinds ${BIRD_KINDS.length}), ${breaches} more than ${LIMIT} m into anything; nearest a surface ${f(closest)} m`);
if (w) console.log(`       deepest: ${f(w.depth)} m into ${w.what}, bird ${w.bird} at t ${f(w.t)} (${w.case}) at (${w.at.map(f).join(', ')})`);
const bad = breaches + badPerch;
console.log(`hero-bird-check${plant ? ' --plant' : ''}: ${bad ? `${bad} breaches` : 'the birds fly clear and sit on their perches'} (${Math.round(performance.now() - t0)} ms)`);
process.exit(bad ? 1 : 0);

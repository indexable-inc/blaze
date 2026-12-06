/**
 * Everything in "First fire" that is drawn as instances and moved by the wind: grass by the ten thousand, ferns,
 * wildflowers, the leaves of the trees and of the ivy on the machine, leaves coming down. And the cards: the fire
 * behind the firebox's glass, sparks, moths at the lamp, dust in the light, steam.
 *
 * An instance is 12 floats (engine.ts `Model.plantInst`); a shape is a few triangles, 4 floats a vertex (x, y, z, and
 * 0 at the root to 1 at the tip).
 */
import { SUN, type PlantDraw } from './engine';
import { TALL, airSolids } from './flow';
import { FROND, FROND_DY, FROND_LEAFLETS, frondArch } from './frond';
import { ROPE } from './ivy';
import { type Rng, type V3, TAU, add, cross, dot, fbm2, hex, lerp3, mulS, noise2, norm, rng, smooth, sub } from './math';
import { landAt, shelterAt } from './water';
import { type Crown, C, IVY_SEED, type IvyPlan, DRIP_EDGES, FLOOR, MACHINE_AIR, PLACES, POOLS, TREE, FINDS, findClearing, grows, heightAt, pathAt, pathMid, slabAt, solidAt } from './world';

function shapes(): { data: number[]; ranges: Record<string, [number, number]> } {
	const data: number[] = [];
	const ranges: Record<string, [number, number]> = {};
	const put = (name: string, t: number[]) => {
		ranges[name] = [data.length / 4, t.length / 4];
		data.push(...t);
	};
	// A blade: wide enough to be two or three art pixels, narrowing to a point.
	{
		const t: number[] = [];
		const n = 3;
		// (The tip is blunt, an art pixel across: a point is thinner than a pixel, and a thing thinner than a pixel
		// shows for a single frame as it sways past a pixel's middle, which is a flicker.)
		const w = (y: number) => Math.max(0.13 * (1 - y ** 1.5), 0.026);
		for (let i = 0; i < n; i++) {
			const y0 = i / n;
			const y1 = (i + 1) / n;
			t.push(-w(y0), y0, 0, y0, w(y0), y0, 0, y0, w(y1), y1, 0, y1);
			t.push(-w(y0), y0, 0, y0, w(y1), y1, 0, y1, -w(y1), y1, 0, y1);
		}
		put('blade', t);
	}
	// A fern frond: leaflets in pairs along an arching stem (frond.ts: the trample solve keeps these same triangles out
	// of a body).
	{
		const t: number[] = [];
		const dy = FROND_DY;
		for (const { y, l } of FROND_LEAFLETS)
			for (const sg of [-1, 1]) t.push(0, y, frondArch(y), y, sg * l, y + dy * 0.5, frondArch(y + dy * 0.5) + FROND.lift, y, 0, y + dy * 0.95, frondArch(y + dy * 0.95), y);
		put('frond', t);
	}
	// A flower head on the tip of a stem: five petals round its centre, cupped a little (the shader gives the centre
	// its own colour and folds the petals up into a bud at night and in rain).
	{
		const t: number[] = [];
		const R = 0.12;
		for (let k = 0; k < 5; k++) {
			const a = (k / 5) * TAU;
			const at = (r: number, da: number, y: number) => [r * Math.cos(a + da), y, r * Math.sin(a + da), 1];
			const c = [0, 1, 0, 1];
			const l = at(R * 0.5, -0.5, 1.012);
			const tip = at(R, 0, 1.03);
			const rr = at(R * 0.5, 0.5, 1.012);
			t.push(...c, ...l, ...tip, ...c, ...tip, ...rr);
		}
		put('flower', t);
	}
	// A leaf: a pointed oval, a little folded.
	put('leaf', [0, 0, 0, 0, 0.36, 0.45, 0.06, 0.6, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, -0.36, 0.45, 0.06, 0.6]);
	// An ivy leaf on its petiole: the stalk from the stem (at the origin) to `IVY_PETIOLE`, then a blade of three lobes,
	// a little folded. (The stalk is as wide as an art pixel at its usual size: thinner, it would flicker as it moves.)
	{
		const P = IVY_PETIOLE;
		const at = (x: number, y: number): number[] => [x, y, 0.07 * Math.abs(x) / 0.42, y];
		const B = at(0, P), L = at(-0.42, 0.44), NL = at(-0.2, 0.6), T = at(0, 1), NR = at(0.2, 0.6), R = at(0.42, 0.44), C = at(0, 0.52);
		put('ivy', [...at(-0.06, 0), ...at(0.06, 0), ...at(0.05, P + 0.04), ...at(-0.06, 0), ...at(0.05, P + 0.04), ...at(-0.05, P + 0.04), ...B, ...L, ...C, ...L, ...NL, ...C, ...NL, ...T, ...C, ...C, ...T, ...NR, ...C, ...NR, ...R, ...C, ...R, ...B]);
	}
	// A stretch of hanging stem: a ribbon from one of its points (y 0) to the next (y 1), x across it (the shader turns
	// it to face the eye).
	put('stalk', [-1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, -1, 0, 0, 0, 1, 1, 0, 1, -1, 1, 0, 1]);
	return { data, ranges };
}

class Inst {
	data: number[] = [];
	n = 0;
	/** Returns how open to the sky the thing is (0 sheltered, 1 open): it rides in the kind's fraction, for the rain. */
	push(p: V3, scale: number, yaw: number, pitch: number, phase: number, kind: number, col: V3, wind: number): number {
		const open = 1 - shelterAt(p[0], p[1], p[2]);
		this.data.push(p[0], p[1], p[2], scale, yaw, pitch, phase, kind + 0.4 * open, col[0], col[1], col[2], wind);
		this.n++;
		return open;
	}
}

const GRASS = [hex('#3f7a3f'), hex('#5c9440'), hex('#5c9440'), hex('#82ad45'), hex('#4f8a6c'), hex('#a9c452')];
const CROWN = [hex('#16302b'), hex('#1f4634'), hex('#2d5e3a'), hex('#2d5e3a'), hex('#3f7a3f'), hex('#5c9440')];
/** How far along an ivy leaf its blade starts: its petiole is the rest. The shader's `IVY_PETIOLE`. */
export const IVY_PETIOLE = 0.22;
/** A hanging strand's young stem. */
const IVY_STALK = hex('#4d5a2c');
const IVY = [hex('#1f4634'), hex('#2d5e3a'), hex('#2d5e3a'), hex('#3f7a3f'), hex('#356860'), hex('#5c9440')];
const SX = Math.SQRT1_2;
/** Whether ground point (x, z) can be inside any frame the page shows (with room for wide screens). */
const inView = (x: number, z: number, wide: number) => Math.abs((x - z) * SX - 1.5) < wide && -0.354 * (x + z) > -6.8 && -0.354 * (x + z) < 8.6;

export function buildPlants(r: Rng, crowns: Crown[], ivy: IvyPlan, phone: boolean): { verts: Float32Array; inst: Float32Array; draws: PlantDraw[]; drippers: Dripper[] } {
	const sh = shapes();
	const all: number[] = [];
	const draws: PlantDraw[] = [];
	let at = 0;
	const flush = (shape: string, inst: Inst, shadow: boolean, name = shape) => {
		const [first, count] = sh.ranges[shape];
		draws.push({ first, count, inst: at, n: inst.n, shadow, low: shape === 'blade', name });
		for (const v of inst.data) all.push(v);
		at += inst.n;
	};
	const k = phone ? 0.5 : 1;
	const wide = phone ? 7 : 17;
	const sun2 = norm([SUN[0], SUN[1] * 0.6, SUN[2]]);

	// Grass: tufts of a few blades; thick and tall in the open, thin on the trodden way, short at the slabs.
	const grass = new Inst();
	// (Short round the finds up the meadow, world.ts `findClearing`: a scale, so the draws are the same.)
	const tuft = (x: number, z: number, high: number, n: number) => {
		const tall = high * findClearing(x, z);
		const base = lerp3(r.pick(GRASS), GRASS[5], smooth(0.55, 0.85, fbm2(x * 0.4 + 60, z * 0.4 + 33)) * 0.6);
		for (let b = 0; b < n; b++) {
			const px = x + r.s() * 0.07;
			const pz = z + r.s() * 0.07;
			grass.push([px, heightAt(px, pz) - 0.01, pz], tall * r.in(0.6, 1.25), r() * TAU, r.in(0.1, 0.7), r() * TAU, 0, base, 1);
		}
	};
	const tries = Math.round(120000 * k);
	for (let i = 0; i < tries; i++) {
		const x = -1 + r.s() * 21;
		const z = 0 + r.s() * 21;
		if (!inView(x, z, wide) || !grows(x, z)) continue;
		if (r() < pathAt(x, z) * 0.9) continue;
		const lush = fbm2(x * 0.7 + 5, z * 0.7 + 40);
		const far = Math.hypot(x + 1, z);
		if (r() > (0.25 + 0.75 * smooth(0.25, 0.6, lush)) * (far > 11 ? 0.6 : 1)) continue;
		tuft(x, z, 0.2 + 0.22 * lush + 0.12 * smooth(4, 9, far), 3);
	}
	// In the gaps between slabs and where slabs are gone.
	for (let i = 0; i < Math.round(2600 * k); i++) {
		const along = r() < 0.5;
		const gi = Math.floor(r() * 9);
		const gj = Math.floor(r() * 5);
		const x = along ? -6.2 + gi * 1.2 + r.s() * 0.02 : -6.2 + r() * 9.6;
		const z = along ? -1.46 + r() * 4.8 : -1.46 + gj * 1.2 + r.s() * 0.02;
		if (grows(x, z) && noise2(x * 1.3, z * 1.3) > 0.35) tuft(x, z, r.in(0.1, 0.2), 2);
	}
	flush('blade', grass, false, 'grass');

	// Ferns: rosettes where it is damp and shaded, round the machine's foot and the roots.
	const ferns = new Inst();
	const fernAt = (x: number, z: number, grown: number) => {
		const size = grown * findClearing(x, z);
		const n = 6 + Math.floor(r() * 3);
		const col = lerp3(hex('#2d5e3a'), hex('#4f8a6c'), r());
		for (let f = 0; f < n; f++) ferns.push([x, heightAt(x, z) - 0.01, z], size * r.in(0.75, 1.1), (f / n) * TAU + r.s() * 0.3, r.in(0.3, 0.75), r() * TAU, 0, col, 0.6);
	};
	for (let i = 0; i < Math.round(1500 * k); i++) {
		const x = -1 + r.s() * 20;
		const z = r.s() * 20;
		if (!inView(x, z, wide) || !grows(x, z) || pathAt(x, z) > 0.2) continue;
		const shade = smooth(0.5, 3.5, x - z * 0.3 - 0.5) + (Math.hypot(x - TREE[0], z - TREE[2]) < 3.5 ? 0.6 : 0);
		if (noise2(x * 0.8 + 3, z * 0.8) + shade * 0.35 > 0.72) fernAt(x, z, r.in(0.4, 0.75));
	}
	// And a fringe of them where the concrete ends: bigger, crowding the slabs' edge, the crates and the pipes.
	// (Not in front of the slabs, where they would stand between the eye and the two at the terminal.)
	for (let i = 0; i < Math.round(700 * k); i++) {
		const x = r.in(-7.6, 4.8);
		const z = r.in(-1.6, 5.2);
		if (!grows(x, z) || pathAt(x, z) > 0.2 || x + z > 2.2) continue;
		const near = [0.5, -0.5].some((dx) => slabAt(x + dx, z, 0)) || [0.5, -0.5].some((dz) => slabAt(x, z + dz, 0));
		if (near && noise2(x * 1.1 + 17, z * 1.1 + 4) > 0.58) fernAt(x, z, r.in(0.42, 0.72));
	}
	// And two grown over the old spanner up the meadow (world.ts `FINDS`), one each side of it: placed, no draws.
	for (const [dx, dz, size, col] of [[-0.12, 0.16, 0.42, '#2d5e3a'], [0.16, -0.12, 0.34, '#4f8a6c']] as const) {
		const x = FINDS.spanner.x + dx;
		const z = FINDS.spanner.z + dz;
		for (let f = 0; f < 7; f++) ferns.push([x, heightAt(x, z) - 0.01, z], size * (0.85 + 0.2 * ((f * 5) % 7) / 7), (f / 7) * TAU + dx * 3, 0.45 + 0.05 * (f % 3), f * 1.7, 0, hex(col), 0.6);
	}
	flush('frond', ferns, false, 'fern');

	// Wildflowers in drifts: white and yellow in the sun, pink at the wood's edge.
	const stems = new Inst();
	const heads = new Inst();
	for (let i = 0; i < Math.round(5200 * k); i++) {
		const x = -1 + r.s() * 19;
		const z = r.s() * 19;
		if (!inView(x, z, wide) || !grows(x, z)) continue;
		const drift = fbm2(x * 0.45 + 9, z * 0.45 + 70);
		if (drift < 0.56) continue;
		const which = noise2(x * 0.2 + 31, z * 0.2 + 5);
		const col = which < 0.4 ? hex('#e9e4f0') : which < 0.7 ? hex('#e8d94a') : hex('#c85a8a');
		const p: V3 = [x, heightAt(x, z) - 0.01, z];
		const h = r.in(0.24, 0.42) * findClearing(x, z);
		const yaw = r() * TAU;
		const lean = r.in(0.05, 0.3);
		const ph = r() * TAU;
		stems.push(p, h, yaw, lean, ph, 0, hex('#5c9440'), 0.9);
		heads.push(p, h, yaw, lean, ph + 16 * TAU, 0, col, 0.9);
	}
	// Clumps at the clearing's edge: a dozen heads of one colour together.
	for (let c = 0; c < Math.round(46 * k); c++) {
		const cx = r.in(-7.2, 4.6);
		const cz = r.in(-1.4, 5.0);
		if (!grows(cx, cz) || pathAt(cx, cz) > 0.3) continue;
		const col = hex(r.pick(['#e9e4f0', '#e8d94a', '#c85a8a', '#e08a3c', '#8fc0d0']));
		for (let i = 0; i < 12; i++) {
			const x = cx + r.s() * 0.32;
			const z = cz + r.s() * 0.32;
			if (!grows(x, z)) continue;
			const h = r.in(0.3, 0.5);
			const yaw = r() * TAU;
			const lean = r.in(0.05, 0.3);
			const ph = r() * TAU;
			const p: V3 = [x, heightAt(x, z) - 0.01, z];
			stems.push(p, h, yaw, lean, ph, 0, hex('#5c9440'), 0.9);
			heads.push(p, h, yaw, lean, ph + 16 * TAU, 0, col, 0.9);
		}
	}
	flush('blade', stems, false, 'stem');
	flush('flower', heads, false);

	// The trees' leaves: on the skin of each crown, lighter where the crown faces the sun.
	const drippers: Dripper[] = [];
	const leaves = new Inst();
	const unseen = new Inst();
	for (const cr of crowns) {
		if (cr.unseen) {
			// Shade only: a flat raft of big leaves, with holes for the light to come through.
			for (let i = 0; i < 230 * cr.r[0]; i++) {
				const a = r() * TAU;
				const d = Math.sqrt(r());
				const p: V3 = [cr.c[0] + Math.cos(a) * d * cr.r[0], cr.c[1] + r.s() * cr.r[1], cr.c[2] + Math.sin(a) * d * cr.r[2]];
				if (noise2(p[0] * 0.9, p[2] * 0.9) > 0.3) unseen.push(p, r.in(0.5, 0.8), r() * TAU, Math.PI / 2 + r.s() * 0.3, r() * TAU, 1, CROWN[2], 0.6);
			}
			continue;
		}
		const n = Math.round(440 * cr.r[0] * cr.r[0] * k);
		for (let i = 0; i < n; i++) {
			const u = r() * 2 - 1;
			const a = r() * TAU;
			const s = Math.sqrt(1 - u * u);
			const d: V3 = [Math.cos(a) * s, u, Math.sin(a) * s];
			if (d[1] < -0.55) continue;
			const p: V3 = [cr.c[0] + d[0] * cr.r[0], cr.c[1] + d[1] * cr.r[1], cr.c[2] + d[2] * cr.r[2]];
			const lit = dot(d, sun2) * 0.42 + 0.3 + 0.2 * d[1] + (r() - 0.5) * 0.25 + (cr.tone - 0.5) * 0.15;
			const col = CROWN[Math.max(0, Math.min(5, Math.floor(lit * 6)))];
			const size = r.in(0.15, 0.24);
			const yaw = a + Math.PI / 2 + r.s() * 0.9;
			const pitch = -Math.asin(Math.max(-0.2, d[1])) + r.s() * 0.4;
			const key = r() * TAU;
			const open = leaves.push(p, size, yaw, pitch, key, 1, col, r.in(0.5, 1.1));
			// The leaves of a crown's underside and rim let their water go into the air: every so-manyth is followed by a drop.
			// (The heavy ones: the shader's `leafLoad` swings a leaf wide when the fraction of its number times 0.618 is under 0.2.)
			if (d[1] < 0.15 && (key * 0.618) % 1 < 0.19 && i % 2 === 0 && Math.hypot(p[0] + 1, p[2] - 1) < 9) drippers.push({ p, key, open });
		}
	}
	flush('leaf', unseen, true, 'unseen');
	draws[draws.length - 1].hidden = true;
	flush('leaf', leaves, true, 'crown');

	// Ivy on the machine (world.ts `ivy`): a leaf at every point of every creeping stem, on its petiole, to either side
	// of the stem in turn: laid along the surface (its width across the way it points, so it lies flat on a top and
	// faces out from a wall) and tipped down a wall or a post. And leaf under leaf down every hanging strand, smaller
	// toward its tip, each riding the point of the stem it is on (ivy.ts moves the strands): a strand's leaves face out
	// from what it hangs off and droop. The stretches of the strands' stems are drawn too ('stalk').
	const ir = rng(IVY_SEED + 1);
	const iv = new Inst();
	const lean = (tip: V3): [number, number] => [Math.atan2(tip[0], tip[2]), Math.acos(Math.max(-1, Math.min(1, tip[1])))];
	const ivyCol = (n: V3) => IVY[Math.max(0, Math.min(5, Math.floor((dot(n, sun2) * 0.4 + 0.45 + (ir() - 0.5) * 0.5) * 6)))];
	const downAlong = (n: V3): V3 => {
		const d: V3 = [n[1] * n[0], n[1] * n[1] - 1, n[1] * n[2]];
		const l = Math.hypot(d[0], d[1], d[2]);
		return l > 1e-4 ? [d[0] / l, d[1] / l, d[2] / l] : [0, 0, 0];
	};
	for (const c of ivy.creepers) {
		const m = c.pts.length;
		for (let i = 0; i < m; i++) {
			if (phone && ir() < 0.4) continue;
			const p = c.pts[i];
			const n = c.n[i];
			const st = norm(sub(c.pts[Math.min(i + 1, m - 1)], c.pts[Math.max(i - 1, 0)]));
			const side = i % 2 === 0 ? 1 : -1;
			const steep = 1 - Math.abs(n[1]);
			const tip = norm(add(add(mulS(downAlong(n), 0.85 * steep), mulS(cross(n, st), side * (0.25 + 0.6 * (1 - steep)))), add(mulS(n, 0.32), mulS(st, 0.1))));
			const [yaw, pitch] = lean(tip);
			const key = ir() * TAU;
			const open = iv.push(p, ir.in(0.16, 0.24), yaw, pitch, key, 1, ivyCol(n), 0.5);
			// The heavy leaves that hang before the cabinets' faces and off the catwalk let their drops go where they are seen.
			if ((key * 0.618) % 1 < 0.19 && p[1] > 0.9 && p[1] < 2.6 && p[0] > -2.4 && p[0] < 1.0 && p[2] > -1.2 && p[2] < -0.7) drippers.push({ p, key, open, ivy: true });
		}
	}
	const sl = new Inst();
	const stalks = new Inst();
	let node = 0;
	for (const st of ivy.strands) {
		const across: V3 = [-st.out[2], 0, st.out[0]];
		const rest = (d: number): V3 => [st.top[0] + st.out[0] * ROPE.room, st.top[1] - d, st.top[2] + st.out[2] * ROPE.room];
		for (let k = 0; k < st.segs; k++) stalks.push(rest(((k + 0.5) * st.len) / st.segs), 0.02, 0, 0, ir() * TAU, 4, IVY_STALK, node + k);
		let side = ir() < 0.5 ? 1 : -1;
		for (let d = 0.03 + ir() * 0.03; d < st.len - 0.01; d += ir.in(0.045, 0.07)) {
			side = -side;
			const u = d / st.len;
			const at = Math.min(u * st.segs, st.segs - 0.001);
			const tip = norm(add(add(mulS(st.out, 0.45), mulS(across, side * ir.in(0.2, 0.5))), [0, -0.8, 0]));
			const [yaw, pitch] = lean(tip);
			sl.push(rest(d), ir.in(0.15, 0.2) * (1 - 0.45 * u), yaw, pitch, ir() * TAU, 3, ivyCol(st.out), node + at);
		}
		node += st.segs + 1;
	}
	flush('ivy', iv, false, 'ivy');
	flush('ivy', sl, false, 'strand');
	flush('stalk', stalks, false, 'stalk');

	// Leaves from the trees: each lets go from its twig, comes down, lies in the grass or on the slabs for a minute or
	// two, browning, and crumbles (the shader's `plant`, kind 2): at any moment most of them are lying. Three kinds of
	// tree, by the leaf's number (the shader reads the same fraction for its shape): broad (the great tree's),
	// narrow and long, round.
	const falling = new Inst();
	const LEAF_KINDS = [
		[CROWN[4], CROWN[5], hex('#c9ab45'), hex('#d48a45')],
		[hex('#b8b04a'), hex('#9aa84a'), hex('#d6b85a')],
		[hex('#d07a3a'), hex('#b5502e'), hex('#e0a040')],
	];
	for (let i = 0; i < Math.round(350 * k); i++) {
		// (Not over anything solid, with room for the drift as it comes down: it would fall through it.)
		let x = -1 + r.s() * 8;
		let z = r.s() * 6;
		for (let tries = 0; tries < 16 && solidAt(x, z, 0.5); tries++) {
			x = -1 + r.s() * 8;
			z = r.s() * 6;
		}
		const y = r.in(4.0, 7.5);
		const key = r() * 10;
		const sp = (key * 0.37) % 1;
		falling.push([x, y, z], r.in(0.12, 0.2), r() * TAU, Math.max(0.6, y - heightAt(x, z)), key, 2, r.pick(LEAF_KINDS[sp < 0.33 ? 0 : sp < 0.66 ? 1 : 2]), 1);
	}
	flush('leaf', falling, false, 'falling');

	return { verts: new Float32Array(sh.data), inst: new Float32Array(all), draws, drippers };
}

/** A leaf whose dumped water is followed as a drop: where it hangs, its own number (the clock it dumps on), how open it is. */
export type Dripper = { p: V3; key: number; open: number; ivy?: boolean };

/** The cards that stay where they are. */
/**
 * How large a butterfly's loop about (x, z) may be (its strength, 1 at most): the shader's loop (carried(), kind 5)
 * reaches 1.6 m either way across x and 1.4 m along z at 1, and is made smaller until that box keeps `LOOP_CLEAR` from
 * every tall thing's footprint (each taken as its bounding round). Nothing flying through a tall thing can slide
 * round it without a jump (flow.ts keepOut): a loop through the post had a butterfly hop 0.2 to 0.4 m a frame.
 * Refuses a place where the loop would shrink under half: move the butterfly.
 */
const LOOP_CLEAR = 0.15;
function loopRoom(x: number, z: number, tall: readonly { name: string; x: number; z: number; hx: number; hz: number; r?: number }[]): number {
	let f = 1;
	for (const s of tall) {
		const round = s.r ?? Math.hypot(s.hx, s.hz);
		const gap = (k: number) => Math.hypot(Math.max(0, Math.abs(s.x - x) - 1.6 * k), Math.max(0, Math.abs(s.z - z) - 1.4 * k)) - round;
		while (f > 0 && gap(f) < LOOP_CLEAR) f -= 0.01;
		if (f < 0.5) throw new Error(`plants: the butterfly at (${x}, ${z}) has no room to loop: the ${s.name} at (${s.x.toFixed(2)}, ${s.z.toFixed(2)}) stands in it`);
	}
	return Math.round(f * 100) / 100;
}

/**
 * The cards. `shift`: 0 on the page; any other lays what the wind carries (the torn leaves, the wind lines, the path's
 * dust, the seeds, the butterflies' phases) from streams of its own, so hero-wind-check --shift measures that they move
 * smoothly wherever they are, not where one seed happened to put them. (Draws skipped from the one stream were no
 * good: the loops between take what they take and the stream fell back into step, so shifts 1, 3 and 4 laid the same
 * wind lines a card or two along.)
 */
export function buildCards(r: Rng, crowns: Crown[], drippers: Dripper[], shift = 0): Float32Array {
	const out: number[] = [];
	const card = (p: V3, size: number, kind: number, phase: number, lit: number, w: number, col: V3, strength = 1) => out.push(p[0], p[1], p[2], size, kind, phase, lit, w, col[0], col[1], col[2], strength);
	// Embers through the grate, sparks out of the stack: the fire's sparks leave only by an opening there is. (The
	// fire behind the door's glass is the glass's own: the shader paints it there, shaders.wgsl.ts `fireBox`, and
	// nothing of the fire is drawn in front of that glass: hero-air-check.)
	const [fx, , fz] = PLACES.door;
	// Leaves a gust tears off the crowns as its front goes through.
	const seen = crowns.filter((c) => !c.unseen && Math.hypot(c.c[0] + 1, c.c[2]) < 13);
	const leaf = (q: Rng) => {
		const c = q.pick(seen);
		const a = q() * TAU;
		card([c.c[0] + Math.cos(a) * c.r[0] * 0.9, c.c[1] - c.r[1] * q.in(0, 0.6), c.c[2] + Math.sin(a) * c.r[2] * 0.9], q.in(0.07, 0.11), 6, q(), 9, 0, q.pick([CROWN[3], CROWN[4], CROWN[5], hex('#c9ab45')]));
	};
	// (At a shift, from a stream of its own, the page's draws still taken and the card dropped: what is laid after
	// them stays where it is on the page.)
	const lr = rng(0x7ea5 * shift);
	for (let i = 0; i < 90 && seen.length; i++) {
		leaf(r);
		if (shift) {
			out.length -= 12;
			leaf(lr);
		}
	}
	// The weather's own cards. Their light numbers are the shader's `litCard`: 17 things dripping, 18 rain on the
	// hot firebox. (Mist is in the air's haze, compose.)
	const drop = hex('#93b4bd');
	// A drop (7) and the splash where it lands (8, on water a ring: slot 20), on one clock. Off the edges, each on its
	// own; off the leaves, when the leaf dumps (the leaf's number is the clock, the shader's `leafLoad`).
	const fallTo = (p: V3, key: number, open: number, far: number) => {
		const land = landAt(p[0], p[1], p[2]);
		const dist = Math.min(far, p[1] - land.y - 0.02);
		if (dist < 0.25) return;
		card(p, 0.035, 7, key, 17, dist, drop, open);
		// (On water the drop's ring is the water's own; on stone a small crown.)
		if (p[1] - land.y - 0.02 <= far && !land.water) card([p[0], land.y + 0.04, p[2]], 0.055, 8, key, 17, dist, hex('#b9cdd0'), open);
	};
	for (const e of DRIP_EDGES) for (let i = 0; i < e.n; i++) fallTo(lerp3(e.a, e.b, r()), r(), 0, e.drop);
	const crownDrips = drippers.filter((d) => !d.ivy);
	const drips = [...crownDrips.filter((_, i) => i % Math.max(1, Math.ceil(crownDrips.length / 170)) === 0), ...drippers.filter((d) => d.ivy)];
	for (const d of drips) fallTo([d.p[0], d.p[1] - 0.06, d.p[2]], d.key, 1 + d.open, 6);
	// Petals the rain knocks down: a handful, in the flowers' colours, gathered where water leaves them: at the
	// hollows' edges and against what stands on the pad (slot 19 is how many have fallen so far this visit).
	const PETALS = [hex('#f08fb4'), hex('#f3ecd2'), hex('#f6c55a'), hex('#f08fb4')];
	for (let i = 0, laid = 0; i < 3000 && laid < 26; i++) {
		let x = -6.2 + r() * 9.6;
		let z = -1.46 + r() * 4.8;
		if (laid < 18) {
			const h = POOLS[i % POOLS.length];
			const a = r() * TAU;
			const d = r.in(0.82, 0.98);
			const c = Math.cos(h.yaw), sn = Math.sin(h.yaw);
			const qx = Math.cos(a) * d * h.rx, qz = Math.sin(a) * d * h.rz;
			x = h.x + qx * c - qz * sn;
			z = h.z + qx * sn + qz * c;
		} else if (!solidAt(x, z, 0.34)) continue;
		// (Where the water stands it floats, circling and drifting up to 0.13 m: it needs that room from what stands.)
		if (!slabAt(x, z, 0.06) || solidAt(x, z, 0.2)) continue;
		card([x, FLOOR + 0.008, z], r.in(0.04, 0.055), 9, r(), 19, 0, r.pick(PETALS), 0);
		laid++;
	}
	// And a few petals in the air while it rains hard, torn off and carried on the gusts.
	for (let i = 0; i < 8; i++) card([-2 + r.s() * 5, r.in(0.5, 1.6), 1.5 + r.s() * 3], r.in(0.045, 0.06), 6, r(), 16, 0, r.pick(PETALS));
	// (Steam off the firebox's roof where the rain falls on it hot: from the roof, not inside the iron.)
	const roof = MACHINE_AIR.find((s) => s.name === 'firebox')!.h;
	for (let i = 0; i < 9; i++) card([fx + r.s() * 0.8, roof + 0.1 + r() * 0.15, fz - 0.5 - r() * 0.9], r.in(0.11, 0.18), 2, r(), 18, 0.6, hex('#8793a0'));
	for (let i = 0; i < 3; i++) card([PLACES.stackTop[0] + r.s() * 0.2, PLACES.stackTop[1], PLACES.stackTop[2] + r.s() * 0.2], r.in(0.14, 0.2), 2, r(), 18, 0.6, hex('#8793a0'));
	// (Out through the grate's bars, low: they climb 0.3 m at most, under the door's glass; the shader's ember `w`.)
	for (let i = 0; i < 8; i++) card([PLACES.grate[0] + r.s() * 0.45, PLACES.grate[1], PLACES.grate[2] + 0.15], r.in(0.03, 0.05), 3, r(), 0, 0.3, C.ember);
	for (let i = 0; i < 22; i++) card([PLACES.stackTop[0] + r.s() * 0.2, PLACES.stackTop[1], PLACES.stackTop[2] + r.s() * 0.2], r.in(0.04, 0.07), 3, r(), 0, 0, r() < 0.5 ? C.ember : C.yellow);
	// Smoke from the stack while the fire burns.
	for (let i = 0; i < 9; i++) card(PLACES.stackTop, 0.3, 2, i / 9, 0, 2.6, hex(i % 2 ? '#59616e' : '#7c8794'));
	// Moths round the lamp on the post.
	for (let i = 0; i < 7; i++) card([PLACES.post[0] + r.s() * 0.25, PLACES.post[1] - 0.1 + r.s() * 0.2, PLACES.post[2] + r.s() * 0.25], 0.05, 1, r(), 8, 0, hex('#f3ecd2'), 1.3);
	// Dust in the light by day, fireflies by night, sparks adrift once the fire is up.
	for (let i = 0; i < 90; i++) card([-2 + r.s() * 6.5, r.in(0.5, 3.4), 1 + r.s() * 4.5], 0.035, 1, r(), 9, 0, hex('#fbe59a'), 1.5);
	for (let i = 0; i < 70; i++) card([-1 + r.s() * 9, r.in(0.3, 2.2), 1 + r.s() * 6], 0.045, 1, r(), 13, 0, hex('#d3dc7a'), 2.2);
	for (let i = 0; i < 40; i++) card([-2.6 + r.s() * 3.5, r.in(0.6, 3.6), 0.2 + r.s() * 2.6], r.in(0.035, 0.06), 1, r(), 14, 0, r() < 0.5 ? C.ember : C.yellow, 1.8);
	// What the wind carries and how it is drawn (wind.ts, the one wind; the shader moves each on the gust fronts):
	// wind lines over the clearing, a few to a front (10); grains of dust off the path while it is dry (11); seeds
	// off the meadow, light, so a front lifts them (6 with a strength under 1).
	const wr = shift ? rng(0x3d17 * shift) : r;
	for (let i = 0; i < 16; i++) card([-6 + wr() * 8.5, wr.in(0.5, 2.4), -0.6 + wr() * 6], wr.in(0.55, 0.8), 10, wr(), 9, 0, hex('#e4ece6'));
	for (let i = 0; i < 9; i++) {
		const z = wr.in(3.5, 6.5);
		const x = pathMid(z) + wr.s() * 0.35;
		for (let j = 0; j < 4; j++) card([x + wr.s() * 0.15, heightAt(x, z) + 0.04, z + wr.s() * 0.15], wr.in(0.022, 0.032), 11, wr(), 9, 0, wr.pick([hex('#c9b48a'), hex('#a8936c')]));
	}
	for (let i = 0; i < 14; i++) card([-5.5 + wr() * 6, wr.in(0.25, 0.6), 1.8 + wr() * 3.2], wr.in(0.025, 0.035), 6, wr(), 9, 0, hex('#f3ecd2'), 0.12);
	// Butterflies over the flowers, by day, each looping about its place, its loop as large as keeps it clear of the
	// tall things (loopRoom).
	const tall = airSolids().filter((s) => s.h >= TALL);
	for (const [x, z, col] of [[-3.6, 3.6, '#e9e4f0'], [1.8, 3.4, '#e8d94a'], [-5.5, 0.5, '#8fc0d0'], [0.5, 4.6, '#e9e4f0'], [-1.5, 2.6, '#f6a53a']] as const) card([x, 0.75, z], 0.085, 5, wr(), 9, 0, hex(col), loopRoom(x, z, tall));
	// (Steam from the kettle: story.ts, where the kettle is: the robot carries it now and then.)
	return new Float32Array(out);
}

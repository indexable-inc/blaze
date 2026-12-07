/**
 * Whether a place in the home scene works for the robot to stand and work at, and for things laid or built there: in
 * a millisecond, before any run of the sim. For each stand it says
 * - `fire`: standing in the fire's mirror image (behave.ts `hidesFire`, with the margin `Walker.clearMirror` keeps):
 *   on a wet morning nobody may stand there, so a beat played there waits on the weather;
 * - `seen`: how much of the robot (a box its size, feet to aerial) the solids nearer the eye cover on the wide and
 *   the phone picture (the most any one covers, and which), and how far inside each picture it is (frames.ts `inFrame`);
 * - `room`: from its middle to the nearest solid, less its radius, and whether the robot's way grid has it open;
 * - `bow`: whether its head clears every solid when it bows to the ground straight ahead (`pickUp`, `layDown`: the
 *   head goes `BOW.fwd` ahead and must keep `BOW.clear` from a solid's side; the feeder counts with its tray on), judged
 *   at a stand parts are laid out from;
 * - `back`: whether the key on its back clears every solid (it stands `BACK.fwd` behind its middle), at its facing and
 *   as it turns there to and from each way in and out, the clearer way round;
 * - `way`: the way the robot plans to it (`wayFrom`) from its keys (`SPOTS.terminal`) and from the other stands,
 *   and each part that lies within a foot's reach of that way (it walks over it: the collide check finds its feet in
 *   the part).
 * And for each part (or thing): where it lies, how much of it the solids nearer the eye cover on each picture, its
 * room from the solids, and how far it is from each stand and from the feeder.
 *
 * With no stand given it checks the works as projects.ts lays them (`STANDS`, each part where it lies at the start):
 * edit projects.ts or world.ts, then run this before any sim check. Otherwise give stands and parts by hand:
 *
 *   bun scripts/hero-place-check.ts                                  # the works as they are
 *   bun scripts/hero-place-check.ts --stand -1.32,-0.42,30 --part tray:0.15,0.5 --part tin:0.15,0.75,0.05
 *   bun scripts/hero-place-check.ts --thing roof:-1.62,2.72,0.9,0.5   # a thing at x,z, h high, r round: is it seen
 *   bun scripts/hero-place-check.ts --json                           # the same as one JSON object
 *   bun scripts/hero-place-check.ts --controls                       # each planted bad place fails as planted
 *
 * A stand is x,z,deg: deg its turn from facing the eye, to its left (projects.ts `TURNED`). A part is
 * name:fwd,right[,r], ahead of and to the right of the stand given last (r its size, 0.1 by default). Exits 1 when a
 * stand fails `fire`, `room`, `bow` or `back`, or a part lies in a way; `seen` is told, not judged.
 *
 * The bow and the back are measured, not posed: the head's reach from the collide check on a robot bowing at stands
 * near the feeder (`bow` 0.19 and 0.35 m: its head into the feeder and its tray, 20 to 60 mm; 0.43, the lay stand of
 * 8fb9652d5f, and 0.48: clear), the key's from one turned with its back to the cabinets (55 mm into them at 0.6 m
 * behind its middle; a stand 5 cm nearer them than `back` allows put it 38 mm in as it turned to leave).
 */
import '../client/lib/hero/engine';
import { OPENING, SPOTS, Sim, hidesFire } from '../client/lib/hero/behave';
import { bodySolids } from '../client/lib/hero/body';
import { FRAMES, type FrameName, cameraAxes, inFrame } from '../client/lib/hero/frames';
import { frameView } from '../client/lib/hero/mount';
import { AT, ARMS, FOOTING, PARTS, STANDS, worksBalls } from '../client/lib/hero/projects';
import { RB } from '../client/lib/hero/rig';
import { FLOOR, SOLIDS, type Solid, WORKS } from '../client/lib/hero/world';

/** The robot as a box for what covers it on the picture: half its width, its height. */
const BODY = { half: 0.21, h: 1.25 };
/** The head when it bows to the ground: this far ahead of its middle, as low as this, and this far from a solid's side. */
const BOW = { fwd: 0.37, y: 0.6, clear: 0.42 };
/** The key on its back: this far behind its middle, at this height, this far from a solid's side. */
const BACK = { fwd: 0.6, y: 0.55, clear: 0.06 };
/** A part within this of the way (past its own size) is under a foot: the robot's feet land this far either side of its way. */
const FEET = 0.2;
/** The fire's margin: `Walker.clearMirror` keeps this far out of the image beyond the robot's radius. */
const FIRE_MARGIN = 0.05;
/** The robot's height for what it hides behind it (behave.ts `Robot.tall`). */
const TALL = 1.05;

const solids = bodySolids(SOLIDS);
const FEEDER = WORKS.feeder;

/**
 * The way the robot plans from a to b (`Walker.plan`) round what it would rather not walk over (`Walker.soft`, projects.ts
 * `worksSoft`): the standing feeder, and each thing given; straight through when there is no way round.
 */
function wayFrom(a: [number, number], b: [number, number], things: readonly Thing[]): [number, number][] | null {
	const soft = [{ x: FEEDER.x, z: FEEDER.z, r: ARMS }, ...things.map((t) => ({ x: t.x, z: t.z, r: t.r + FOOTING }))];
	return (grid.path(a, b, soft) ?? grid.path(a, b, [])) as [number, number][] | null;
}
/** From (x, z) to the side of solid s, flat; and whether s stands up to height y. */
function sideDist(s: Solid, x: number, z: number): number {
	if (s.r !== undefined) return Math.hypot(x - s.x, z - s.z) - s.r;
	const c = Math.cos(s.yaw);
	const sn = Math.sin(s.yaw);
	const dx = x - s.x;
	const dz = z - s.z;
	const lx = dx * c - dz * sn;
	const lz = dx * sn + dz * c;
	return Math.hypot(Math.max(0, Math.abs(lx) - s.hx), Math.max(0, Math.abs(lz) - s.hz));
}
/** The nearest solid to (x, z) standing up to height y (the feeder with its tray on), and how far. */
function nearest(x: number, z: number, y = 0): { d: number; name: string } {
	let best = { d: Infinity, name: '' };
	for (const s of solids) {
		if (s.h < y) continue;
		// (Up where the tray is, the feeder is as wide as its tray.)
		const d = s.name === 'works-feeder' && y > FEEDER.len / 2 ? Math.hypot(x - s.x, z - s.z) - Math.hypot(FEEDER.tray.hx, FEEDER.tray.hz) : sideDist(s, x, z);
		if (d < best.d) best = { d, name: s.name };
	}
	return best;
}

// The pictures: each point's place in pixels of a still of the whole frame, and what is nearer the eye.
const PICS: { name: FrameName; w: number; h: number }[] = [
	{ name: 'wide', w: 1600, h: 900 },
	{ name: 'phone', w: 600, h: 750 },
];
type Rect = [number, number, number, number];
const project = PICS.map(({ name, w, h }) => {
	const f = frameView(name, w, h);
	const { right, up } = cameraAxes(f.yaw, f.pitch);
	return (p: number[]): [number, number] => {
		const d = [p[0] - f.centre[0], p[1] - f.centre[1], p[2] - f.centre[2]];
		return [w / 2 + (d[0] * right[0] + d[1] * right[1] + d[2] * right[2]) / f.upp, h / 2 - (d[0] * up[0] + d[1] * up[1] + d[2] * up[2]) / f.upp];
	};
});
const rectOf = (pr: (p: number[]) => [number, number], pts: number[][]): Rect => {
	const s = pts.map(pr);
	return [Math.min(...s.map((q) => q[0])), Math.min(...s.map((q) => q[1])), Math.max(...s.map((q) => q[0])), Math.max(...s.map((q) => q[1]))];
};
const area = (r: Rect) => Math.max(0, r[2] - r[0]) * Math.max(0, r[3] - r[1]);
const meet = (a: Rect, b: Rect): Rect => [Math.max(a[0], b[0]), Math.max(a[1], b[1]), Math.min(a[2], b[2]), Math.min(a[3], b[3])];
/** A box about (x, z): half `half` across, from y0 up to y1 (the corners on the eye's diagonals). */
const boxPts = (x: number, z: number, half: number, y0: number, y1: number) => [-1, 1].flatMap((a) => [-1, 1].flatMap((b) => [y0, y1].map((y) => [x + a * half, y, z + b * half])));
const solidPts = (s: Solid): number[][] => {
	if (s.r !== undefined) return boxPts(s.x, s.z, s.r, 0, s.h);
	const c = Math.cos(s.yaw);
	const sn = Math.sin(s.yaw);
	return [-1, 1].flatMap((a) => [-1, 1].flatMap((b) => [0, s.h].map((y) => [s.x + a * s.hx * c + b * s.hz * sn, y, s.z - a * s.hx * sn + b * s.hz * c])));
};
/** How much of a box at (x, z) the solids nearer the eye cover on each picture: the most any one covers, and which. */
function seen(x: number, z: number, half: number, y0: number, y1: number) {
	return PICS.map((pic, i) => {
		const box = rectOf(project[i], boxPts(x, z, half, y0, y1));
		let hid = 0;
		let by = '';
		for (const s of solids) {
			if (s.x + s.z <= x + z || s.name === 'works-feeder' || s.name === 'works-roof') continue;
			const a = area(meet(box, rectOf(project[i], solidPts(s)))) / Math.max(1e-9, area(box));
			if (a > hid) [hid, by] = [a, s.name];
		}
		return { pic: pic.name, hid: Math.round(hid * 100), by, inside: +inFrame(pic.name, [x, FLOOR + (y1 - y0) / 2, z]).toFixed(2) };
	});
}

const sim = new Sim(1, SOLIDS, OPENING);
const grid = sim.robot.grid;
const segDist = (p: [number, number], a: [number, number], b: [number, number]) => {
	const dx = b[0] - a[0];
	const dz = b[1] - a[1];
	const t = Math.max(0, Math.min(1, ((p[0] - a[0]) * dx + (p[1] - a[1]) * dz) / (dx * dx + dz * dz || 1)));
	return Math.hypot(p[0] - a[0] - t * dx, p[1] - a[1] - t * dz);
};
const deg = (face: number) => Math.round(((((face + Math.PI / 4) * 180) / Math.PI + 540) % 360) - 180);
const f2 = (v: number) => v.toFixed(2);

/** A stand: where the robot stands, facing `face` (projects.ts `Stand`), named. */
export type Stand = { name: string; x: number; z: number; face: number };
/** A part or thing on the ground at (x, z), `h` high and `r` round; `of`: the stand it is laid out from, if any. */
export type Thing = { name: string; x: number; z: number; h: number; r: number; of: string | null };
/** A stand from x, z and its turn from facing the eye (degrees, to its left). */
export const standAt = (name: string, x: number, z: number, turn: number): Stand => ({ name, x, z, face: -Math.PI / 4 + (turn * Math.PI) / 180 });
/** A part `fwd` ahead of stand s and `right` to its right, laid out from it. */
export const partAt = (s: Stand, name: string, fwd: number, right: number, r = 0.1): Thing => ({ name, x: s.x + fwd * Math.cos(s.face) + right * Math.sin(s.face), z: s.z - fwd * Math.sin(s.face) + right * Math.cos(s.face), h: 0.1, r, of: s.name });
type Seen = { pic: FrameName; hid: number; by: string; inside: number };
export type StandRow = { name: string; x: number; z: number; deg: number; fails: string[]; fire: boolean; seen: Seen[]; room: { d: number; by: string; open: boolean }; bow: { d: number; by: string; need: number; judged: boolean }; back: { d: number; by: string }; feeder: { d: number; off: number }; ways: { from: string; path: string[] | null; over: string[] }[] };
export type PartRow = { name: string; x: number; z: number; seen: Seen[]; room: { d: number; by: string }; stands: string[]; feeder: number };
/** The stands and things checked: each row, and whether any stand failed. */
export function placeCheck(stands: readonly Stand[], things: readonly Thing[]): { failed: boolean; stands: StandRow[]; parts: PartRow[] } {
	const out = { failed: false, stands: [] as StandRow[], parts: [] as PartRow[] };
	for (const s of stands) {
		const fails: string[] = [];
		const fire = hidesFire(s.x, s.z, RB.radius + FIRE_MARGIN, TALL);
		if (fire) fails.push('fire');
		const room = nearest(s.x, s.z);
		const open = grid.open(s.x, s.z);
		if (room.d < RB.radius || !open) fails.push('room');
		const bow = nearest(s.x + BOW.fwd * Math.cos(s.face), s.z - BOW.fwd * Math.sin(s.face), BOW.y);
		// (Judged where it bows: a stand parts are laid out from.)
		const judged = things.some((t) => t.of === s.name);
		if (judged && bow.d < BOW.clear) fails.push('bow');
		// The ways to it, and the parts within a foot of them.
		const froms: [string, [number, number]][] = [['keys', [SPOTS.terminal.x, SPOTS.terminal.z]], ...stands.filter((o) => o !== s).map((o): [string, [number, number]] => [o.name, [o.x, o.z]])];
		const ways = froms.map(([from, p]) => {
			const path = wayFrom(p, [s.x, s.z], things);
			const over: string[] = [];
			if (path)
				for (const t of things) {
					// (A part beside its own stand is reached, not walked over: only the way's legs before the last count for it.)
					const legs = t.of === s.name ? path.slice(0, -1) : path;
					let d = Infinity;
					for (let j = 1; j < legs.length; j++) d = Math.min(d, segDist([t.x, t.z], legs[j - 1], legs[j]));
					if (d < FEET + t.r) over.push(`${t.name} ${f2(d)}`);
				}
			if (!path || over.length) fails.push(`way from ${from}`);
			return { from, path: path?.map((q) => q.map(f2).join(',')) ?? null, over };
		});
		// The key as it turns on the spot between its facing and each way, the clearer way round (behave.ts
		// `Robot.turnTo`): from the last leg of each way in, and to the first leg of each way out (the way back to
		// there). The least room it has along the worst of them.
		const keyRoom = (h: number) => nearest(s.x - BACK.fwd * Math.cos(h), s.z + BACK.fwd * Math.sin(h), BACK.y);
		const heading = (a: number[], b: number[]) => (Math.hypot(b[0] - a[0], b[1] - a[1]) < 1e-3 ? null : Math.atan2(-(b[1] - a[1]), b[0] - a[0]));
		const legs: number[] = [];
		for (const [, p] of froms) {
			const into = wayFrom(p, [s.x, s.z], things);
			const out = wayFrom([s.x, s.z], p, things);
			if (into && into.length > 1) legs.push(heading(into[into.length - 2], into[into.length - 1]) ?? s.face);
			if (out && out.length > 1) legs.push(heading(out[0], out[1]) ?? s.face);
		}
		let back = keyRoom(s.face);
		for (const leg of legs) {
			const turn = ((((s.face - leg) % (2 * Math.PI)) + 3 * Math.PI) % (2 * Math.PI)) - Math.PI;
			const arcs = [turn, turn - Math.sign(turn) * 2 * Math.PI].map((t) => {
				let worst = keyRoom(leg);
				for (let k = 1; k <= 24; k++) {
					const r = keyRoom(leg + (t * k) / 24);
					if (r.d < worst.d) worst = r;
				}
				return worst;
			});
			const best = arcs[0].d >= arcs[1].d ? arcs[0] : arcs[1];
			if (best.d < back.d) back = best;
		}
		if (back.d < BACK.clear) fails.push('back');
		const feeder = { d: +f2(Math.hypot(FEEDER.x - s.x, FEEDER.z - s.z)), off: Math.round(((((Math.atan2(-(FEEDER.z - s.z), FEEDER.x - s.x) - s.face) * 180) / Math.PI + 540) % 360) - 180) };
		if (fails.length) out.failed = true;
		out.stands.push({ name: s.name, x: +f2(s.x), z: +f2(s.z), deg: deg(s.face), fails, fire, seen: seen(s.x, s.z, BODY.half, FLOOR, BODY.h), room: { d: +f2(room.d - RB.radius), by: room.name, open }, bow: { d: +f2(bow.d), by: bow.name, need: BOW.clear, judged }, back: { d: +f2(back.d), by: back.name }, feeder, ways });
	}
	for (const t of things) {
		const room = nearest(t.x, t.z);
		out.parts.push({ name: t.name, x: +f2(t.x), z: +f2(t.z), seen: seen(t.x, t.z, Math.max(0.04, t.r * Math.SQRT1_2), FLOOR, FLOOR + t.h), room: { d: +f2(room.d - t.r), by: room.name }, stands: stands.map((s) => `${s.name} ${f2(Math.hypot(t.x - s.x, t.z - s.z))}`), feeder: +f2(Math.hypot(t.x - FEEDER.x, t.z - FEEDER.z)) });
	}
	return out;
}

/** The works as projects.ts lays them: its stands (not the heap's), and each part laid out at its stand (a long one, the post or the mast, as its two ends and middle). */
export function worksPlaces(): { stands: Stand[]; things: Thing[] } {
	const stands: Stand[] = Object.entries(STANDS)
		.filter(([name]) => name !== 'heap')
		.map(([name, s]) => ({ name, ...s }));
	const things: Thing[] = [];
	const by = new Map<string, [number, number][]>();
	const sim = new Sim(1, SOLIDS, OPENING);
	sim.works.at = sim.works.at.map(() => AT.laid);
	for (const b of worksBalls(sim)) {
		const l = by.get(b.part) ?? [];
		l.push([b.p[0], b.p[2]]);
		by.set(b.part, l);
	}
	for (const [name, ps] of by) {
		const part = PARTS.find((p) => p.name === name);
		const ends = part?.hands === 2 && part.len > 0 ? [ps[0], ps[Math.floor(ps.length / 2)], ps.at(-1) as [number, number]] : [ps.reduce((a, p) => [a[0] + p[0] / ps.length, a[1] + p[1] / ps.length], [0, 0])];
		const r =
			name === 'tray'
				? Math.hypot(FEEDER.tray.hx, FEEDER.tray.hz)
				: name === 'tin'
					? FEEDER.tin.r
					: name === 'vane'
						? WORKS.spinner.vane.r
						: name === 'baffle'
							? WORKS.baffle.r
							: name === 'roofBrace'
								? 0.14
								: name === 'roofSheet'
									? 0.28
									: 0.05;
		ends.forEach((p, j) => things.push({ name: ends.length > 1 ? `${name}${['A', 'M', 'B'][j]}` : name, x: p[0], z: p[1], h: 0.1, r, of: part?.at ?? null }));
	}
	return { stands, things };
}

/**
 * Planted bad places, one for each way a stand fails: `--controls` checks each fails that way and no other, so a
 * change that blinds one of them (a solid dropped from `solids`, a sign turned in the key's sweep) is seen. Each is a
 * failure met at the works: standing in the fire's image, in the desk crate, the key into the cabinets as the robot
 * turned there, its head into the feeder (wherever it stands) bowing to a part laid off its right, a foot on a part
 * lying across its way in.
 */
const CONTROLS: { want: string; stands: Stand[]; things: Thing[] }[] = (() => {
	const fire = standAt('fire', -1.8, 0.2, -20);
	const room = standAt('room', 0.2, 0.6, -20);
	const back = standAt('back', -1.3, -0.4, -40);
	const bow = standAt('bow', FEEDER.x + 0.24, FEEDER.z - 0.56, -40);
	const way = standAt('way', -0.9, -0.2, -40);
	return [
		{ want: 'fire', stands: [fire], things: [] },
		{ want: 'room', stands: [room], things: [] },
		{ want: 'back', stands: [back], things: [] },
		{ want: 'bow', stands: [bow], things: [partAt(bow, 'part', 0.4, 0.4)] },
		{ want: 'way from keys', stands: [way], things: [{ ...partAt(way, 'part', 0.25, 0), of: null }] },
	];
})();

if (import.meta.main) {
	const args = process.argv.slice(2);
	if (args.includes('--controls')) {
		let bad = 0;
		for (const c of CONTROLS) {
			const got = placeCheck(c.stands, c.things).stands[0].fails;
			const ok = got.length === 1 && got[0] === c.want;
			if (!ok) bad++;
			console.log(`${ok ? 'ok  ' : 'FAIL'} planted ${c.want}: ${got.length ? `fails ${got.join(', ')}` : 'passes'}`);
		}
		console.log(bad ? `FAIL: ${bad} of ${CONTROLS.length} planted places not failed as planted` : `PASS: all ${CONTROLS.length} planted places fail as planted`);
		process.exit(bad ? 1 : 0);
	}
	const JSON_OUT = args.includes('--json');
	const stands: Stand[] = [];
	const things: Thing[] = [];
	const nums = (s: string, n: number, what: string): number[] => {
		const v = s.split(',').map(Number);
		if (v.length < n || v.some((q) => !Number.isFinite(q))) throw new Error(`${what}: expected ${n} numbers, got "${s}"`);
		return v;
	};
	for (let i = 0; i < args.length; i++) {
		const a = args[i];
		if (a === '--json') continue;
		const v = args[++i];
		if (v === undefined) throw new Error(`${a}: needs a value`);
		if (a === '--stand') {
			const [x, z, turn] = nums(v, 3, '--stand x,z,deg');
			stands.push(standAt(`stand ${stands.length + 1}`, x, z, turn));
		} else if (a === '--part') {
			const s = stands.at(-1);
			if (!s) throw new Error('--part: give its --stand first');
			const [name, rest] = v.split(':');
			const [fwd, right, r = 0.1] = nums(rest ?? '', 2, `--part ${name}:fwd,right[,r]`);
			things.push(partAt(s, name, fwd, right, r));
		} else if (a === '--thing') {
			const [name, rest] = v.split(':');
			const [x, z, h = 0.3, r = 0.2] = nums(rest ?? '', 2, `--thing ${name}:x,z[,h,r]`);
			things.push({ name, x, z, h, r, of: null });
		} else throw new Error(`unknown argument ${a} (--stand x,z,deg, --part name:fwd,right[,r], --thing name:x,z[,h,r], --json)`);
	}
	if (stands.length === 0 && things.length === 0) {
		const w = worksPlaces();
		stands.push(...w.stands);
		things.push(...w.things);
	}
	const res = placeCheck(stands, things);
	if (JSON_OUT) console.log(JSON.stringify(res));
	else {
		for (const r of res.stands) {
			console.log(`${r.fails.length ? 'FAIL' : 'ok  '} ${r.name} at (${f2(r.x)}, ${f2(r.z)}) turned ${r.deg} deg${r.fails.length ? `: ${r.fails.join(', ')}` : ''}`);
			console.log(`     fire ${r.fire ? 'IN the image' : 'clear'}; room ${f2(r.room.d)} m past its radius (${r.room.by})${r.room.open ? '' : ', shut on the way grid'}; bow ${f2(r.bow.d)} m of ${BOW.clear} (${r.bow.by}${r.bow.judged ? '' : '; it lays nothing here'}); back ${f2(r.back.d)} m (${r.back.by})`);
			console.log(`     seen: ${r.seen.map((p) => `${p.pic} ${p.hid}% covered${p.hid ? ` by ${p.by}` : ''}, ${p.inside} m inside`).join('; ')}; the feeder ${r.feeder.d} m off, ${Math.abs(r.feeder.off)} deg to its ${r.feeder.off < 0 ? 'right' : 'left'}`);
			for (const w of r.ways) console.log(`     way from ${w.from}: ${w.path ? `${w.path.length} points${w.over.length ? `, over ${w.over.join(', ')}` : ''}` : 'NONE'}`);
		}
		for (const p of res.parts) console.log(`part ${p.name} at (${f2(p.x)}, ${f2(p.z)}): ${p.seen.map((q) => `${q.pic} ${q.hid}% covered${q.hid ? ` by ${q.by}` : ''}, ${q.inside} m inside`).join('; ')}; room ${f2(p.room.d)} (${p.room.by}); from ${p.stands.join(', ')}, the feeder ${f2(p.feeder)}`);
	}
	process.exit(res.failed ? 1 : 0);
}

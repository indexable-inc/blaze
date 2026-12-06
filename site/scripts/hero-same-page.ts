// The engine-neutral half of scripts/hero-same-check.ts: bundled once, and that one bundle run in Bun and in Chrome
// (so another lane's edit between the two runs cannot part them). It walks the simulation as the stills do (seed 1,
// nobody touching it, the weather a held spell) and hashes its state.
import '../client/lib/hero/engine';
import '../client/lib/hero/mount';
import { DT, Sim, askedScenes } from '../client/lib/hero/behave';
import { layWorld } from '../client/lib/hero/scene';
import { type Spell, weatherAt } from '../client/lib/hero/sky';
import { order, unheldFn } from '../client/lib/hero/state';
import { REST, SIM_FNS } from '../client/lib/hero/story';

type Force = NonNullable<Spell['force']>;

/** FNV-1a over 32-bit words, as a hex string at the end. */
class Hash {
	h = 0x811c9dc5;
	private f = new Float64Array(1);
	private u = new Uint32Array(this.f.buffer);
	word(x: number) {
		this.h = Math.imul(this.h ^ (x >>> 0), 0x01000193) >>> 0;
	}
	num(x: number) {
		this.f[0] = x;
		this.word(this.u[0]!);
		this.word(this.u[1]!);
	}
	str(s: string) {
		for (let i = 0; i < s.length; i++) this.word(s.charCodeAt(i));
		this.word(0xffff);
	}
	hex = () => this.h.toString(16).padStart(8, '0');
}

/**
 * Every number, string and flag the simulation's graph holds (state.ts `order`), hashed in that order. Throws on a
 * function under a key the opening's record cannot hold (state.ts `unheldFn`): found here, early in check:hero, not
 * at hero-state-check after the record is made again.
 */
export function stateHash(s: Sim): string {
	const h = new Hash();
	for (const o of order(s)) {
		if (ArrayBuffer.isView(o)) {
			const b = new Uint8Array(o.buffer, o.byteOffset, o.byteLength);
			for (let i = 0; i < b.length; i++) h.word(b[i]!);
			continue;
		}
		const entries: [unknown, unknown][] = o instanceof Map ? [...o] : o instanceof Set ? [...o].map((x) => [x, 1]) : Object.keys(o).map((k) => [k, (o as Record<string, unknown>)[k]]);
		for (const [k, v] of entries) {
			if (typeof k === 'string') h.str(k);
			if (typeof v === 'number') h.num(v);
			else if (typeof v === 'string') h.str(v);
			else if (typeof v === 'boolean') h.word(v ? 1 : 2);
			else if (v === undefined) h.word(3);
			else if (v === null) h.word(4);
			else if (typeof v === 'function' && typeof k === 'string') {
				const why = unheldFn(k, SIM_FNS);
				if (why) throw new Error(`state: in a ${o.constructor?.name ?? 'thing'}: ${why}`);
			}
		}
	}
	return h.hex();
}

export type Walk = { to: number; weather: Force; scenes: string };

/** Steps a simulation begun as the stills begin one (seed 1, nobody touching it) to `o.to` seconds, calling `after` after each step. */
function run(o: Walk, after: (s: Sim) => void) {
	layWorld();
	const s = new Sim(1);
	if (o.scenes) s.asked = askedScenes(o.scenes);
	const end = Math.round(o.to / DT);
	while (s.tick < end) {
		s.step({ ...REST, weather: weatherAt((s.tick + 1) * DT, { seed: 1, origin: 0, force: o.weather, calm: false }) });
		after(s);
	}
}

/** The state's hash at each whole second to `o.to`; with `from`, after each step past step `from` instead. */
export function hashes(o: Walk & { from?: number }): string[] {
	const out: string[] = [];
	const per = Math.round(1 / DT);
	run(o, (s) => {
		if (o.from === undefined ? s.tick % per === 0 : s.tick > o.from) out.push(stateHash(s));
	});
	return out;
}

/** Every value of the state after step `tick` as `path = value` lines (numbers to 17 digits), to diff two engines' by place. */
export function fields(o: Walk, tick: number): string[] {
	const out: string[] = [];
	run({ ...o, to: (tick + 0.5) * DT }, (s) => {
		if (s.tick !== tick) return;
		const name = new Map<object, string>([[s, 'sim']]);
		const show = (v: unknown) => (typeof v === 'number' ? v.toPrecision(17) : String(v));
		for (const o of order(s)) {
			const here = name.get(o) ?? '?';
			if (ArrayBuffer.isView(o)) {
				const a = o as unknown as ArrayLike<number>;
				for (let i = 0; i < a.length; i++) out.push(`${here}[${i}] = ${show(a[i])}`);
				continue;
			}
			const entries: [unknown, unknown][] = o instanceof Map ? [...o] : o instanceof Set ? [...o].map((x, i) => [i, x]) : Object.keys(o).map((k) => [k, (o as Record<string, unknown>)[k]]);
			for (const [k, v] of entries) {
				const p = `${here}.${typeof k === 'object' ? '(key)' : String(k)}`;
				if (v !== null && (typeof v === 'object' || typeof v === 'function')) {
					if (!name.has(v)) name.set(v, p);
				} else out.push(`${p} = ${show(v)}`);
			}
		}
	});
	return out;
}

/**
 * A graph of objects as bytes, read back into a graph the same code made: how the opening's simulation is shipped
 * (story.ts `opening` writes it when the still is rendered, `restore` reads it on the page) instead of walked there.
 *
 * Nothing names a field. `write` walks the whole graph (every own enumerable key, array, typed array, Map and Set,
 * and the own keys of a function), so a field another lane adds to the simulation is in the record without anyone
 * listing it: there is no list to forget. What the walk cannot see, it refuses by name rather than drop:
 *
 * - a function's closed-over state. A function in the graph is taken as the reader's own (the one at the same
 *   place in its graph), with its own keys written, and is allowed only under a key `fns` names with why it holds
 *   no state of its own (math.ts `rng` keeps its state in `.st`, an own key, for this);
 * - an object of a class the reader's graph has none of (it could not be made);
 * - an object that is not the simulation's own (a module's constant: the world's solids, a place) that the
 *   reader's graph does not reach;
 * - a running routine (a generator: the walkers' `run`). Where it is in its code and its locals are in no key, so
 *   no record holds them. The writer drops one only when told why it will never be resumed (`WriteOpts.drop`: the
 *   step after the record's makes every routine anew), and the reader puts one there that throws if it is.
 *
 * The reader starts from a reference graph (`ref`): the same code's simulation, made the way the reader makes its
 * own (story.ts: begun, and stepped once, which builds what it builds on first use). Against it the record is small:
 * an object of the simulation's own is written into the reference's object at the same place (claimed once), a typed
 * array the same as the reference's is written as "the same", and an object that is not the simulation's own (found
 * in two references made apart) is written as which object of the reference's it is, by its place in the one order
 * both sides walk (`order`), so that it stays that very object. Classes are named the same way, by the first object of
 * theirs in that order: the shipped bundle is minified and its classes have other names.
 *
 * A record holds what this code's graph held, and a reader of other code would go wrong on it however well it read (an
 * array of points a point shorter than the code that steps it walks: the step after it throws). So the record is
 * stamped with its code's layout (`layoutOf` the writer's reference: every object's kind, its keys' names, every
 * array's length and every Map's and Set's size), and `fits` holds the reader's reference to it before anything of
 * the graph is read: a record of other code, or of an older format, is refused by name, never half read.
 *
 * `same` says whether two graphs are one state: the same shape, each object of one paired with one of the other's
 * (or the very same object, where neither owns it), every number the same bits.
 */

/** Why each function key the graph may hold keeps no state of its own (the record keeps the reader's function there). */
export type Fns = Readonly<Record<string, string>>;

const TYPED = [Float32Array, Float64Array, Int32Array, Uint32Array, Int16Array, Uint16Array, Int8Array, Uint8Array, Uint8ClampedArray] as const;
type Typed = InstanceType<(typeof TYPED)[number]>;
const typedKind = (v: object): number => TYPED.findIndex((K) => v instanceof K);

// One byte per value: what it is, and for an object whether the reader writes it into its own object at the same
// place (`OWN`) or makes one (`NEW`).
const UNDEF = 0;
const NULL = 1;
const FALSE = 2;
const TRUE = 3;
const NUM = 4;
const INT = 5;
const STR = 6;
const REF = 7;
const EXT = 8;
const OBJ = 9;
const ARR = 10;
const TYPED_ = 11;
const SAME = 12;
const FN = 13;
const MAP = 14;
const SET = 15;
const DROPPED = 16;
/** No element at this index of an array (a sparse one's hole, which `i in a` tells from an undefined). */
const HOLE = 17;
const NEW = 32;
const MAGIC = 0x4d495342; // 'BSIM'
/** The record's format: 2 added the layout stamp (`layoutOf`). */
const VERSION = 2;
/** The head's words: magic, version, the six counts and sizes, and the layout stamp's two. */
const HEAD_WORDS = 10;

const isObj = (v: unknown): v is object => v !== null && (typeof v === 'object' || typeof v === 'function');
/** Every generator's prototypes lead here. */
const ROUTINE = Object.getPrototypeOf(Object.getPrototypeOf((function* () {})())) as object;
const isRoutine = (v: object) => ROUTINE.isPrototypeOf(v);

/** Every object of `root`'s graph once, in the one order both sides walk: own keys in order, Map and Set entries in order. */
export function order(root: object): object[] {
	const out: object[] = [];
	const seen = new Set<object>();
	const go = (v: unknown) => {
		if (!isObj(v) || seen.has(v)) return;
		seen.add(v);
		out.push(v);
		if (ArrayBuffer.isView(v)) return;
		if (v instanceof Map) for (const [k, x] of v) (go(k), go(x));
		else if (v instanceof Set) for (const x of v) go(x);
		else for (const k of Object.keys(v)) go((v as Record<string, unknown>)[k]);
	};
	go(root);
	return out;
}
/**
 * The layout of `root`'s graph as two 32-bit hashes (16 hex digits): each object in `order`, by what it is and its
 * keys' names (a function's own keys too), an array's length, a typed array's kind and length, a Map's or Set's size.
 * No value but those lengths, and no class's name (the shipped bundle's are minified). Two references made by the
 * same code have the same; code that adds, drops or renames a field, or holds one more point in an array, has another.
 */
export function layoutOf(root: object): string {
	let a = 0x811c9dc5;
	let b = 0x9e3779b9;
	const mix = (x: number) => {
		a = Math.imul(a ^ x, 16777619) >>> 0;
		b = Math.imul(b ^ x, 2246822519) >>> 0;
	};
	for (const o of order(root)) {
		if (ArrayBuffer.isView(o)) (mix(1), mix(typedKind(o)), mix((o as Typed).length));
		else if (Array.isArray(o)) (mix(2), mix(o.length));
		else if (o instanceof Map) (mix(3), mix(o.size));
		else if (o instanceof Set) (mix(4), mix(o.size));
		else {
			mix(typeof o === 'function' ? 5 : 6);
			for (const k of Object.keys(o)) {
				for (let i = 0; i < k.length; i++) mix(k.charCodeAt(i));
				mix(0xfffe);
			}
			mix(0xffff);
		}
	}
	return a.toString(16).padStart(8, '0') + b.toString(16).padStart(8, '0');
}
/** The objects that two or more of `graphs` hold. */
export function sharedOf(graphs: readonly object[]): Set<object> {
	const seen = new Set<object>();
	const out = new Set<object>();
	for (const g of graphs)
		for (const x of order(g)) {
			if (seen.has(x)) out.add(x);
			seen.add(x);
		}
	return out;
}
/** The prototypes of `objs`' class objects, first met first. */
const protosOf = (objs: readonly object[]): object[] => {
	const out: object[] = [];
	for (const o of objs) {
		if (typeof o === 'function' || Array.isArray(o) || ArrayBuffer.isView(o) || o instanceof Map || o instanceof Set) continue;
		const p = Object.getPrototypeOf(o) as object | null;
		if (p && !out.includes(p)) out.push(p);
	}
	return out;
};
const protoName = (p: object | null) => (p ? ((p as { constructor?: { name?: string } }).constructor?.name ?? '?') : 'null');

class Out {
	b = new Uint8Array(1 << 16);
	n = 0;
	byte(x: number) {
		if (this.n === this.b.length) this.grow(1);
		this.b[this.n++] = x;
	}
	uint(x: number) {
		while (x >= 0x80) {
			this.byte((x & 0x7f) | 0x80);
			x = Math.floor(x / 128);
		}
		this.byte(x);
	}
	bytes(x: Uint8Array) {
		this.grow(x.length);
		this.b.set(x, this.n);
		this.n += x.length;
	}
	align(k: number) {
		while (this.n % k) this.byte(0);
	}
	grow(k: number) {
		if (this.n + k <= this.b.length) return;
		const b = new Uint8Array(Math.max(this.b.length * 2, this.n + k));
		b.set(this.b.subarray(0, this.n));
		this.b = b;
	}
	done = () => this.b.slice(0, this.n);
}

export type WriteOpts = {
	/** The reader's reference: the same code's graph, made as the reader makes it. */
	ref: object;
	/**
	 * Other graphs of the same code, each made apart from `ref` and the graph written: an object two of them hold is
	 * not a graph's own (a module's constant). Give one walked as the graph was, and one made as `ref` was, so that
	 * the shared objects of both kinds are known.
	 */
	apart: readonly object[];
	fns: Fns;
	/** Numbers the reader reads before the graph (`head`): what the record is of. */
	head?: readonly number[];
	/** A planted fault (scripts/hero-state-check.ts `--plant omit`): the key at this place is written as the reference has it. */
	omit?: string;
	/**
	 * A planted fault (scripts/hero-state-check.ts `--plant short`): the array at this place (as `omit` names one) a
	 * point shorter, in the graph and in the reference, as code whose array is a point shorter would write it. The
	 * reader's code holds one more point there: `fits` must refuse the record.
	 */
	short?: string;
	/** Why no running routine in the graph is resumed after the record's moment, if that is so: they are dropped then (see the top). */
	drop?: string;
};

/**
 * Why a function under `key` in the graph cannot be in a record, or null when `fns` names it (story.ts `SIM_FNS`).
 * The one home of the rule, for `write` and for scripts/hero-same-page.ts, which walks a simulation early in
 * check:hero, long before the record is made again. (Not a type: a function in a private field, as body.ts `Give`
 * had one, is in no `keyof`, and a method is a function-valued key like any other.)
 */
export function unheldFn(key: string, fns: Fns): string | null {
	return key in fns ? null : `a function under the key "${key}", which the record cannot hold (it keeps the reader's own, and cannot see what that one has closed over): keep its state in own keys, or hand it in each call, or name the key in story.ts \`SIM_FNS\` with why`;
}
/** `w` as a record against `o.ref`; throws naming the place of anything it cannot hold. */
export function write(w: object, o: WriteOpts): Uint8Array {
	if (o.short !== undefined)
		for (const g of [w, o.ref]) {
			const a = o.short
				.split('.')
				.slice(1)
				.reduce<unknown>((x, k) => (isObj(x) ? (x as Record<string, unknown>)[k] : undefined), g);
			if (!Array.isArray(a) || a.length === 0) throw new Error(`state: the planted short array ${o.short} is no array with a point in it`);
			a.pop();
		}
	const stamp = layoutOf(o.ref);
	const refOrder = order(o.ref);
	const shared = sharedOf([w, o.ref, ...o.apart]);
	const extOf = new Map<object, number>();
	refOrder.forEach((x, i) => {
		if (shared.has(x)) extOf.set(x, i);
	});
	const protos = protosOf(refOrder);
	const tags = new Out();
	const nums: number[] = [];
	const payload = new Out();
	const strings = new Map<string, number>();
	const str = (s: string) => {
		let i = strings.get(s);
		if (i === undefined) strings.set(s, (i = strings.size));
		return i;
	};
	const ids = new Map<object, number>();
	const claimed = new Set<object>();
	const path: string[] = ['sim'];
	const where = () => path.join('.');
	const fail = (why: string): never => {
		throw new Error(`state: ${where()}: ${why}`);
	};
	// The reader's object at this place, if it may write into it: the graph's own (not shared), not yet taken, and of
	// the same kind.
	const ownAt = (v: object, r: unknown): object | null => {
		if (!isObj(r) || shared.has(r) || claimed.has(r)) return null;
		if (typeof v === 'function') return typeof r === 'function' ? r : null;
		if (Array.isArray(v)) return Array.isArray(r) ? r : null;
		if (ArrayBuffer.isView(v)) return ArrayBuffer.isView(r) && typedKind(r) === typedKind(v) && (r as Typed).length === (v as Typed).length ? r : null;
		if (v instanceof Map) return r instanceof Map ? r : null;
		if (v instanceof Set) return r instanceof Set ? r : null;
		return Object.getPrototypeOf(r) === Object.getPrototypeOf(v) && !(r instanceof Map || r instanceof Set || Array.isArray(r)) ? r : null;
	};
	const val = (v: unknown, r: unknown): void => {
		if (v === undefined) return tags.byte(UNDEF);
		if (v === null) return tags.byte(NULL);
		if (v === false) return tags.byte(FALSE);
		if (v === true) return tags.byte(TRUE);
		if (typeof v === 'number') {
			if (Number.isInteger(v) && v >= 0 && v < 2 ** 31 && !Object.is(v, -0)) {
				tags.byte(INT);
				return tags.uint(v);
			}
			tags.byte(NUM);
			nums.push(v);
			return;
		}
		if (typeof v === 'string') {
			tags.byte(STR);
			return tags.uint(str(v));
		}
		if (!isObj(v)) return fail(`a ${typeof v} the record cannot hold`);
		const id = ids.get(v);
		if (id !== undefined) {
			tags.byte(REF);
			return tags.uint(id);
		}
		if (shared.has(v)) {
			const at = extOf.get(v);
			if (at === undefined) fail(`${protoName(Object.getPrototypeOf(v))} is not the simulation's own (two simulations share it: a module's), and the reader's reference does not reach it; reach it from the simulation as it begins`);
			tags.byte(EXT);
			return tags.uint(at as number);
		}
		ids.set(v, ids.size);
		if (isRoutine(v)) {
			if (!o.drop) fail('a running routine (a generator): where it is and its locals are in no key, so no record holds it; write the record at a step after which every routine is made anew (story.ts `opening`), and say so in `drop`');
			return tags.byte(DROPPED);
		}
		const own = ownAt(v, r);
		if (own) claimed.add(own);
		const fresh = own ? 0 : NEW;
		if (typeof v === 'function') {
			const key = path[path.length - 1]!;
			const why = unheldFn(key, o.fns);
			if (why) fail(why);
			if (!own) fail(`a function (key "${key}") the reader's reference has none of at this place`);
			tags.byte(FN);
			return keys(v, own);
		}
		if (ArrayBuffer.isView(v)) {
			const k = typedKind(v);
			if (k < 0) fail(`a ${protoName(Object.getPrototypeOf(v))} the record does not know`);
			const t = v as Typed;
			const bytes = new Uint8Array(t.buffer, t.byteOffset, t.byteLength);
			if (own && sameBytes(bytes, own as Typed)) return tags.byte(SAME);
			tags.byte(TYPED_ | fresh);
			tags.byte(k);
			tags.uint(t.length);
			payload.align(8);
			tags.uint(payload.n);
			payload.bytes(bytes);
			return;
		}
		if (Array.isArray(v)) {
			tags.byte(ARR | fresh);
			tags.uint(v.length);
			const ra = own as unknown[] | null;
			for (let i = 0; i < v.length; i++) {
				if (!(i in v)) {
					tags.byte(HOLE);
					continue;
				}
				path.push(String(i));
				val(v[i], ra?.[i]);
				path.pop();
			}
			return;
		}
		if (v instanceof Map || v instanceof Set) {
			const entries = v instanceof Map ? [...v] : [...v].map((x) => [x, undefined] as const);
			const theirs = own ? (own instanceof Map ? [...own] : [...(own as Set<unknown>)].map((x) => [x, undefined] as const)) : [];
			tags.byte((v instanceof Map ? MAP : SET) | fresh);
			tags.uint(entries.length);
			entries.forEach(([k, x], i) => {
				path.push(`<${i}>`);
				val(k, theirs[i]?.[0]);
				if (v instanceof Map) val(x, theirs[i]?.[1]);
				path.pop();
			});
			return;
		}
		tags.byte(OBJ | fresh);
		if (!own) {
			const p = Object.getPrototypeOf(v) as object | null;
			const k = p === Object.prototype || p === null ? -1 : protos.indexOf(p);
			if (k < 0 && p !== Object.prototype && p !== null) fail(`an object of class ${protoName(p)}, which the reader's reference has none of (it could not make one)`);
			tags.uint(p === Object.prototype ? 0 : p === null ? 1 : k + 2);
		}
		keys(v, own);
	};
	const keys = (v: object, own: object | null) => {
		const ks = Object.keys(v);
		tags.uint(ks.length);
		for (const k of ks) {
			tags.uint(str(k));
			path.push(k);
			const theirs = own ? (own as Record<string, unknown>)[k] : undefined;
			const mine = (v as Record<string, unknown>)[k];
			if (o.omit === where()) {
				// (A plant that leaves out what the reference has anyway plants nothing.)
				if (isObj(mine) || Object.is(mine, theirs)) fail(`the planted omission must be a number, string or flag the reference has otherwise (it has ${String(theirs)})`);
				planted = true;
				val(theirs, theirs);
			} else val(mine, theirs);
			path.pop();
		}
	};
	let planted = false;
	val(w, o.ref);
	if (o.omit !== undefined && !planted) throw new Error(`state: the planted omission ${o.omit} is no place in the graph`);
	// The record: a head (magic, version, the counts and offsets), the caller's numbers, the strings, the numbers, the
	// typed arrays' bytes (each on 8), the tags.
	const head = o.head ?? [];
	const s = new Out();
	for (const k of strings.keys()) {
		const b = new TextEncoder().encode(k);
		s.uint(b.length);
		s.bytes(b);
	}
	const top = HEAD_WORDS * 4;
	const headAt = top;
	const numsAt = headAt + head.length * 8;
	const payAt = numsAt + nums.length * 8;
	const strAt = payAt + Math.ceil(payload.n / 8) * 8;
	const tagAt = strAt + s.n;
	const out = new Uint8Array(tagAt + tags.n);
	const dv = new DataView(out.buffer);
	[MAGIC, VERSION, head.length, nums.length, payload.n, strings.size, s.n, tags.n, Number.parseInt(stamp.slice(0, 8), 16), Number.parseInt(stamp.slice(8), 16)].forEach((x, i) => dv.setUint32(i * 4, x, true));
	head.forEach((x, i) => dv.setFloat64(headAt + i * 8, x, true));
	nums.forEach((x, i) => dv.setFloat64(numsAt + i * 8, x, true));
	out.set(payload.done(), payAt);
	out.set(s.done(), strAt);
	out.set(tags.done(), tagAt);
	return out;
}

const sameBytes = (a: Uint8Array, t: Typed) => {
	const b = new Uint8Array(t.buffer, t.byteOffset, t.byteLength);
	if (a.length !== b.length) return false;
	for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
	return true;
};

type Layout = { head: number[]; stamp: string; numsAt: number; nNums: number; payAt: number; strAt: number; nStr: number; tagAt: number; end: number };
function layout(rec: Uint8Array): Layout {
	const dv = new DataView(rec.buffer, rec.byteOffset, rec.byteLength);
	const u = (i: number) => dv.getUint32(i * 4, true);
	if (rec.byteLength < 8 || u(0) !== MAGIC) throw new Error('state: not a record (its first bytes are not BSIM)');
	if (u(1) !== VERSION) throw new Error(`state: a record of version ${u(1)}, this reader reads ${VERSION}`);
	const headAt = HEAD_WORDS * 4;
	if (rec.byteLength < headAt) throw new Error(`state: a record of ${rec.byteLength} bytes, shorter than its head`);
	const nHead = u(2);
	const numsAt = headAt + nHead * 8;
	const payAt = numsAt + u(3) * 8;
	const strAt = payAt + Math.ceil(u(4) / 8) * 8;
	const tagAt = strAt + u(6);
	const end = tagAt + u(7);
	if (end !== rec.byteLength) throw new Error(`state: a record of ${rec.byteLength} bytes whose head says ${end}`);
	const stamp = u(8).toString(16).padStart(8, '0') + u(9).toString(16).padStart(8, '0');
	return { head: Array.from({ length: nHead }, (_, i) => dv.getFloat64(headAt + i * 8, true)), stamp, numsAt, nNums: u(3), payAt, strAt, nStr: u(5), tagAt, end };
}

/** The numbers the record was written with (`WriteOpts.head`), read before anything else. */
export const headOf = (rec: Uint8Array): number[] => layout(rec).head;

/**
 * Why the record cannot be read into `ref`, or null when it can: not a record, of another format, or of code whose
 * layout is not `ref`'s (its stamp, `layoutOf` the writer's reference). Reads nothing of the graph, and never throws.
 */
export function fits(rec: Uint8Array, ref: object): string | null {
	let L: Layout;
	try {
		L = layout(rec);
	} catch (e) {
		return e instanceof Error ? e.message : String(e);
	}
	const mine = layoutOf(ref);
	return L.stamp === mine ? null : `state: a record of other code (its layout ${L.stamp}, this code's ${mine}): a field added, dropped or renamed, or an array of another length, since it was written`;
}

/**
 * Makes `ref` the graph the record holds, in place (`ref` must be made as the writer's was); throws, before reading any
 * of it, where it does not `fits` (`fitted`: the caller has just asked `fits` of this `ref`, and it walks no graph again).
 */
export function read(rec: Uint8Array, ref: object, fitted = false): void {
	const why = fitted ? null : fits(rec, ref);
	if (why) throw new Error(why);
	const L = layout(rec);
	const dv = new DataView(rec.buffer, rec.byteOffset, rec.byteLength);
	const refOrder = order(ref);
	const protos = protosOf(refOrder);
	const strings: string[] = [];
	const dec = new TextDecoder();
	let p = L.strAt;
	const uintAt = () => {
		let x = 0;
		let m = 1;
		for (;;) {
			const b = rec[p++]!;
			x += (b & 0x7f) * m;
			if (b < 0x80) return x;
			m *= 128;
		}
	};
	for (let i = 0; i < L.nStr; i++) {
		const n = uintAt();
		strings.push(dec.decode(rec.subarray(p, p + n)));
		p += n;
	}
	p = L.tagAt;
	let num = 0;
	const ids: object[] = [];
	const fail = (why: string): never => {
		throw new Error(`state: the record does not fit this graph: ${why}`);
	};
	const val = (r: unknown): unknown => {
		const tag = rec[p++]!;
		const fresh = (tag & NEW) !== 0;
		switch (tag & ~NEW) {
			case UNDEF:
				return undefined;
			case NULL:
				return null;
			case FALSE:
				return false;
			case TRUE:
				return true;
			case INT:
				return uintAt();
			case NUM:
				return dv.getFloat64(L.numsAt + 8 * num++, true);
			case STR:
				return strings[uintAt()];
			case REF:
				return ids[uintAt()];
			case EXT:
				return refOrder[uintAt()] ?? fail('a shared object past the end of the reference');
			case DROPPED: {
				const g = (function* () {
					throw new Error('state: a routine the record dropped was resumed (WriteOpts.drop said none would be)');
				})();
				ids.push(g);
				return g;
			}
			case SAME:
				if (!ArrayBuffer.isView(r)) fail('"the same" where the reference has no typed array');
				ids.push(r as object);
				return r;
			case TYPED_: {
				const K = TYPED[rec[p++]!] ?? fail('an unknown typed array');
				const n = uintAt();
				const at = L.payAt + uintAt();
				// (A copy, on 8 as the writer laid it: the record may go and the typed array stays.)
				const src = new K(rec.slice(at, at + n * K.BYTES_PER_ELEMENT).buffer);
				const t = fresh ? src : (r as Typed);
				if (!fresh) {
					if (!(t instanceof K) || t.length !== n) fail('a typed array the reference has another of');
					(t as Float64Array).set(src as Float64Array);
				}
				ids.push(t);
				return t;
			}
			case ARR: {
				const a = (fresh ? [] : r) as unknown[];
				if (!Array.isArray(a)) fail('an array the reference has none of');
				ids.push(a);
				const n = uintAt();
				const old = a.slice(0, n);
				a.length = n;
				for (let i = 0; i < n; i++) {
					if (rec[p] === HOLE) {
						p++;
						delete a[i];
					} else a[i] = val(old[i]);
				}
				return a;
			}
			case MAP:
			case SET: {
				const isMap = (tag & ~NEW) === MAP;
				const m = (fresh ? (isMap ? new Map() : new Set()) : r) as Map<unknown, unknown> | Set<unknown>;
				if (isMap ? !(m instanceof Map) : !(m instanceof Set)) fail('a Map or Set the reference has none of');
				ids.push(m);
				const old: (readonly [unknown, unknown])[] = m instanceof Map ? [...m] : [...m].map((x) => [x, undefined] as const);
				m.clear();
				const n = uintAt();
				for (let i = 0; i < n; i++) {
					const k = val(old[i]?.[0]);
					if (m instanceof Map) m.set(k, val(old[i]?.[1]));
					else m.add(k);
				}
				return m;
			}
			case FN: {
				if (typeof r !== 'function') fail('a function the reference has none of');
				ids.push(r as object);
				keysInto(r as object, true);
				return r;
			}
			case OBJ: {
				let o: object;
				if (fresh) {
					const at = uintAt();
					o = Object.create(at === 0 ? Object.prototype : at === 1 ? null : (protos[at - 2] ?? fail('a class the reference has none of'))) as object;
				} else o = isObj(r) ? r : fail('an object the reference has none of');
				ids.push(o);
				keysInto(o, !fresh);
				return o;
			}
		}
		return fail(`an unknown tag ${tag}`);
	};
	/**
	 * The record's keys of one object, read into it. An object of the reference (`inPlace`) must have no key the
	 * record lacks: one it has is a field the code that made the record did not have (the record is stale, made by
	 * other code), and is refused by name rather than read around (the simulation would then run on a field the
	 * record never set).
	 */
	const keysInto = (o: object, inPlace: boolean) => {
		const t = o as Record<string, unknown>;
		const n = uintAt();
		const written = new Set<string>();
		for (let i = 0; i < n; i++) {
			const k = strings[uintAt()]!;
			written.add(k);
			t[k] = val(t[k]);
		}
		if (inPlace) for (const k of Object.keys(t)) if (!written.has(k)) fail(`the field "${k}" (of a ${protoName(Object.getPrototypeOf(t) as object | null)}) is in none of the record: it was made by other code (\`bun scripts/site-ship.ts --pictures-only\`)`);
	};
	val(ref);
	if (p !== L.end) fail(`${L.end - p} bytes left over`);
}

/**
 * Where two graphs differ, or null: the same shape, each object of `a`'s paired with one of `b`'s (or the very same
 * object, where neither graph owns it), and every number the same bits. `owned(x)`: whether `x` is a graph's own
 * (a module's constant is not, and must be the same object on both sides). Two running routines are taken as the
 * same: where they are is in no key (see the top); the frames that follow show it.
 */
export function same(a: unknown, b: unknown, owned: (x: object) => boolean): string | null {
	const pair = new Map<object, object>();
	const back = new Map<object, object>();
	const path: string[] = ['sim'];
	const bits = new Float64Array(2);
	const u = new Uint32Array(bits.buffer);
	const go = (x: unknown, y: unknown): string | null => {
		if (typeof x === 'number' && typeof y === 'number') {
			bits[0] = x;
			bits[1] = y;
			return u[0] === u[2] && u[1] === u[3] ? null : `${x} against ${y}`;
		}
		if (!isObj(x) || !isObj(y)) return x === y ? null : `${String(x)} against ${String(y)}`;
		if (isRoutine(x) && isRoutine(y)) return null;
		const ox = owned(x);
		if (ox !== owned(y)) return 'one side\'s own object where the other has a shared one';
		if (!ox) return x === y ? null : 'two different shared objects';
		if (pair.has(x) || back.has(y)) return pair.get(x) === y ? null : 'objects paired otherwise elsewhere';
		pair.set(x, y);
		back.set(y, x);
		if (Object.getPrototypeOf(x) !== Object.getPrototypeOf(y)) return `a ${protoName(Object.getPrototypeOf(x))} against a ${protoName(Object.getPrototypeOf(y))}`;
		if (ArrayBuffer.isView(x)) {
			const tx = x as Typed;
			return sameBytes(new Uint8Array(tx.buffer, tx.byteOffset, tx.byteLength), y as Typed) ? null : 'typed arrays of other bytes';
		}
		if (x instanceof Map || x instanceof Set) {
			const ex = [...(x as Map<unknown, unknown>)];
			const ey = [...(y as Map<unknown, unknown>)];
			if (ex.length !== ey.length) return `${ex.length} entries against ${ey.length}`;
			for (let i = 0; i < ex.length; i++) {
				path.push(`<${i}>`);
				const d = x instanceof Map ? (go(ex[i]![0], ey[i]![0]) ?? go(ex[i]![1], ey[i]![1])) : go(ex[i], ey[i]);
				if (d) return d;
				path.pop();
			}
			return null;
		}
		const kx = Object.keys(x);
		const ky = Object.keys(y);
		if (kx.join() !== ky.join()) return `keys ${kx.join(',')} against ${ky.join(',')}`;
		for (const k of kx) {
			path.push(k);
			const d = go((x as Record<string, unknown>)[k], (y as Record<string, unknown>)[k]);
			if (d) return d;
			path.pop();
		}
		return null;
	};
	const d = go(a, b);
	return d && `${path.join('.')}: ${d}`;
}

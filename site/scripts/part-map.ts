/**
 * Which parts of a rehearsal a change reaches: hero-collide-check.ts and hero-reach-check.ts `--only changed`.
 *
 * The map. A whole `--ratchet` that passes records, per part, the statement lines it ran. Each part's process is run
 * with this file preloaded (`bun --preload scripts/part-map.ts`, `PART_PROBE` naming where its lines go): a Bun plugin
 * puts a probe (`__pcovK[line]=1;`) at the start of every statement line of every source file it loads, on that line,
 * so no line moves. A statement line is one that starts a statement inside a block (a function's, a method's, an
 * if's, a case's...): not the top level (it runs in every part), not a class body, an object literal, a type or a line
 * that goes on from the one before. A file whose probes would change what it does (it and its probed self, transpiled
 * by Bun.Transpiler, differ by anything but the probes) is left as it is and marked so: a change to it reaches every
 * part. (Bun's own `bun test --coverage` will not do: inside a class method it counts every line of the method as run
 * once the method runs, so it cannot tell one act of the robot's from another.)
 *
 * The map is scripts/hero-<check>-map.json, next to the check's baseline and not in git (a measurement of this
 * checkout). It is keyed by what it was measured on: the contents of every file the parts loaded, each a git blob
 * written to the object store when the map is, so that it can be diffed against later.
 *
 * `--only changed` diffs each of those files as it is now against its contents in the map: the change since the map's
 * tree (the working diff, when the map was measured at HEAD's tree; and the commits since, when it was not). The map
 * cannot go stale against a later tree: the diff is always from the tree it was measured on, where a whole ratchet
 * passed. Each hunk of the diff:
 *
 *   - comment or type only (the file transpiled the same with the hunk as without it): reaches none
 *   - starting on a statement line, nothing in it opening to the left of that line: reaches the parts that ran a
 *     statement line in it (an edit to a line no part ran reaches none)
 *   - else (an insertion, an edit to a line that goes on from another, a block closed or opened): the parts that
 *     entered what encloses it, by indentation. A block (`if (...) {`, `} else {`, a method, a case) was entered if
 *     its first statement line ran; a statement line around it (an object literal's, a call's) if that line ran;
 *     walked out further otherwise. Out of every block (the top level, a class body): every part.
 *
 * Every part runs instead when: there is no map, it is of another version or for other arguments; a file's contents
 * as measured are gone from git's store; or the check itself or this file changed (`self`: what runs in the parent,
 * not the parts). A part not in the map (new since) runs. A file no part loaded reaches none (the parts load one
 * module graph, so a change that brings a new file in changes a file they load).
 *
 * A whole run probes every part (the probes cost a part about 3% more CPU). Nothing the parts load may change while
 * it runs (every file hashed at the start and the end), or the map is not written. Before it is written, its controls
 * (`CONTROLS`: an edit planted in memory, never on disk) must select what they name, or the run fails.
 *
 *   bun scripts/part-map.ts collide|reach [--plant <control>]
 *                                          what `--only changed` would run now, and why (--plant: with that control's
 *                                          edit made in memory)
 *   bun scripts/part-map.ts probe <file>[:from-to]...
 *                                          each file's statement lines, or why it cannot be probed; those lines as probed
 */
import { existsSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from 'node:fs';
import { availableParallelism, tmpdir } from 'node:os';
import { join, relative } from 'node:path';
import { createInterface } from 'node:readline';

const SITE = new URL('..', import.meta.url).pathname.replace(/\/$/, '');
const HERE = import.meta.path;
const VERSION = 2;

/** Lines that ran, as `[from, to, from, to, ...]`: every statement line of the file from `from` to `to` ran. */
type Ran = number[];
/** A file as the map has it: its blob, its statement lines, or (`whole`) not probed, any change to it reaching every part. */
type MapFile = { blob: string; lines: number[]; whole?: true };
export type PartMap = {
	version: number;
	/** What the parts were run with beyond the part (a seed): a map for other arguments is not used. */
	args: string;
	/** When, and HEAD then (for the log: the files' contents are the key). */
	measured: string;
	head: string;
	/** The check and this file, as measured: site-relative path to git blob. */
	self: Record<string, string>;
	/** Every file the parts loaded. */
	files: Record<string, MapFile>;
	/** The lines each part ran, shared between parts. */
	sets: Ran[];
	/** Each part's lines per file, an index into `sets`. */
	parts: Record<string, Record<string, number>>;
};
/** What a probed part's process writes at its exit: per file, its statement lines and those that ran, or `whole`. */
type Probed = Record<string, { lines: number[]; ran: number[]; whole?: string }>;

// ---- reading TypeScript by its lines ----

/** Each line: whether it starts in code (not in a template or a comment), or in a template; its code with strings and comments taken out; its indentation. */
type Lexed = { inCode: boolean[]; inTemplate: boolean[]; code: string[]; indent: number[] };
const KEYWORDS_BEFORE_REGEX = new Set(['return', 'typeof', 'case', 'do', 'else', 'in', 'of', 'new', 'delete', 'void', 'throw', 'yield', 'await', 'instanceof']);
function lex(src: string): Lexed {
	const lines = src.split('\n');
	const out: Lexed = { inCode: [], inTemplate: [], code: [], indent: [] };
	// 0 code, 2 block comment, 3 '', 4 "", 5 template, 6 regex, 7 regex class
	let st = 0;
	const tpl: number[] = [];
	let tail = '';
	const regexHere = (line: string) => {
		const t = (tail + line).trimEnd();
		const c = t.at(-1) ?? '';
		if (c === '' || /[(,=:[!&|?{};+\-*%<>~^]/.test(c)) return true;
		const w = /[\w$]+$/.exec(t);
		return w !== null && KEYWORDS_BEFORE_REGEX.has(w[0]);
	};
	for (const line of lines) {
		out.inCode.push(st === 0);
		out.inTemplate.push(st === 5);
		out.indent.push(/^\s*/.exec(line)![0].length);
		let s = '';
		for (let i = 0; i < line.length; i++) {
			const ch = line[i] as string;
			const nx = line[i + 1];
			if (st === 0) {
				if (ch === '/' && nx === '/') break;
				if (ch === '/' && nx === '*') {
					st = 2;
					i++;
				} else if (ch === "'" || ch === '"' || ch === '`') {
					st = ch === "'" ? 3 : ch === '"' ? 4 : 5;
					s += '0';
				} else if (ch === '/' && regexHere(s)) {
					st = 6;
					s += '0';
				} else if (ch === '}' && tpl.length && tpl[tpl.length - 1] === 0) {
					tpl.pop();
					st = 5;
				} else {
					if (tpl.length && ch === '{') tpl[tpl.length - 1]!++;
					if (tpl.length && ch === '}') tpl[tpl.length - 1]!--;
					s += ch;
				}
			} else if (st === 2) {
				if (ch === '*' && nx === '/') {
					st = 0;
					i++;
				}
			} else if (st === 3 || st === 4) {
				if (ch === '\\') i++;
				else if (ch === (st === 3 ? "'" : '"')) st = 0;
			} else if (st === 5) {
				if (ch === '\\') i++;
				else if (ch === '`') st = 0;
				else if (ch === '$' && nx === '{') {
					tpl.push(0);
					st = 0;
					i++;
				}
			} else if (st === 6) {
				if (ch === '\\') i++;
				else if (ch === '[') st = 7;
				else if (ch === '/') {
					st = 0;
					while (/[a-z]/i.test(line[i + 1] ?? '')) i++;
				}
			} else if (st === 7) {
				if (ch === '\\') i++;
				else if (ch === ']') st = 6;
			}
		}
		// (Strings and regular expressions end with their line.)
		if (st === 3 || st === 4 || st === 6 || st === 7) st = 0;
		out.code.push(s.trim());
		if (s.trim()) tail = s.trim().slice(-40);
	}
	return out;
}
const isCodeLine = (lx: Lexed, i: number) => lx.inCode[i] === true && (lx.code[i] as string) !== '';
/** Whether a line (its code) opens a block of statements: a function's, a method's, a control statement's, a case's. */
function opensBlock(t: string): boolean {
	if (/^(case\b.*|default)\s*:\s*\{?$/.test(t)) return true;
	if (!t.endsWith('{') || /^switch\b/.test(t) || /^(export\s+)?(default\s+)?(abstract\s+)?class\b/.test(t)) return false;
	return /(^|[^\w$.])(else|try|finally|do|static|catch)\s*\{$/.test(t) || /=>\s*\{$/.test(t) || /\)\s*(:\s*[^=]+?)?\{$/.test(t);
}
/** The line (0-based) whose block or expression encloses line `i`: the first code line before it indented less than `lvl`. */
function opener(lx: Lexed, i: number, lvl: number): number {
	for (let j = i - 1; j >= 0; j--) if (isCodeLine(lx, j) && (lx.indent[j] as number) < lvl) return j;
	return -1;
}
/** The statement lines of a file, 1-based: a code line inside a block that starts a statement. */
function statementLines(lx: Lexed): number[] {
	const out: number[] = [];
	let prev = '';
	for (let i = 0; i < lx.code.length; i++) {
		const t = lx.code[i] as string;
		if (!t) continue;
		const last = prev.at(-1) ?? '';
		const startsOne = lx.inCode[i] && (lx.indent[i] as number) > 0 && !/^[})\].,?:&|+\-*/%=<>]/.test(t) && !/^(case\b|default\s*:|else\b|catch\b|finally\b)/.test(t);
		const after = last === ';' || last === '}' || (last === '{' && opensBlock(prev)) || (last === ':' && opensBlock(prev));
		if (startsOne && after) {
			const o = opener(lx, i, lx.indent[i] as number);
			if (o >= 0 && opensBlock(lx.code[o] as string)) out.push(i + 1);
		}
		prev = t;
	}
	return out;
}

const transpiler = new Bun.Transpiler({ loader: 'ts' });
const js = (text: string): string | null => {
	try {
		return transpiler.transformSync(text);
	} catch {
		return null;
	}
};
// Bun.Transpiler folds round integers like 1000/10000 into scientific notation (1e3/1e4).
const PROBE = /^[ \t]*__pcov\d+\[\d+(?:e\d+)?\] = 1;\n/gm;
/** `src` with a probe at each statement line, or why it cannot be probed. */
function probe(src: string, k: number): { code: string; lines: number[] } | { why: string } {
	const lines = statementLines(lex(src));
	const text = src.split('\n');
	for (const n of lines) {
		const l = text[n - 1] as string;
		const ind = /^\s*/.exec(l)![0];
		text[n - 1] = `${ind}__pcov${k}[${n}]=1;${l.slice(ind.length)}`;
	}
	const code = text.join('\n');
	const a = js(src);
	if (a === null) return { why: 'it does not transpile' };
	let b: string;
	try {
		b = transpiler.transformSync(code);
	} catch (e) {
		const m = (e as { errors?: { message?: string; position?: { line?: number } }[] }).errors?.[0];
		return { why: `probed, it does not transpile: ${m?.message ?? String(e)} at line ${m?.position?.line ?? '?'}` };
	}
	if (b.replace(PROBE, '') !== a) return { why: 'probed, it transpiles to something else' };
	return { code, lines };
}

// ---- the probes, in a part's process ----

type ProbeFile = { rel: string; lines: number[]; ran: Uint8Array | null; base: Uint8Array | null; why?: string };
type ProbeState = { files: ProbeFile[] };
const probeGlobal = globalThis as unknown as { __partMapProbe?: ProbeState };

function writeProbed(files: ProbeFile[], to: string) {
	const out: Probed = {};
	for (const f of files) out[f.rel] = f.ran ? { lines: f.lines, ran: f.lines.filter((n) => f.ran?.[n]) } : { lines: [], ran: [], whole: f.why };
	writeFileSync(to, JSON.stringify(out));
}

if (process.env.PART_PROBE) {
	const to = process.env.PART_PROBE;
	const skip = new Set([HERE, process.argv[1]]);
	const files: ProbeFile[] = [];
	probeGlobal.__partMapProbe = { files };
	const g = globalThis as unknown as Record<string, Uint8Array>;
	const esc = SITE.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
	Bun.plugin({
		name: 'part-probe',
		setup(build) {
			build.onLoad({ filter: new RegExp(`^${esc}/(client|scripts)/.*\\.ts$`) }, ({ path }) => {
				const src = readFileSync(path, 'utf8');
				if (skip.has(path)) return { contents: src, loader: 'ts' };
				const k = files.length;
				const p = probe(src, k);
				if ('why' in p) {
					files.push({ rel: relative(SITE, path), lines: [], ran: null, base: null, why: p.why });
					return { contents: src, loader: 'ts' };
				}
				const ran = new Uint8Array(src.split('\n').length + 2);
				g[`__pcov${k}`] = ran;
				files.push({ rel: relative(SITE, path), lines: p.lines, ran, base: null });
				return { contents: p.code, loader: 'ts' };
			});
		},
	});
	if (to !== 'worker') process.on('exit', () => writeProbed(files, to));
}

/** Snapshot module-load coverage once so each task in a persistent worker starts from the exact same baseline. */
function captureProbeBase() {
	const st = probeGlobal.__partMapProbe;
	if (!st) return;
	for (const f of st.files) if (f.ran && !f.base) f.base = f.ran.slice();
}
function resetProbe() {
	const st = probeGlobal.__partMapProbe;
	if (!st) return;
	for (const f of st.files) if (f.ran && f.base) f.ran.set(f.base);
}
function flushProbe(to: string) {
	const st = probeGlobal.__partMapProbe;
	if (!st) return;
	writeProbed(st.files, to);
}

// ---- the map ----

/** A part's name is one of `o`: the name, or its first words. */
const named = (name: string, o: string) => name === o || name.startsWith(`${o} `);
const git = (args: string[], stdin?: string, ok: number[] = [0]): string => {
	const r = Bun.spawnSync(['git', ...args], { cwd: SITE, stdin: stdin === undefined ? 'ignore' : Buffer.from(stdin), stdout: 'pipe', stderr: 'pipe' });
	if (!ok.includes(r.exitCode ?? -1)) throw new Error(`git ${args.join(' ')}: ${r.stderr.toString().trim()}`);
	return r.stdout.toString();
};
/** Each file's git blob as it is on disk now (`write`: into the object store); a file not there is left out. */
const blobs = (files: string[], write: boolean): Map<string, string> => {
	const here = files.filter((f) => existsSync(join(SITE, f)));
	if (!here.length) return new Map();
	const out = git(['hash-object', ...(write ? ['-w'] : []), '--stdin-paths'], `${here.map((f) => join(SITE, f)).join('\n')}\n`).trim().split('\n');
	return new Map(here.map((f, i) => [f, out[i] as string]));
};
/**
 * Whether the site is in a git work tree that tracks it: the map needs one (its blobs, the diff). A copy of the site
 * with no `.git` (commit-check's and hero-ab's archives) has none, and neither does one inside another checkout's
 * ignored folder; there nothing is recorded and `--only changed` runs every part.
 */
const workTree = (): boolean => Bun.spawnSync(['git', 'ls-files', '--error-unmatch', relative(SITE, HERE)], { cwd: SITE, stdout: 'ignore', stderr: 'ignore' }).exitCode === 0;
const blobText = (blob: string): string => git(['cat-file', 'blob', blob]);
const hasBlob = (blob: string): boolean => Bun.spawnSync(['git', 'cat-file', '-e', `${blob}^{blob}`], { cwd: SITE, stdout: 'ignore', stderr: 'ignore' }).exitCode === 0;

/** `ran` (statement lines that ran) over `lines` (sorted) as runs. */
function encode(lines: number[], ran: Set<number>): Ran {
	const out: Ran = [];
	let open = -1;
	for (let i = 0; i <= lines.length; i++) {
		const n = lines[i];
		if (n !== undefined && ran.has(n)) {
			if (open < 0) open = n;
		} else if (open >= 0) {
			out.push(open, lines[i - 1] as number);
			open = -1;
		}
	}
	return out;
}
const inRan = (r: Ran, n: number): boolean => {
	for (let i = 0; i < r.length; i += 2) if (n >= (r[i] as number) && n <= (r[i + 1] as number)) return true;
	return false;
};

/** A hunk of a diff: old lines `a` to `a + b - 1` (an insertion after `a` when `b` is 0), new lines `c` to `c + d - 1`. */
type Hunk = { a: number; b: number; c: number; d: number; plus: string[] };
function hunksOf(oldText: string, newText: string): Hunk[] {
	const dir = mkdtempSync(join(tmpdir(), 'part-map-diff-'));
	try {
		writeFileSync(join(dir, 'a'), oldText);
		writeFileSync(join(dir, 'b'), newText);
		const out = git(['diff', '--no-index', '--no-ext-diff', '--no-color', '-U0', join(dir, 'a'), join(dir, 'b')], undefined, [0, 1]);
		const hunks: Hunk[] = [];
		for (const l of out.split('\n')) {
			const m = /^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@/.exec(l);
			if (m) hunks.push({ a: +m[1]!, b: m[2] === undefined ? 1 : +m[2], c: +m[3]!, d: m[4] === undefined ? 1 : +m[4], plus: [] });
			else if (hunks.length && l.startsWith('+')) hunks.at(-1)!.plus.push(l.slice(1));
		}
		return hunks;
	} finally {
		rmSync(dir, { recursive: true, force: true });
	}
}
/** `old` (as lines) with `h` alone applied. */
const applied = (old: string[], h: Hunk) => [...old.slice(0, h.b ? h.a - 1 : h.a), ...h.plus, ...old.slice(h.b ? h.a - 1 + h.b : h.a)].join('\n');

/**
 * The statement lines (1-based) that witness hunk `h` of a file as measured (`lx` it lexed, `stmt` its statement
 * lines): a part that ran none of them is not reached. `'top'`: out of every block, every part.
 */
function witnesses(lx: Lexed, stmt: Set<number>, h: Hunk): number[] | 'top' {
	const direct = [...stmt].filter((n) => n >= h.a && n < h.a + h.b);
	let first = -1;
	for (let i = h.a - 1; h.b && i < h.a - 1 + h.b; i++) if (isCodeLine(lx, i)) {
		first = i;
		break;
	}
	const plus = lex(h.plus.join('\n'));
	const plusIn = plus.code.map((t, i) => (t && plus.inCode[i] ? (plus.indent[i] as number) : Infinity));
	const oldIn = first >= 0 ? (lx.indent[first] as number) : Infinity;
	const ind = Math.min(oldIn, ...plusIn);
	// (In a template that goes over lines: the statement it is in is not told by indentation.)
	const quoted = h.b ? lx.inTemplate.slice(h.a - 1, h.a - 1 + h.b).some((t) => t) : lx.inTemplate[h.a] === true;
	if (quoted || ind === Infinity) return 'top';
	if (first >= 0 && stmt.has(first + 1) && ind >= oldIn) return direct;
	// What encloses it, walked out while that tells nothing.
	let at = h.b ? h.a - 1 : h.a;
	let lvl = ind;
	for (;;) {
		const o = opener(lx, at, lvl);
		if (o < 0) return 'top';
		if (opensBlock(lx.code[o] as string)) {
			// (Its block was entered if its first statement line ran: the first after it, before the block ends.)
			const own = lx.indent[o] as number;
			for (let j = o + 1; j < lx.code.length; j++) {
				if (isCodeLine(lx, j) && (lx.indent[j] as number) <= own) break;
				if (stmt.has(j + 1)) return [...direct, j + 1];
			}
		}
		if (stmt.has(o + 1)) return [...direct, o + 1];
		if ((lx.indent[o] as number) === 0) return 'top';
		at = o;
		lvl = lx.indent[o] as number;
	}
}
/** The function or method a line is in, and the case of a switch, for the log. */
function where(lx: Lexed, n: number): string {
	let lvl = lx.indent[n - 1] ?? 0;
	const said: string[] = [];
	let named_ = false;
	for (let i = n - 2; i >= 0 && lvl > 0; i--) {
		if (!isCodeLine(lx, i) || (lx.indent[i] as number) >= lvl) continue;
		lvl = lx.indent[i] as number;
		const l = lx.code[i] as string;
		const c = /^case (0|[\w.]+)\s*:/.exec(l);
		if (c && !said.length) said.push('a case');
		const f = /^(?:export\s+)?(?:default\s+)?(?:async\s+)?function\*?\s+([\w$]+)/.exec(l) ?? /^(?:(?:private|public|protected|static|readonly|async|override|get|set)\s+)*(?!if\b|for\b|while\b|switch\b|catch\b|return\b)([\w$]+)\s*(?:<[^>]*>)?\(.*\)\s*(?::\s*[^{]+)?\{$/.exec(l) ?? /^(?:export\s+)?(?:const|let)\s+([\w$]+)\s*=/.exec(l) ?? /^(?:export\s+)?(?:abstract\s+)?class\s+([\w$]+)/.exec(l);
		if (f && !named_) {
			said.push(f[1] as string);
			named_ = true;
		}
	}
	return said.reverse().join(', ');
}

/** What `--only changed` runs: the parts (null: every part), and what to say about it. */
export type Changed = { run: Set<string> | null; told: string[] };

export const readMap = (path: string): PartMap | null => (existsSync(path) ? (JSON.parse(readFileSync(path, 'utf8')) as PartMap) : null);
const short = (path: string) => relative(SITE, path);
const selfOf = (check: string) => [relative(SITE, check), relative(SITE, HERE)];

/**
 * The parts of `names` the change since `map` reaches (`check`: the check script's path; `args` as `PartMap.args`;
 * `edits`: files' contents in place of what is on disk, for the controls).
 */
export function changedParts(map: PartMap | null, mapPath: string, check: string, names: string[], args: string, edits = new Map<string, string>()): Changed {
	const every = (why: string): Changed => ({ run: null, told: [`changed: ${why}: every part`] });
	if (!workTree()) return every('no git work tree to diff against the map');
	if (!map) return every(`no map at ${short(mapPath)} (a whole --ratchet that passes writes one)`);
	if (map.version !== VERSION) return every(`${short(mapPath)} is of version ${map.version}, not ${VERSION}`);
	if (map.args !== args) return every(`${short(mapPath)} was measured with ${map.args || 'no arguments'}, not ${args || 'none'}`);
	const self = selfOf(check);
	const nowSelf = blobs(self, false);
	const moved = self.filter((f) => nowSelf.get(f) !== map.self[f]);
	if (moved.length) return every(`${moved.join(', ')} changed since the map`);
	const files = Object.keys(map.files);
	const now = blobs(files, false);
	const changed = files.filter((f) => edits.has(f) || now.get(f) !== map.files[f]!.blob);
	const gone = changed.filter((f) => !hasBlob(map.files[f]!.blob));
	if (gone.length) return every(`the map's copies of ${gone.join(', ')} are gone from git's store`);
	const told = [`changed: since the map (measured ${map.measured.slice(0, 16).replace('T', ' ')} at ${map.head.slice(0, 10)})${changed.length ? `: ${changed.join(', ')}` : ': nothing'}`];
	const run = new Set<string>();
	for (const f of changed) {
		const mf = map.files[f] as MapFile;
		const was = blobText(mf.blob);
		const is = edits.get(f) ?? (existsSync(join(SITE, f)) ? readFileSync(join(SITE, f), 'utf8') : '');
		const hs = hunksOf(was, is);
		const old = was.split('\n');
		const lx = lex(was);
		const stmt = new Set(mf.lines);
		const base = js(was);
		for (const h of hs) {
			const at = `${f} ${h.b ? `${h.a}${h.b > 1 ? `-${h.a + h.b - 1}` : ''}` : `after ${h.a}`}`;
			if (base !== null && js(applied(old, h)) === base) {
				told.push(`  ${at}: comment or type only`);
				continue;
			}
			const w = mf.whole ? 'top' : witnesses(lx, stmt, h);
			const hit = names.filter((p) => {
				const s = map.parts[p]?.[f];
				return s !== undefined && (w === 'top' || w.some((n) => inRan(map.sets[s] as Ran, n)));
			});
			for (const p of hit) run.add(p);
			const fn = where(lx, h.b ? h.a : h.a + 1);
			told.push(`  ${at}${fn ? ` (${fn})` : ''}${mf.whole ? ', a file not probed' : w === 'top' ? ', out of every block' : ''}: ${hit.length ? `${hit.length} part(s) ran it` : 'no part ran it'}`);
		}
	}
	const fresh = names.filter((p) => !map.parts[p]);
	for (const p of fresh) run.add(p);
	if (fresh.length) told.push(`  new since the map: ${fresh.join(', ')}`);
	const list = names.filter((p) => run.has(p));
	told.push(`changed: ${list.length} of ${names.length} parts${list.length ? `: ${list.join(', ')}` : ''}`);
	return { run, told };
}

/** A planted edit: `file`'s first statement line after the line matching `anchor`, with a statement added to it. */
export type Control = { name: string; file: string; anchor: RegExp; must?: string; mustNot?: string };
/** The controls of each check: an edit to the fox's trunk on the ground must reach every lying fox; one to an act of the robot's alone must reach its part and none of the fox's routes (collide), nor a scene (reach). */
export const CONTROLS: Record<'collide' | 'reach', Control[]> = {
	collide: [
		{ name: 'fitBody', file: 'client/lib/hero/behave.ts', anchor: /^\s*private fitBody\(/, must: 'fox lie at' },
		{ name: 'gaugeTap', file: 'client/lib/hero/behave.ts', anchor: /^\s*case 'gaugeTap': \{/, must: 'robot gaugeTap', mustNot: 'fox routes' },
	],
	reach: [{ name: 'gaugeTap', file: 'client/lib/hero/behave.ts', anchor: /^\s*case 'gaugeTap': \{/, must: 'robot gaugeTap', mustNot: 'scene pet' }],
};
function planted(c: Control): string {
	const lines = readFileSync(join(SITE, c.file), 'utf8').split('\n');
	const a = lines.findIndex((l) => c.anchor.test(l));
	if (a < 0) throw new Error(`part-map control ${c.name}: no line in ${c.file} matches ${c.anchor} (update the control)`);
	const lx = lex(lines.join('\n'));
	const i = lines.findIndex((_, j) => j > a && isCodeLine(lx, j));
	lines[i] = `${lines[i]} globalThis.__partMapPlant = 1;`;
	return lines.join('\n');
}
function controls(map: PartMap, mapPath: string, check: string, names: string[], args: string, cs: Control[]): { ok: boolean; told: string[] } {
	const told: string[] = [];
	let ok = true;
	for (const c of cs) {
		const { run } = changedParts(map, mapPath, check, names, args, new Map([[c.file, planted(c)]]));
		const must = c.must ? names.filter((p) => named(p, c.must as string)) : [];
		const mustNot = c.mustNot ? names.filter((p) => named(p, c.mustNot as string)) : [];
		const missed = run ? must.filter((p) => !run.has(p)) : [];
		const wrong = run ? mustNot.filter((p) => run.has(p)) : mustNot;
		const bad = !run
			? 'it selected every part (the map unused)'
			: (c.must && !must.length) || (c.mustNot && !mustNot.length)
				? `no part named ${!must.length ? c.must : c.mustNot}`
				: missed.length
					? `it missed ${missed.join(', ')}`
					: wrong.length
						? `it selected ${wrong.join(', ')}`
						: '';
		if (bad) ok = false;
		told.push(`map control ${c.name}: ${run?.size ?? names.length} of ${names.length} parts selected${c.must ? `, all ${must.length} "${c.must}" among them` : ''}${c.mustNot ? `, none of the ${mustNot.length} "${c.mustNot}"` : ''}${bad ? `: FAIL, ${bad}` : ''}`);
	}
	return { ok, told };
}

/**
 * A partial run of at most this many parts takes none of the Mac's heavy slots (scripts/heavy.ts), and nor do its
 * parts' processes (`--light`): a part is 2 to 10 s of one core (a robot route, the longest measured, 9.7 s), so such
 * a run is at most half a minute of CPU, less than a busy Mac's wait for a slot (15 minutes once).
 */
export const LIGHT_PARTS = 3;
/** Whether this run goes without a heavy slot: `changed` runs at most `LIGHT_PARTS` parts, or this is one of such a run's parts (`--light`). */
export function light(changed: Changed | undefined): boolean {
	if (process.argv.includes('--light')) return true;
	const n = changed?.run?.size;
	if (n === undefined || n > LIGHT_PARTS) return false;
	console.log(`heavy: no slot: ${n} part(s), and up to ${LIGHT_PARTS} run without one`);
	return true;
}

/** Default worker count for CPU-bound rehearsal pools: scales with available cores while leaving headroom. */
export const DEFAULT_JOBS = Math.min(12, Math.max(6, Math.floor(availableParallelism() * 0.65)));

const POOL_TAG = '@@POOL ';

/** Persistent worker loop (`--worker`): reads `{ req, probe? }` JSON lines from stdin and writes `@@POOL <json>`. */
export async function servePool<Req, Res>(handle: (req: Req) => Res): Promise<never> {
	captureProbeBase();
	const rl = createInterface({ input: process.stdin, crlfDelay: Infinity });
	for await (const line of rl) {
		if (!line) continue;
		const msg = JSON.parse(line) as { req: Req; probe?: string };
		resetProbe();
		const res = handle(msg.req);
		if (msg.probe) flushProbe(msg.probe);
		process.stdout.write(`${POOL_TAG}${JSON.stringify(res)}\n`);
	}
	process.exit(0);
}

/**
 * Runs `tasks` across at most `jobs` persistent `--worker` Bun processes in LPT order (heaviest `weight` first),
 * reusing each worker's module load, `layWorld()`/`Hull` setup, JIT warm-up, and (when `probed`) coverage probes.
 */
export async function runPool<Req, Res>(
	script: string,
	baseArgs: string[],
	tasks: { label: string; req: Req; probe?: string; weight?: number }[],
	jobs: number,
	probed: boolean,
): Promise<Res[]> {
	if (!tasks.length) return [];
	const order = tasks.map((_, i) => i).sort((a, b) => (tasks[b]!.weight ?? 0) - (tasks[a]!.weight ?? 0));
	const results = new Array<Res>(tasks.length);
	const workers = Math.min(Math.max(1, jobs), tasks.length);
	let next = 0;

	const runWorker = async () => {
		const child = Bun.spawn(['bun', ...(probed ? ['--preload', HERE] : []), script, '--worker', ...baseArgs], {
			env: probed ? { ...process.env, PART_PROBE: 'worker' } : undefined,
			stdin: 'pipe',
			stdout: 'pipe',
			stderr: 'inherit',
		});
		const reader = child.stdout.getReader();
		const dec = new TextDecoder();
		let buf = '';
		const readLine = async (): Promise<string | null> => {
			for (;;) {
				const nl = buf.indexOf('\n');
				if (nl >= 0) {
					const line = buf.slice(0, nl);
					buf = buf.slice(nl + 1);
					if (line.startsWith(POOL_TAG)) return line.slice(POOL_TAG.length);
					continue;
				}
				const { done, value } = await reader.read();
				if (done) return null;
				buf += dec.decode(value, { stream: true });
			}
		};
		try {
			while (next < order.length) {
				const idx = order[next++]!;
				const task = tasks[idx]!;
				child.stdin.write(`${JSON.stringify({ req: task.req, probe: task.probe })}\n`);
				await child.stdin.flush();
				const payload = await readLine();
				if (payload === null) throw new Error(`worker exited early on "${task.label}"`);
				results[idx] = JSON.parse(payload) as Res;
			}
		} finally {
			try {
				child.stdin.end();
			} catch {}
			reader.releaseLock();
		}
		const code = await child.exited;
		if (code !== 0) throw new Error(`worker exited with code ${code}`);
	};

	await Promise.all(Array.from({ length: workers }, runWorker));
	return results;
}

/** A whole run's recorder, or null (said) when there is no git work tree to key the map by. */
export function recorder(path: string, check: string, names: string[], args: string): Recorder | null {
	if (workTree()) return new Recorder(path, check, names, args);
	console.log('map: not recorded (no git work tree)');
	return null;
}
/** A whole run's map: `probe(part)` is where a part writes its lines; `write()`, after the run passed, writes the map and runs the controls. */
export class Recorder {
	private readonly root = mkdtempSync(join(tmpdir(), 'part-map-'));
	private readonly before: Map<string, string>;
	private readonly dirs = new Map<string, string>();
	constructor(
		private readonly path: string,
		private readonly check: string,
		private readonly names: string[],
		private readonly args: string,
	) {
		this.before = blobs(git(['ls-files', '-co', '--exclude-standard', '--', '*.ts']).trim().split('\n'), false);
	}
	probe(part: string): string {
		const f = join(this.root, `${this.dirs.size}.json`);
		this.dirs.set(part, f);
		return f;
	}
	drop() {
		rmSync(this.root, { recursive: true, force: true });
	}
	/** The map written and its controls run: what to say, and whether the controls held. */
	write(cs: Control[]): { ok: boolean; told: string[] } {
		try {
			const probed = new Map([...this.dirs].map(([p, f]) => [p, JSON.parse(readFileSync(f, 'utf8')) as Probed]));
			const missing = this.names.filter((p) => !probed.has(p));
			if (missing.length) return { ok: true, told: [`map: not written: ${missing.length} part(s) not probed (${missing.slice(0, 3).join(', ')})`] };
			const files = new Map<string, { lines: number[]; whole?: string }>();
			for (const pr of probed.values()) for (const [f, v] of Object.entries(pr)) if (!files.has(f)) files.set(f, v);
			const self = selfOf(this.check);
			const after = blobs([...files.keys(), ...self], true);
			const moved = [...after].filter(([f, b]) => this.before.get(f) !== b).map(([f]) => f);
			if (moved.length) return { ok: true, told: [`map: not written: ${moved.join(', ')} changed during the run`] };
			const sets: Ran[] = [];
			const index = new Map<string, number>();
			const put = (r: Ran) => {
				const k = r.join(',');
				if (!index.has(k)) index.set(k, sets.push(r) - 1);
				return index.get(k) as number;
			};
			const parts: PartMap['parts'] = {};
			for (const [p, pr] of probed) {
				const mine: Record<string, number> = {};
				for (const [f, v] of files) mine[f] = put(encode(v.lines, new Set(pr[f]?.ran ?? [])));
				parts[p] = mine;
			}
			const map: PartMap = {
				version: VERSION,
				args: this.args,
				measured: new Date().toISOString(),
				head: git(['rev-parse', 'HEAD']).trim(),
				self: Object.fromEntries(self.map((f) => [f, after.get(f) as string])),
				files: Object.fromEntries([...files].map(([f, v]) => [f, { blob: after.get(f) as string, lines: v.lines, ...(v.whole ? { whole: true as const } : {}) }])),
				sets,
				parts,
			};
			const whole = [...files].filter(([, v]) => v.whole).map(([f, v]) => `${f} (${v.whole})`);
			const c = controls(map, this.path, this.check, this.names, this.args, cs);
			if (!c.ok) return { ok: false, told: [...c.told, `map: not written (${short(this.path)} left as it was)`] };
			const tmp = `${this.path}.${process.pid}.tmp`;
			writeFileSync(tmp, JSON.stringify(map));
			renameSync(tmp, this.path);
			return { ok: true, told: [`map: ${short(this.path)} written: ${probed.size} parts, ${files.size} files${whole.length ? `; not probed, a change to them reaching every part: ${whole.join(', ')}` : ''}`, ...c.told] };
		} finally {
			this.drop();
		}
	}
}

if (import.meta.main && process.argv[2] === 'probe') {
	// (Each file named: its statement lines probed, or why it cannot be; `file:from-to`, those lines as probed.)
	for (const a of process.argv.slice(3)) {
		const [f, range] = a.split(':') as [string, string | undefined];
		const p = probe(readFileSync(f, 'utf8'), 0);
		console.log(`${f}: ${'why' in p ? `NOT PROBED, ${p.why}` : `${p.lines.length} statement lines`}`);
		const [from, to] = (range ?? '').split('-').map(Number);
		if (from && 'code' in p) for (let n = from; n <= (to ?? from); n++) console.log(`${String(n).padStart(6)} ${p.code.split('\n')[n - 1]}`);
	}
} else if (import.meta.main) {
	const which = process.argv[2] as 'collide' | 'reach';
	if (which !== 'collide' && which !== 'reach') throw new Error('usage: bun scripts/part-map.ts collide|reach [--plant <control>]');
	const i = process.argv.indexOf('--plant');
	const c = i < 0 ? undefined : CONTROLS[which].find((k) => k.name === process.argv[i + 1]);
	if (i >= 0 && !c) throw new Error(`--plant: ${CONTROLS[which].map((k) => k.name).join(' or ')}`);
	const path = join(SITE, `scripts/hero-${which}-map.json`);
	const map = readMap(path);
	const check = join(SITE, `scripts/hero-${which}-check.ts`);
	const names = map ? Object.keys(map.parts) : [];
	for (const l of changedParts(map, path, check, names, map?.args ?? '', c ? new Map([[c.file, planted(c)]]) : undefined).told) console.log(l);
}

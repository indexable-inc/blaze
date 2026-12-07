/**
 * Commits only some hunks of the working tree, for a tree that several lanes edit at once: the hunks of each named
 * file that contain any of its markers, or that touch its line ranges (new-file numbering), through a private index
 * so whatever other lanes have staged stays staged and out of the commit.
 *
 * (`-F <file>` reads the message from a file.)
 *   bun scripts/commit-hunks.ts -m "message" client/lib/hero/shaders.wgsl.ts:'let led =':'flies head first' \
 *                               client/lib/hero/actors.ts@175-331 client/lib/hero/story.ts
 *
 * A file alone takes all its hunks. `path:marker[:marker...]` takes the hunks whose text holds any marker;
 * `path@from-to[,from-to...]` the hunks whose new-side lines overlap a range. `path#from-to[,...]` is the same by line:
 * a hunk that replaces n lines with n is split into its n one-line hunks first, so where two lanes edited neighbouring
 * lines of one run (one line each), each takes only its own. Paths are relative to site/.
 * Prints each file's hunks taken out of all, then the commit. Refuses when a file gives no hunk. --dry commits nothing
 * and prints every hunk it would take, indented: read them for other lanes' lines before committing.
 * Before committing it runs `bun run check` (every tsc project) on the would-be commit's tree, and refuses if it fails.
 * A new file must be marked with `git add -N <file>` first (not `git add`: a staged file is refused as another lane's).
 *
 * Where two lanes' hunks run together (the same hunk holds lines of both), no marker or range splits them:
 * `path=/abs/target` commits the file as `target` holds it, HEAD's file with only this lane's change, made by a
 * three-way merge of the lane's copy onto HEAD (`git merge-file <HEAD's file> <the copy's base> <the copy>`). The
 * working file is left as it is (both lanes' changes); afterwards its diff against HEAD is the other lanes' alone.
 * A target is made on some HEAD, and HEAD moves while one checks it: `--on <rev>` (required with `path=target`) names
 * the commit the target was made on. Where HEAD has since changed that file, the target is merged onto HEAD's
 * (`git merge-file <HEAD's> <rev's> <target>`) and committed so, refused on a conflict: committing it as it is would
 * revert what landed in between. A target's path must be in HEAD or the working tree (a misnamed one is refused, not
 * added as a new file). A binary file has no hunks: name it as its own target (`static/x.wav=/abs/copy.wav`,
 * with `--on`); its bytes go in as they are (`git hash-object`), a new file too.
 */
import { $ } from 'bun';
import path from 'node:path';
import { mkdtemp, rm, symlink } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { describe, lost } from './tree-lost';

const args = Bun.argv.slice(2);
const dry = args.includes('--dry');
// `-m "message"`, or `-F <file>` to read a long message from a file.
const fi = args.indexOf('-F');
const mi = fi >= 0 ? fi : args.indexOf('-m');
if (!dry && (mi < 0 || !args[mi + 1])) throw new Error('commit-hunks: -m "message" or -F <file> is required (or --dry)');
const message = mi < 0 ? '' : fi >= 0 ? (await Bun.file(args[fi + 1]).text()).trim() : args[mi + 1];
const oi = args.indexOf('--on');
const on = oi >= 0 ? args[oi + 1] : undefined;
// `--drop <rev>` (repeatable): this commit deliberately removes all of <rev>'s change from a file, which tree-lost.ts would
// otherwise read as a stale copy and refuse.
const drops = args.flatMap((a, i) => (a === '--drop' ? [i] : []));
const drop = drops.map((i) => args[i + 1]);
const specs = args.filter((a, i) => a !== '--dry' && i !== mi && i !== mi + 1 && i !== oi && i !== oi + 1 && !drops.some((d) => i === d || i === d + 1));
if (!specs.length) throw new Error('commit-hunks: name at least one file');

const site = path.join(import.meta.dirname, '..');
const repo = (await $`git -C ${site} rev-parse --show-toplevel`.text()).trim();
const prefix = path.relative(repo, site);

type Spec = { file: string; marks: string[]; ranges: [number, number][]; lines?: boolean; as?: string };
const parse = (s: string): Spec => {
	// `=` only before any `:`, so a marker may hold one.
	const eq = s.indexOf('=');
	const colon = s.indexOf(':');
	if (eq > 0 && (colon < 0 || eq < colon)) return { file: s.slice(0, eq), marks: [], ranges: [], as: s.slice(eq + 1) };
	const at = s.search(/[@#]/);
	if (at > 0) {
		const ranges = s.slice(at + 1).split(',').map((r) => r.split('-').map(Number) as [number, number]);
		if (ranges.some(([a, b]) => !(a > 0 && b >= a))) throw new Error(`commit-hunks: bad range in ${s}`);
		return { file: s.slice(0, at), marks: [], ranges, lines: s[at] === '#' };
	}
	const [file, ...marks] = s.split(':');
	return { file, marks, ranges: [] };
};

// A file committed from the shared working copy must hold every recent commit's change: one written whole from a stale
// private copy has lost some, and committing its hunks would revert them on HEAD (tree-lost.ts).
{
	const shared = specs.map(parse).filter((s) => !s.as).map((s) => path.join(prefix, s.file));
	const gone = shared.length ? await lost(repo, shared, 40, drop) : [];
	if (gone.length) throw new Error(`commit-hunks: the working copy has lost committed work, so committing it would revert it; restore it first (git merge-file, see tree-lost.ts), or name a deliberate removal with --drop <rev>:\n${describe(gone)}`);
}

const patches: string[] = [];
/** Files committed as a prepared target holds them (`path=target`): the path in the repo and the target's blob. */
const whole: { rel: string; target: string; head: string }[] = [];
for (const spec of specs.map(parse)) {
	const rel = path.join(prefix, spec.file);
	if (spec.as) {
		if (!(await Bun.file(spec.as).exists())) throw new Error(`commit-hunks: no target file ${spec.as}`);
		if (!on) throw new Error(`commit-hunks: ${spec.file}=${spec.as} needs --on <rev>, the commit the target was made on`);
		// A path in neither HEAD nor the working tree is a misnamed one (a repo-relative `site/...` once added whole
		// copies at site/site/), not a new file: a new file is in the working tree, marked with `git add -N`.
		const known = (await $`git -C ${repo} cat-file -e HEAD:${rel}`.nothrow().quiet()).exitCode === 0;
		if (!known && !(await Bun.file(path.join(repo, rel)).exists()))
			throw new Error(`commit-hunks: ${spec.file} is in neither HEAD nor the working tree (paths are relative to site/${spec.file.startsWith(`${prefix}/`) ? `: drop the leading ${prefix}/` : ''}); a new file goes in the working tree first, marked with git add -N`);
		let text = await Bun.file(spec.as).text();
		if (/^(<<<<<<<|>>>>>>>) /m.test(text)) throw new Error(`commit-hunks: ${spec.as} still has conflict markers`);
		const head = await $`git -C ${repo} show HEAD:${rel}`.nothrow().text();
		const was = await $`git -C ${repo} show ${on}:${rel}`.nothrow().text();
		if (was !== head) {
			// HEAD changed this file since the target was made: carry the target's change onto HEAD's.
			const dir = await mkdtemp(path.join(tmpdir(), 'commit-hunks-on-'));
			try {
				const [h, b, t] = ['head', 'base', 'target'].map((n) => path.join(dir, n));
				await Promise.all([Bun.write(h, head), Bun.write(b, was), Bun.write(t, text)]);
				// A file with a merge driver (.gitattributes `merge=<name>`) merges with it, as git's own merges do.
				const named = (await $`git -C ${repo} check-attr merge -- ${rel}`.text()).trim().split(': ').at(-1) as string;
				const driver = ['unspecified', 'set', 'unset'].includes(named) ? '' : (await $`git -C ${repo} config merge.${named}.driver`.nothrow().text()).trim();
				if (named && !['unspecified', 'set', 'unset'].includes(named) && !driver) throw new Error(`commit-hunks: ${rel} merges with the driver "${named}", not set up in this clone (site/README.md)`);
				if (driver) {
					const m = await $`sh -c ${driver.replaceAll('%O', b).replaceAll('%A', h).replaceAll('%B', t).replaceAll('%P', rel)}`.cwd(repo).nothrow();
					if (m.exitCode !== 0) throw new Error(`commit-hunks: ${spec.file} changed on HEAD since ${on} and its driver "${named}" could not merge the target onto it: remake it on HEAD`);
					text = await Bun.file(h).text();
				} else {
					const m = await $`git merge-file -p ${h} ${b} ${t}`.nothrow().quiet();
					if (m.exitCode !== 0) throw new Error(`commit-hunks: ${spec.file} changed on HEAD since ${on} and the target does not merge onto it (${m.exitCode} conflicts): remake it on HEAD`);
					text = m.stdout.toString();
				}
				spec.as = path.join(tmpdir(), `commit-hunks-${path.basename(spec.file)}-${process.pid}`);
				await Bun.write(spec.as, text);
			} finally {
				await rm(dir, { recursive: true, force: true });
			}
			console.log(`commit-hunks: ${spec.file}: changed on HEAD since ${on}; the target merged onto HEAD's`);
		}
		if (head === text) throw new Error(`commit-hunks: ${spec.as} is HEAD's ${spec.file} unchanged`);
		// A target made on an older tree than --on names keeps that tree's lines where HEAD has newer ones, and the merge
		// above cannot tell: the same lost-work test as a working file's (1163bdb3a4 reverted 3145c5e121's headSure so).
		const gone = await lost(repo, [rel], 40, drop, new Map([[rel, text]]));
		if (gone.length) throw new Error(`commit-hunks: ${spec.as} lacks committed work HEAD has, so committing it would revert it; remake the target on HEAD, or name a deliberate removal with --drop <rev>:\n${describe(gone)}`);
		const n = (await $`git --no-pager diff --no-index --no-ext-diff --no-color --numstat ${'/dev/null'} ${spec.as}`.nothrow().text()).trim();
		console.log(`commit-hunks: ${spec.file}: as ${spec.as} (${n.split(/\s+/)[0]} lines)`);
		whole.push({ rel, target: spec.as, head });
		continue;
	}
	// No context lines: a hunk is only a run of changed lines, so a lane's change a line or two from another's is its own hunk.
	const diff = await $`git -C ${repo} diff --no-ext-diff --no-color -U0 HEAD -- ${rel}`.text();
	if (!diff.trim()) throw new Error(`commit-hunks: ${spec.file} has no change against HEAD`);
	const [head, ...all] = diff.split(/\n(?=@@ )/);
	// By line (`#`): a run of n lines replaced by n becomes n one-line hunks, line k of the old for line k of the new.
	const hunks = !spec.lines
		? all
		: all.flatMap((h) => {
				const m = /^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@/.exec(h);
				const n = Number(m?.[2] ?? 1);
				if (!m || n < 2 || Number(m[4] ?? 1) !== n || h.includes('\n\\ ')) return [h];
				const body = h.split('\n').slice(1).filter((l) => l !== '');
				const minus = body.filter((l) => l.startsWith('-'));
				const plus = body.filter((l) => l.startsWith('+'));
				return minus.map((l, k) => `@@ -${Number(m[1]) + k} +${Number(m[3]) + k} @@\n${l}\n${plus[k]}`);
			});
	const keep = hunks.filter((h) => {
		if (spec.marks.length) return spec.marks.some((m) => h.includes(m));
		if (spec.ranges.length) {
			const m = /^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@/.exec(h);
			if (!m) return false;
			const from = Number(m[1]);
			const to = from + Math.max(Number(m[2] ?? 1), 1) - 1;
			return spec.ranges.some(([a, b]) => from <= b && to >= a);
		}
		return true;
	});
	console.log(`commit-hunks: ${spec.file}: ${keep.length} of ${hunks.length} hunks`);
	if (!keep.length) throw new Error(`commit-hunks: ${spec.file}: no hunk matched`);
	// A dry run shows every hunk it would take, so a hunk that also holds another lane's lines is seen before it lands.
	if (dry) for (const h of keep) console.log(h.replace(/\n$/, '').replace(/^/gm, '    '));
	// With no context `git apply` puts a hunk where its new side starts, and that count holds every left-out hunk's lines
	// above it: take them back out (c2917fd47e's lines landed tens of lines off, inside the wrong functions).
	let skipped = 0;
	const placed = hunks.flatMap((h) => {
		const m = /^@@ -(\d+)(?:,(\d+))? \+(\d+)((?:,\d+)?) @@/.exec(h);
		if (!m) throw new Error(`commit-hunks: ${spec.file}: unreadable hunk header ${h.split('\n')[0]}`);
		if (keep.includes(h)) return [h.replace(m[0], `@@ -${m[1]}${m[2] === undefined ? '' : `,${m[2]}`} +${Number(m[3]) - skipped}${m[4]} @@`)];
		skipped += Number(m[4] ? m[4].slice(1) : 1) - Number(m[2] ?? 1);
		return [];
	});
	patches.push([head, ...placed].join('\n').replace(/\n?$/, '\n'));
}
if (dry) process.exit(0);

// A private index from HEAD: the patch applies there, the commit is made from it, and the lanes' own index is left as
// it was except that the committed files' entries follow the new HEAD (else they would read as staged reverts).
const dir = await mkdtemp(path.join(tmpdir(), 'commit-hunks-'));
try {
	const index = path.join(dir, 'index');
	const patch = path.join(dir, 'p.diff');
	await Bun.write(patch, patches.join(''));
	const env = { ...process.env, GIT_INDEX_FILE: index };
	const files = specs.map((s) => path.join(prefix, parse(s).file));
	// A file another lane has staged is theirs to commit: moving its entry would unstage their work, so refuse.
	const staged = (await $`git -C ${repo} diff --cached --name-only`.text()).split('\n').filter((f) => files.includes(f));
	if (staged.length) throw new Error(`commit-hunks: staged by someone else, commit with them: ${staged.join(', ')}`);
	await $`git -C ${repo} read-tree HEAD`.env(env);
	if (patches.length) await $`git -C ${repo} apply --cached --recount --unidiff-zero ${patch}`.env(env);
	for (const w of whole) {
		const blob = (await $`git -C ${repo} hash-object -w ${w.target}`.text()).trim();
		await $`git -C ${repo} update-index --add --cacheinfo 100644,${blob},${w.rel}`.env(env);
	}
	// The would-be commit must type-check on its own: a hunk placed wrong, or a lane's line that leans on another lane's
	// uncommitted one, is refused here rather than found later by everyone whose build HEAD breaks (96372c161b).
	const tree = (await $`git -C ${repo} write-tree`.env(env).text()).trim();
	const tc = path.join(dir, 'tree');
	await $`mkdir -p ${tc}`;
	await $`git -C ${repo} archive ${tree} ${prefix} crates/blaze-site/assets | tar -x -C ${tc}`;
	// node_modules and the build's generated .gen (its types are what the worker reads) are this checkout's, linked in.
	for (const l of ['node_modules', '.gen']) await symlink(path.join(site, l), path.join(tc, prefix, l));
	const check = await $`timeout 600 bun run check`.cwd(path.join(tc, prefix)).nothrow().quiet();
	if (check.exitCode !== 0) {
		const tail = `${check.stdout}\n${check.stderr}`.trim().split('\n').slice(-30).join('\n');
		throw new Error(`commit-hunks: the commit would not type-check (bun run check, exit ${check.exitCode}); nothing committed:\n${tail}`);
	}
	await $`git -C ${repo} commit -q -m ${message}`.env(env);
	console.log((await $`git -C ${repo} log --oneline -1`.text()).trim());
	// The commit is made; now the shared index's entries for these files must follow it, in one call. It can fail when
	// another lane's git holds index.lock: then the index would stage a revert of this commit, so say how to fix it.
	const reset = await $`git -C ${repo} reset -q HEAD -- ${files}`.nothrow().quiet();
	if (reset.exitCode !== 0) {
		const cmd = `git -C ${repo} reset -q HEAD -- ${files.join(' ')}`;
		throw new Error(`commit-hunks: committed, but the shared index still holds the old entries (${reset.stderr.toString().trim()}); run: ${cmd}`);
	}
	// A target was made in a private copy: the shared working file never saw its change. Carry the commit into it now
	// (working ← its HEAD-before + the committed file), so a lane committing this file by range later does not revert it.
	for (const w of whole) {
		const work = path.join(repo, w.rel);
		if (!(await Bun.file(work).exists())) { await Bun.write(work, await Bun.file(w.target).bytes()); continue; }
		const b = path.join(dir, `was-${path.basename(w.rel)}`);
		await Bun.write(b, w.head);
		const m = await $`git merge-file -p ${work} ${b} ${w.target}`.nothrow().quiet();
		if (m.exitCode !== 0) {
			console.error(`commit-hunks: committed, but ${w.rel} in the working tree conflicts with it (${m.exitCode} conflicts); merge it by hand: git merge-file ${work} <HEAD^:${w.rel}> <HEAD:${w.rel}>`);
			continue;
		}
		await Bun.write(work, m.stdout);
		console.log(`commit-hunks: ${w.rel}: the commit carried into the working file`);
	}
} finally {
	await rm(dir, { recursive: true, force: true });
}

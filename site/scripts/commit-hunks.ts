/**
 * Commits only some hunks of the working tree, for a tree that several lanes edit at once: the hunks of each named
 * file that contain any of its markers, or that touch its line ranges (new-file numbering), through a private index
 * so whatever other lanes have staged stays staged and out of the commit.
 *
 *   bun scripts/commit-hunks.ts -m "message" client/lib/hero/shaders.wgsl.ts:'let led =':'flies head first' \
 *                               client/lib/hero/actors.ts@175-331 client/lib/hero/story.ts
 *
 * A file alone takes all its hunks. `path:marker[:marker...]` takes the hunks whose text holds any marker;
 * `path@from-to[,from-to...]` the hunks whose new-side lines overlap a range. Paths are relative to site/.
 * Prints each file's hunks taken out of all, then the commit. Refuses when a file gives no hunk, and dry-runs with --dry.
 * A new file must be marked with `git add -N <file>` first (not `git add`: a staged file is refused as another lane's).
 */
import { $ } from 'bun';
import path from 'node:path';
import { mkdtemp, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';

const args = Bun.argv.slice(2);
const dry = args.includes('--dry');
const mi = args.indexOf('-m');
if (!dry && (mi < 0 || !args[mi + 1])) throw new Error('commit-hunks: -m "message" is required (or --dry)');
const message = mi >= 0 ? args[mi + 1] : '';
const specs = args.filter((a, i) => a !== '--dry' && i !== mi && i !== mi + 1);
if (!specs.length) throw new Error('commit-hunks: name at least one file');

const site = path.join(import.meta.dirname, '..');
const repo = (await $`git -C ${site} rev-parse --show-toplevel`.text()).trim();
const prefix = path.relative(repo, site);

type Spec = { file: string; marks: string[]; ranges: [number, number][] };
const parse = (s: string): Spec => {
	const at = s.indexOf('@');
	if (at > 0) {
		const ranges = s.slice(at + 1).split(',').map((r) => r.split('-').map(Number) as [number, number]);
		if (ranges.some(([a, b]) => !(a > 0 && b >= a))) throw new Error(`commit-hunks: bad range in ${s}`);
		return { file: s.slice(0, at), marks: [], ranges };
	}
	const [file, ...marks] = s.split(':');
	return { file, marks, ranges: [] };
};

const patches: string[] = [];
for (const spec of specs.map(parse)) {
	const rel = path.join(prefix, spec.file);
	const diff = await $`git -C ${repo} diff --no-ext-diff --no-color -U1 HEAD -- ${rel}`.text();
	if (!diff.trim()) throw new Error(`commit-hunks: ${spec.file} has no change against HEAD`);
	const [head, ...hunks] = diff.split(/\n(?=@@ )/);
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
	patches.push([head, ...keep].join('\n').replace(/\n?$/, '\n'));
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
	await $`git -C ${repo} apply --cached --recount ${patch}`.env(env);
	await $`git -C ${repo} commit -q -m ${message}`.env(env);
	for (const f of files) await $`git -C ${repo} reset -q HEAD -- ${f}`;
	console.log((await $`git -C ${repo} log --oneline -1`.text()).trim());
} finally {
	await rm(dir, { recursive: true, force: true });
}

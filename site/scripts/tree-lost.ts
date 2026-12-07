#!/usr/bin/env bun
/**
 * Committed work the shared working tree has lost. Lanes share one checkout; a lane that writes a whole file from a
 * stale private copy drops what others committed since, and the next commit of that file by range (commit-hunks.ts)
 * would revert it on HEAD. A commit's change counts as lost from a file when a line it added is still in HEAD's file
 * but in no line of the working file. Lines shorter than MIN are skipped: `}` and blank lines prove nothing.
 *
 * `bun scripts/tree-lost.ts [--commits n] [file ...]` lists them (files relative to site/, default every file the last
 * n commits touched under site/) and exits 1 when any is lost; commit-hunks.ts runs `lost` on the files it commits and
 * refuses. To restore one: `git merge-file <file> <(git show c^:file) <(git show c:file)` and resolve.
 */
import { $ } from 'bun';
import path from 'node:path';

const MIN = 24;
/** The share of a commit's surviving added lines a file must lack to count as having lost it. */
const LOST_SHARE = 0.75;

export type Lost = { commit: string; subject: string; file: string; lines: string[] };

/**
 * Commits among the last `n` touching `files` (repo-relative) whose added lines HEAD keeps but the working files lack;
 * `texts` (repo-relative path to text) stands in for a file's working copy (commit-hunks' prepared targets).
 */
export async function lost(repo: string, files: string[], n = 40, drop: string[] = [], texts = new Map<string, string>()): Promise<Lost[]> {
	const out: Lost[] = [];
	const log = (await $`git -C ${repo} log --format=%h -n ${n} -- ${files}`.text()).split('\n').filter(Boolean);
	const head = new Map<string, Set<string>>();
	const work = new Map<string, Set<string>>();
	const lines = (t: string) => new Set(t.split('\n').map((l) => l.trim()));
	for (const f of files) {
		head.set(f, lines(await $`git -C ${repo} show HEAD:${f}`.nothrow().quiet().text()));
		const w = Bun.file(path.join(repo, f));
		const given = texts.get(f);
		work.set(f, given !== undefined ? lines(given) : (await w.exists()) ? lines(await w.text()) : new Set());
	}
	const dropped = new Set(await Promise.all(drop.map(async (d) => (await $`git -C ${repo} rev-parse --short ${d}`.text()).trim())));
	for (const c of log) {
		if (dropped.has(c)) continue;
		const diff = await $`git -C ${repo} diff --no-ext-diff --no-color -U0 ${c}^ ${c} -- ${files}`.nothrow().quiet().text();
		// Of the lines the commit added that HEAD still has, how many the working file lacks. A stale whole-file write
		// drops nearly all of them (LOST_SHARE), a lane deleting one function the commit added only some, and a lane editing
		// a committed line further changes few. A deliberate removal of most of a commit is named with `drop`
		// (commit-hunks --drop <rev>).
		const gone = new Map<string, string[]>();
		const live = new Map<string, number>();
		let file = '';
		let add: string[] = [];
		let del: string[] = [];
		const close = () => {
			const h = head.get(file), w = work.get(file);
			if (h && w) {
				const kept = add.filter((t) => h.has(t));
				live.set(file, (live.get(file) ?? 0) + kept.length);
				const missing = kept.filter((t) => !w.has(t));
				if (missing.length) gone.set(file, [...(gone.get(file) ?? []), ...missing]);
			}
			add = [];
			del = [];
		};
		for (const l of diff.split('\n')) {
			if (l.startsWith('+++ ') || l.startsWith('--- ')) {
				if (l.startsWith('+++ ')) { close(); file = l.slice(6); }
			} else if (l.startsWith('@@')) close();
			else if (l.startsWith('+') || l.startsWith('-')) {
				const t = l.slice(1).trim();
				if (t.length >= MIN) (l[0] === '+' ? add : del).push(t);
			}
		}
		close();
		for (const [f, ls] of [...gone]) if (ls.length < 2 || ls.length < LOST_SHARE * (live.get(f) ?? 0)) gone.delete(f);
		if (!gone.size) continue;
		const subject = (await $`git -C ${repo} log -1 --format=%s ${c}`.text()).trim();
		for (const [f, ls] of gone) out.push({ commit: c, subject, file: f, lines: ls });
	}
	return out;
}

export const describe = (ls: Lost[]) =>
	ls.map((l) => `  ${l.commit} ${l.file}: ${l.lines.length} line(s) gone, e.g. ${l.lines[0].slice(0, 90)}\n    (${l.subject.slice(0, 80)})`).join('\n');

if (import.meta.main) {
	const args = Bun.argv.slice(2);
	const ci = args.indexOf('--commits');
	const n = ci >= 0 ? Number(args[ci + 1]) : 40;
	const site = path.join(import.meta.dirname, '..');
	const repo = (await $`git -C ${site} rev-parse --show-toplevel`.text()).trim();
	const prefix = path.relative(repo, site);
	const named = args.filter((a, i) => a !== '--commits' && i !== ci + 1).map((f) => path.join(prefix, f));
	const files = named.length
		? named
		: [...new Set((await $`git -C ${repo} log --format= --name-only -n ${n} -- ${prefix}`.text()).split('\n').filter((f) => f && /\.(ts|md|css|flecs|wgsl)$/.test(f)))];
	const present = [];
	for (const f of files) if (await Bun.file(path.join(repo, f)).exists()) present.push(f);
	const found = await lost(repo, present, n);
	if (!found.length) {
		console.log(`tree-lost: none of the last ${n} commits is missing from ${present.length} working files`);
	} else {
		console.log(`tree-lost: committed work missing from the working tree:\n${describe(found)}`);
		process.exit(1);
	}
}

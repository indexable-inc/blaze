/**
 * One commit's site as its own folder, past the shared checkout's half-written files: `git archive` of site/ and what
 * the build reads from the repo outside it (REPO_INPUTS), with the gitignored inputs a checkout made or fetched
 * (LINKED: node_modules, the renderer's wasm) linked in from `linkFrom`. commit-check.ts and site-ship.ts's startup base
 * both build from it.
 */
import { existsSync } from 'node:fs';
import { mkdir, mkdtemp, symlink } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';

export const SITE = join(import.meta.dir, '..');
export const REPO = join(SITE, '..');
/** What the build reads from the repo outside site/. */
export const REPO_INPUTS = ['crates/blaze-site/assets'];
/** Gitignored inputs a checkout has made or fetched, linked in. */
export const LINKED = ['node_modules', 'renderer/target'];

/** Archives `rev` into `into` (default a new temporary folder) and links LINKED from `linkFrom`; returns the folder and its site/. */
export async function archiveSite(rev: string, linkFrom = SITE, into?: string): Promise<{ dir: string; site: string }> {
	for (const l of LINKED) if (!existsSync(join(linkFrom, l))) throw new Error(`archive-site: ${join(linkFrom, l)} is missing (run bun install, or fetch the renderer's wasm: README.md)`);
	const dir = into ?? (await mkdtemp(join(tmpdir(), 'site-at-')));
	await mkdir(dir, { recursive: true });
	await Bun.$`git -C ${REPO} archive ${rev} site ${REPO_INPUTS} | tar -x -C ${dir}`;
	const site = join(dir, 'site');
	for (const l of LINKED) await symlink(join(linkFrom, l), join(site, l));
	return { dir, site };
}

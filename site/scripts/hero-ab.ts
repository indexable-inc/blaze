/**
 * A change tried against the hands' and bodies' ratchets without touching the working tree (which holds other lanes'
 * half-written files): `git archive`s a commit's site/ into a scratch folder, links in this checkout's node_modules,
 * applies patch files there (`git diff` output, paths from the repo's top: a/site/...; any file of site/, in order),
 * and runs hero-collide-check and then hero-reach-check with --ratchet, against that commit's baselines. Prints only
 * what a change is judged by: each NEW and WORSE line (and BETTER, a reach entry the change helped), each check's
 * summary line and exit code. The checks take their own heavy slots (scripts/heavy.ts), one after the other.
 *
 *   git diff --no-ext-diff site > /tmp/x.diff
 *   bun scripts/hero-ab.ts --base HEAD --patch /tmp/x.diff                 # the change against HEAD's baselines
 *   bun scripts/hero-ab.ts --base HEAD --patch /tmp/x.diff --only 'scene pet,scene thorn'
 *                                                                           # a partial ratchet of those parts: seconds
 *   bun scripts/hero-ab.ts --base HEAD --patch a.diff --patch b.diff        # two patches, applied in order
 *   bun scripts/hero-ab.ts --base 1a2b3c                                    # no patch: that commit as it is (A)
 *   bun scripts/hero-ab.ts --base HEAD --patch x.diff --check collide --keep
 *                                                                           # one check; the folder kept (printed)
 *
 * Exits 1 when a patch does not apply or either check fails. Each check has a timeout (--timeout seconds, default 900).
 */
import { $ } from 'bun';
import { mkdtemp, rm, symlink } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';

const SITE = join(import.meta.dir, '..');
const REPO = join(SITE, '..');
const CHECKS = { collide: 'scripts/hero-collide-check.ts', reach: 'scripts/hero-reach-check.ts' } as const;
type Check = keyof typeof CHECKS;

const args = process.argv.slice(2);
const arg = (name: string) => {
	const i = args.indexOf(`--${name}`);
	return i < 0 ? undefined : args[i + 1];
};
const all = (name: string) => args.flatMap((a, i) => (a === `--${name}` && i + 1 < args.length ? [args[i + 1]] : []));
const base = arg('base');
if (!base) throw new Error('hero-ab: --base <git rev> is needed (and --patch <file.diff>, as many as wanted)');
const patches = all('patch').map((p) => resolve(p));
const only = arg('only');
const timeoutS = Number(arg('timeout') ?? 900);
const asked = arg('check');
if (asked && !(asked in CHECKS)) throw new Error(`hero-ab: --check collide|reach (got ${asked})`);
const checks: Check[] = asked ? [asked as Check] : ['collide', 'reach'];

const rev = (await $`git rev-parse --short ${base}`.cwd(REPO).text()).trim();
const dir = await mkdtemp(join(tmpdir(), `hero-ab-${rev}-`));
let failed = false;
try {
	await $`git archive ${rev} site | tar -x -C ${dir}`.cwd(REPO).quiet();
	await symlink(join(SITE, 'node_modules'), join(dir, 'site', 'node_modules'));
	for (const p of patches) {
		const r = await $`git apply --whitespace=nowarn ${p}`.cwd(dir).nothrow().quiet();
		if (r.exitCode !== 0) throw new Error(`hero-ab: ${p} does not apply to ${rev}:\n${r.stderr.toString().trim()}`);
	}
	console.log(`hero-ab: ${rev}${patches.length ? ` + ${patches.join(' + ')}` : ''}${only ? ` (only ${only})` : ''}`);
	for (const c of checks) {
		const r = await $`timeout ${timeoutS} bun ${CHECKS[c]} --ratchet ${only ? ['--only', only] : []}`.cwd(join(dir, 'site')).nothrow().quiet();
		const lines = (r.stdout.toString() + r.stderr.toString()).split('\n');
		const kept = lines.filter((l) => /^\s*(NEW|WORSE|BETTER)\b|^ratchet:|Error|error:/.test(l));
		if (r.exitCode !== 0) failed = true;
		console.log(`== ${c}: ${r.exitCode === 0 ? 'PASS' : r.exitCode === 124 ? `TIMEOUT after ${timeoutS} s` : `FAIL (exit ${r.exitCode})`}`);
		for (const l of kept) console.log(l);
	}
} finally {
	if (args.includes('--keep')) console.log(`hero-ab: kept ${dir}`);
	else await rm(dir, { recursive: true, force: true });
}
process.exit(failed ? 1 : 0);

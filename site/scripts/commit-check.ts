/**
 * Checks one commit of the site, not the working tree (which holds other lanes' half-written files): `git archive`s
 * the commit's site/ and the assets the build reads from the repo (crates/blaze-site/assets) into a scratch folder,
 * links in this checkout's gitignored inputs (node_modules, the renderer's wasm in renderer/target), and runs there
 * `bun run build`, `bun run check` and, with --hero, `bun run check:hero`; with --run, any one more command too, whose
 * output it prints (a measurement of the commit: `--run "bun scripts/hero-startup-check.ts --measure"`).
 * check:hero runs as its own steps (package.json's `&&` list), each timed. Exits 1 naming the first step that fails,
 * with its output's tail; with --all it goes on past a failure and names every failed step at the end (stale pictures
 * from pictures.ts, which site-ship re-renders, then hide nothing after them).
 *
 *   bun scripts/commit-check.ts                         # HEAD: build + check
 *   bun scripts/commit-check.ts --commit 1a2b3c --hero  # that commit, and check:hero
 *   bun scripts/commit-check.ts --hero --run "bun scripts/hero-sound-render.ts --out /tmp/x"
 *   bun scripts/commit-check.ts --hero --all            # every check:hero step, failures listed at the end
 *   bun scripts/commit-check.ts --bare --run "bun scripts/hero-nav-check.ts --seeds 1"  # just that, on HEAD as committed
 *   bun scripts/commit-check.ts --keep                  # leave the folder (printed) to look in
 *
 * Every step has a timeout (--timeout seconds, default 1500 each). Deploys nothing (scripts/site-ship.ts ships).
 */
import { readFileSync } from 'node:fs';
import { rm } from 'node:fs/promises';
import { join } from 'node:path';
import { archiveSite, REPO } from './archive-site';
import { heavyProcess } from './heavy';

const arg = (name: string) => {
	const i = process.argv.indexOf(`--${name}`);
	return i > 0 ? process.argv[i + 1] : undefined;
};
const has = (name: string) => process.argv.includes(`--${name}`);
const timeoutS = Number(arg('timeout') ?? 1500);

/** Runs `cmd` (through sh) in `cwd` with the timeout; returns its time and output, or throws naming it with its output's tail. */
async function step(name: string, cmd: string, cwd: string): Promise<{ s: number; out: string }> {
	const t0 = performance.now();
	const p = Bun.spawn(['sh', '-c', cmd], { cwd, stdout: 'pipe', stderr: 'pipe' });
	const timer = setTimeout(() => p.kill(), timeoutS * 1000);
	const [out, err, code] = await Promise.all([new Response(p.stdout).text(), new Response(p.stderr).text(), p.exited]);
	clearTimeout(timer);
	const s = (performance.now() - t0) / 1000;
	if (code !== 0) {
		const tail = `${out}\n${err}`.trim().split('\n').slice(-30).join('\n');
		throw new Error(`commit-check: ${name} failed (exit ${code}${s >= timeoutS ? `, out of time after ${timeoutS} s` : ''}) in ${cwd}:\n${tail}`);
	}
	return { s, out: `${out}${err}`.trimEnd() };
}

/** check:hero, as the commit has it, one step per `&&` part. */
function heroSteps(site: string): [string, string][] {
	const script = JSON.parse(readFileSync(join(site, 'package.json'), 'utf8')).scripts['check:hero'] as string;
	return script.split(' && ').map((c) => [c.replace(/^bun scripts\//, ''), c] as [string, string]);
}

const commit = (await Bun.$`git -C ${REPO} rev-parse ${arg('commit') ?? 'HEAD'}`.text()).trim();
// One of the Mac's heavy slots for the whole run; what it runs reuses it (scripts/heavy.ts).
await heavyProcess(`commit-check ${commit.slice(0, 10)}`);
const { dir, site } = await archiveSite(commit);
try {
	console.log(`commit-check: ${commit.slice(0, 10)} in ${site}`);
	// --bare: only --run's command, no build or check (a check script that reads the sources, not dist/).
	if (has('bare') && !arg('run')) throw new Error('commit-check: --bare runs only --run\'s command; give --run');
	const steps: [string, string][] = [
		...(has('bare') ? [] : ([['build', 'bun run build'], ['check', 'bun run check']] as [string, string][])),
		...(has('hero') ? heroSteps(site) : []),
		...(arg('run') ? [[arg('run')!, arg('run')!] as [string, string]] : []),
	];
	const failed: string[] = [];
	for (const [name, cmd] of steps) {
		let r: { s: number; out: string };
		try {
			r = await step(name, cmd, site);
		} catch (e) {
			if (!has('all')) throw e;
			console.log(`FAIL ${name}\n${(e as Error).message.split('\n').slice(1).join('\n')}`);
			failed.push(name);
			continue;
		}
		const { s, out } = r;
		// (--run's command is run for what it prints: its output is shown, as the fixed steps' is not.)
		if (cmd === arg('run') && out) console.log(out);
		console.log(`ok   ${name} (${s.toFixed(1)} s)`);
	}
	if (failed.length) {
		console.log(`commit-check: ${commit.slice(0, 10)} FAILED ${failed.length} of ${steps.length}: ${failed.join(', ')}`);
		process.exitCode = 1;
	} else console.log(`commit-check: ${commit.slice(0, 10)} passed`);
} finally {
	if (has('keep')) console.log(`commit-check: kept ${dir}`);
	else await rm(dir, { recursive: true, force: true });
}

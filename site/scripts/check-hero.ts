/**
 * Runs the full `check:hero` suite with LPT-ordered parallelism:
 *
 *   1. `pictures.ts` runs first as a fast pre-flight (fails immediately on stale pictures unless `--all`).
 *   2. CPU-only simulation checks (heaviest first, 1 at a time since collide/reach/palm spawn their own worker pools)
 *      run in parallel with headless Chrome/WebGPU checks (`--gpu-jobs`, default 2 concurrent).
 *   3. `hero-startup-check.ts` runs alone at the end so CPU/GPU load never skews its startup timing (`STARTUP_BASE`).
 *
 * Holds a single Mac-wide `heavy` slot for the whole run (`scripts/heavy.ts`): every child check inherits it by
 * process lineage without deadlocking or taking extra slots.
 *
 *   bun scripts/check-hero.ts                  # full suite, fail-fast on pictures, run parallel stage, then startup
 *   bun scripts/check-hero.ts --all            # run every check even after a failure and list all failures at the end
 *   bun scripts/check-hero.ts --gpu-jobs 2     # concurrent Chrome/WebGPU checks (default 2)
 *   bun scripts/check-hero.ts --timeout 600    # per-check timeout in seconds (default 600)
 */
import { join } from 'node:path';
import { heavyProcess } from './heavy';

const SITE = join(import.meta.dir, '..');
const arg = (name: string): string | undefined => {
	const i = process.argv.indexOf(`--${name}`);
	return i < 0 ? undefined : process.argv[i + 1];
};
const has = (name: string) => process.argv.includes(`--${name}`);

const ALL = has('all');
const GPU_JOBS = Math.max(1, Number(arg('gpu-jobs') ?? 2));
const TIMEOUT_MS = Math.max(30, Number(arg('timeout') ?? 600)) * 1000;

type Check = { name: string; cmd: string[] };

const PREFLIGHT: Check[] = [
	{ name: 'pictures.ts', cmd: ['bun', 'scripts/pictures.ts'] },
	// Rebuild dist/ so hero-startup-check.ts always serves the freshly rendered first-fire.sim and stills (~0.3 s).
	{ name: 'build', cmd: ['bun', 'gen/build.ts'] },
];

// Heaviest first (LPT): collide, reach and palm each spawn internal worker pools, so 1 CPU job runs at a time.
const CPU_CHECKS: Check[] = [
	{ name: 'hero-collide-check.ts --ratchet', cmd: ['bun', 'scripts/hero-collide-check.ts', '--ratchet'] },
	{ name: 'hero-reach-check.ts --ratchet', cmd: ['bun', 'scripts/hero-reach-check.ts', '--ratchet'] },
	{ name: 'hero-palm-check.ts', cmd: ['bun', 'scripts/hero-palm-check.ts'] },
	{ name: 'hero-bird-check.ts', cmd: ['bun', 'scripts/hero-bird-check.ts'] },
];

// Independent headless Chrome/WebGPU checks (each uses port 0 and PID/mkdtemp-isolated files).
const GPU_CHECKS: Check[] = [
	{ name: 'hero-trample-check.ts --quick', cmd: ['bun', 'scripts/hero-trample-check.ts', '--quick'] },
	{ name: 'hero-wind-check.ts --quick', cmd: ['bun', 'scripts/hero-wind-check.ts', '--quick'] },
	{ name: 'hero-bird-check.ts --render', cmd: ['bun', 'scripts/hero-bird-check.ts', '--render'] },
	{ name: 'hero-state-check.ts', cmd: ['bun', 'scripts/hero-state-check.ts'] },
	{ name: 'hero-same-check.ts', cmd: ['bun', 'scripts/hero-same-check.ts'] },
	{ name: 'hero-rain-check.ts --quick', cmd: ['bun', 'scripts/hero-rain-check.ts', '--quick'] },
	{ name: 'hero-air-check.ts --quick', cmd: ['bun', 'scripts/hero-air-check.ts', '--quick'] },
	{ name: 'hero-select-check.ts --quick', cmd: ['bun', 'scripts/hero-select-check.ts', '--quick'] },
	{ name: 'hero-flash-check.ts --quick', cmd: ['bun', 'scripts/hero-flash-check.ts', '--quick'] },
	{ name: 'hero-hdr-check.ts', cmd: ['bun', 'scripts/hero-hdr-check.ts'] },
	{ name: 'hero-drops-check.ts', cmd: ['bun', 'scripts/hero-drops-check.ts'] },
];

// Timing-sensitive: must run alone with zero background contention.
const SOLO_FINAL: Check = { name: 'hero-startup-check.ts', cmd: ['bun', 'scripts/hero-startup-check.ts'] };

type Result = { name: string; ok: boolean; secs: number; tail: string };

async function runCheck(check: Check): Promise<Result> {
	const t0 = performance.now();
	const p = Bun.spawn(check.cmd, { cwd: SITE, stdout: 'pipe', stderr: 'pipe', env: process.env });
	let timedOut = false;
	const timer = setTimeout(() => {
		timedOut = true;
		p.kill();
	}, TIMEOUT_MS);
	const [out, err, code] = await Promise.all([new Response(p.stdout).text(), new Response(p.stderr).text(), p.exited]);
	clearTimeout(timer);
	const secs = (performance.now() - t0) / 1000;
	const combined = `${out}\n${err}`.trim();
	if (code === 0 && !timedOut) {
		console.log(`ok   ${check.name} (${secs.toFixed(1)} s)`);
		return { name: check.name, ok: true, secs, tail: '' };
	}
	const tail = combined.split('\n').slice(-25).join('\n');
	const why = timedOut ? `timed out after ${(TIMEOUT_MS / 1000).toFixed(0)} s` : `exit ${code}`;
	console.error(`FAIL ${check.name} (${why}, ${secs.toFixed(1)} s)\n${tail}`);
	return { name: check.name, ok: false, secs, tail };
}

async function runPool(checks: readonly Check[], concurrency: number, stop: () => boolean, onFail: (r: Result) => void): Promise<void> {
	let next = 0;
	const worker = async () => {
		while (next < checks.length && !stop()) {
			const c = checks[next++];
			const r = await runCheck(c);
			if (!r.ok) onFail(r);
		}
	};
	await Promise.all(Array.from({ length: Math.min(concurrency, checks.length) }, worker));
}

await heavyProcess('check-hero');

const t0 = performance.now();
const failures: Result[] = [];
const stop = () => !ALL && failures.length > 0;
const onFail = (r: Result) => {
	failures.push(r);
};

// 1. Fast pre-flight (pictures staleness + fresh dist/ build).
for (const c of PREFLIGHT) {
	if (stop()) break;
	const r = await runCheck(c);
	if (!r.ok) onFail(r);
}

// 2. Parallel CPU + GPU pools.
if (!stop()) {
	await Promise.all([
		runPool(CPU_CHECKS, 1, stop, onFail),
		runPool(GPU_CHECKS, GPU_JOBS, stop, onFail),
	]);
}

// 3. Solo timing-sensitive startup check.
if (!stop()) {
	const fin = await runCheck(SOLO_FINAL);
	if (!fin.ok) onFail(fin);
}

const totalS = (performance.now() - t0) / 1000;
if (failures.length > 0) {
	console.error(`check:hero FAILED (${failures.length} check(s) failed in ${totalS.toFixed(1)} s): ${failures.map((f) => f.name).join(', ')}`);
	process.exit(1);
}
console.log(`check:hero PASS (${PREFLIGHT.length + CPU_CHECKS.length + GPU_CHECKS.length + 1} checks in ${totalS.toFixed(1)} s, gpu-jobs=${GPU_JOBS})`);

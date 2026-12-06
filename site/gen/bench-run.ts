#!/usr/bin/env bun
/**
 * Proper alternating A/B incremental build benchmark runner: current `blaze` vs `cargo`.
 *
 * Used both locally (on Apple Silicon Mac) and in CI (`.github/workflows/bench.yaml`) to produce
 * `site/gen/benchmarks.json` — the single source of truth for the landing page's speed charts.
 *
 * Methodology:
 * - Warm up both `blaze build` and `cargo build` once per project before timing.
 * - Alternate `blaze` and `cargo` across N trials (default 5) on the same real function-body edit
 *   (changing a live statement inside `fn main`, never a comment), taking the median wall time
 *   and median peak RSS (`/usr/bin/time -l` on macOS, `/usr/bin/time -v` on Linux).
 * - Always restores modified files in `finally`.
 *
 * Usage:
 *   bun site/gen/bench-run.ts [--dir /tmp/blaze-bench-probe] [--trials 5] [--out site/gen/benchmarks.json]
 */
import { existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import os from 'node:os';
import path from 'node:path';

type ProjectSpec = {
	name: string;
	repo: string;
	editFile: string;
	/** Anchor line (regex) whose opening `{` receives a live statement mutation on each trial. */
	fnAnchor: RegExp;
};

type Measurement = {
	wall_ms: number;
	rss_mb: number;
};

type BenchRow = {
	project: string;
	repo: string;
	commit: string;
	cargo_ms: number;
	blaze_ms: number;
	cargo_rss_mb: number;
	blaze_rss_mb: number;
};

type EditKindRow = {
	label: string;
	cargo_ms: number;
	blaze_ms: number;
	cargo_rss_mb: number;
	blaze_rss_mb: number;
};

export type BenchmarksData = {
	date: string;
	machine: string;
	os: string;
	arch: string;
	cores: number;
	load_avg: number;
	trials: number;
	blaze_version: string;
	cargo_version: string;
	edits: BenchRow[];
	edit_kinds: {
		project: string;
		detail: string;
		rows: EditKindRow[];
	};
};

const PROJECTS: ProjectSpec[] = [
	{
		name: 'ripgrep',
		repo: 'BurntSushi/ripgrep',
		editFile: 'crates/core/main.rs',
		fnAnchor: /^fn main\([^)]*\)[^{]*\{/m,
	},
	{
		name: 'fd',
		repo: 'sharkdp/fd',
		editFile: 'src/main.rs',
		fnAnchor: /^fn main\([^)]*\)[^{]*\{/m,
	},
	{
		name: 'just',
		repo: 'casey/just',
		editFile: 'src/main.rs',
		fnAnchor: /^fn main\([^)]*\)[^{]*\{/m,
	},
	{
		name: 'hyperfine',
		repo: 'sharkdp/hyperfine',
		editFile: 'src/main.rs',
		fnAnchor: /^fn main\([^)]*\)[^{]*\{/m,
	},
];

function arg(name: string, fallback: string): string {
	const i = process.argv.indexOf(name);
	return i >= 0 && process.argv[i + 1] ? process.argv[i + 1]! : fallback;
}

function median(xs: number[]): number {
	const s = [...xs].sort((a, b) => a - b);
	const m = Math.floor(s.length / 2);
	return s.length % 2 === 1 ? s[m]! : (s[m - 1]! + s[m]!) / 2;
}

function runSync(cmd: string[], cwd: string, timeoutMs = 180_000): { code: number; stdout: string; stderr: string; elapsedMs: number } {
	const t0 = performance.now();
	const proc = Bun.spawnSync(cmd, {
		cwd,
		stdout: 'pipe',
		stderr: 'pipe',
		timeout: timeoutMs,
	});
	const elapsedMs = performance.now() - t0;
	return {
		code: proc.exitCode ?? 1,
		stdout: new TextDecoder().decode(proc.stdout),
		stderr: new TextDecoder().decode(proc.stderr),
		elapsedMs,
	};
}

function runTimed(cmd: string[], cwd: string, timeoutMs = 180_000): Measurement {
	const isMac = process.platform === 'darwin';
	const wrapped = isMac ? ['/usr/bin/time', '-l', ...cmd] : ['/usr/bin/time', '-v', ...cmd];
	const res = runSync(wrapped, cwd, timeoutMs);
	if (res.code !== 0) {
		throw new Error(`Command failed (${res.code}) in ${cwd}: ${cmd.join(' ')}\n${res.stderr.slice(-800)}`);
	}
	let rssMb = 0;
	if (isMac) {
		const m = /(\d+)\s+maximum resident set size/i.exec(res.stderr);
		if (m) rssMb = Number(m[1]) / (1024 * 1024);
	} else {
		const m = /Maximum resident set size \(kbytes\):\s*(\d+)/i.exec(res.stderr);
		if (m) rssMb = Number(m[1]) / 1024;
	}
	return {
		wall_ms: Math.round(res.elapsedMs * 10) / 10,
		rss_mb: Math.round(rssMb * 10) / 10,
	};
}

function detectMachine(): { machine: string; cores: number } {
	const cores = os.cpus().length;
	if (process.platform === 'darwin') {
		const r = runSync(['sysctl', '-n', 'machdep.cpu.brand_string'], process.cwd(), 5000);
		if (r.code === 0 && r.stdout.trim()) return { machine: r.stdout.trim(), cores };
	}
	return { machine: os.cpus()[0]?.model?.trim() || `${process.platform} ${process.arch}`, cores };
}

function findBlaze(): string {
	const explicit = arg('--blaze', '');
	if (explicit) return explicit;
	const candidates = [
		path.join(os.homedir(), '.blaze/bin/blaze'),
		path.join(os.homedir(), '.cargo/bin/blaze'),
		'blaze',
	];
	for (const c of candidates) {
		if (c === 'blaze' || existsSync(c)) return c;
	}
	throw new Error('Could not find blaze binary; pass --blaze <path>');
}

function ensureRepo(dir: string, spec: ProjectSpec): { repoDir: string; commit: string } {
	const repoDir = path.join(dir, spec.name);
	if (!existsSync(repoDir)) {
		mkdirSync(dir, { recursive: true });
		console.error(`[clone] ${spec.repo} -> ${repoDir}`);
		const r = runSync(['git', 'clone', '--depth', '1', '--quiet', `https://github.com/${spec.repo}`, repoDir], dir, 120_000);
		if (r.code !== 0) throw new Error(`git clone ${spec.repo} failed: ${r.stderr}`);
	}
	const rev = runSync(['git', 'rev-parse', '--short', 'HEAD'], repoDir, 5000);
	return { repoDir, commit: rev.stdout.trim() || 'unknown' };
}

function mutateFunctionBody(filePath: string, original: string, anchor: RegExp, nonce: number) {
	const m = anchor.exec(original);
	if (!m) throw new Error(`Could not find anchor ${anchor} in ${filePath}`);
	const at = m.index + m[0].length;
	const mutated = `${original.slice(0, at)}\n    let _blaze_bench_nonce: usize = std::hint::black_box(${nonce}); let _ = _blaze_bench_nonce;\n${original.slice(at)}`;
	writeFileSync(filePath, mutated);
}

function mutateHelperSig(filePath: string, original: string, trial: number) {
	const ty = trial % 2 === 0 ? 'u32' : 'u64';
	const snippet = `\n#[allow(dead_code)]\nfn __blaze_bench_sig(x: ${ty}) -> ${ty} { x.wrapping_add(${trial}) }\n`;
	writeFileSync(filePath, original + snippet);
}

function benchAlternating(
	repoDir: string,
	trials: number,
	blazeBin: string,
	mutate: ((nonce: number) => void) | null,
): { cargo: Measurement; blaze: Measurement } {
	const cargoWall: number[] = [];
	const cargoRss: number[] = [];
	const blazeWall: number[] = [];
	const blazeRss: number[] = [];

	let nonce = 100;
	for (let i = 0; i < trials; i++) {
		const blazeFirst = i % 2 === 0;
		const order: ('blaze' | 'cargo')[] = blazeFirst ? ['blaze', 'cargo'] : ['cargo', 'blaze'];
		for (const tool of order) {
			if (mutate) mutate(++nonce);
			const m = runTimed(tool === 'blaze' ? [blazeBin, 'build'] : ['cargo', 'build'], repoDir);
			if (tool === 'blaze') {
				blazeWall.push(m.wall_ms);
				blazeRss.push(m.rss_mb);
			} else {
				cargoWall.push(m.wall_ms);
				cargoRss.push(m.rss_mb);
			}
		}
	}

	return {
		cargo: { wall_ms: Math.round(median(cargoWall)), rss_mb: Math.round(median(cargoRss)) },
		blaze: { wall_ms: Math.round(median(blazeWall)), rss_mb: Math.round(median(blazeRss)) },
	};
}

async function main() {
	const dir = path.resolve(arg('--dir', '/tmp/blaze-bench-probe'));
	const trials = Math.max(1, Math.min(15, Number(arg('--trials', '5'))));
	const outPath = path.resolve(arg('--out', 'site/gen/benchmarks.json'));
	const only = arg('--projects', '')
		.split(',')
		.map((s) => s.trim())
		.filter(Boolean);
	const blazeBin = findBlaze();

	const blazeVer = runSync([blazeBin, '--version'], process.cwd(), 10_000).stdout.trim();
	const cargoVer = runSync(['cargo', '--version'], process.cwd(), 10_000).stdout.trim();
	const { machine, cores } = detectMachine();
	const loadAvg = Math.round(os.loadavg()[0]! * 100) / 100;

	console.error(`Benchmarking ${blazeVer} vs ${cargoVer} on ${machine} (${cores} cores, load ${loadAvg}, ${trials} trials)`);

	const selected = only.length ? PROJECTS.filter((p) => only.includes(p.name)) : PROJECTS;
	const edits: BenchRow[] = [];
	let editKinds: BenchmarksData['edit_kinds'] = {
		project: 'ripgrep',
		detail: 'ripgrep workspace',
		rows: [],
	};

	for (const spec of selected) {
		const { repoDir, commit } = ensureRepo(dir, spec);
		const filePath = path.join(repoDir, spec.editFile);
		const original = readFileSync(filePath, 'utf8');
		try {
			console.error(`\n[${spec.name}@${commit}] warming up blaze & cargo...`);
			const warmBlaze = runSync([blazeBin, 'build'], repoDir, 240_000);
			if (warmBlaze.code !== 0) {
				console.error(`[${spec.name}] SKIP: blaze build failed:\n${warmBlaze.stderr.slice(-500)}`);
				continue;
			}
			const warmCargo = runSync(['cargo', 'build'], repoDir, 240_000);
			if (warmCargo.code !== 0) {
				console.error(`[${spec.name}] SKIP: cargo build failed:\n${warmCargo.stderr.slice(-500)}`);
				continue;
			}
			// One warm edit pass before timed trials so both caches have seen an incremental edit.
			mutateFunctionBody(filePath, original, spec.fnAnchor, 1);
			runTimed([blazeBin, 'build'], repoDir);
			mutateFunctionBody(filePath, original, spec.fnAnchor, 2);
			runTimed(['cargo', 'build'], repoDir);

			console.error(`[${spec.name}] running ${trials} alternating trials...`);
			const res = benchAlternating(repoDir, trials, blazeBin, (n) =>
				mutateFunctionBody(filePath, original, spec.fnAnchor, n),
			);
			const ratio = (res.cargo.wall_ms / Math.max(1, res.blaze.wall_ms)).toFixed(1);
			console.error(
				`[${spec.name}] cargo ${res.cargo.wall_ms} ms (${res.cargo.rss_mb} MB) -> blaze ${res.blaze.wall_ms} ms (${res.blaze.rss_mb} MB) [${ratio}x]`,
			);
			edits.push({
				project: spec.name,
				repo: spec.repo,
				commit,
				cargo_ms: res.cargo.wall_ms,
				blaze_ms: res.blaze.wall_ms,
				cargo_rss_mb: res.cargo.rss_mb,
				blaze_rss_mb: res.blaze.rss_mb,
			});

			// Multi-edit-kind breakdown on ripgrep (multi-crate workspace).
			if (spec.name === 'ripgrep') {
				const rows: EditKindRow[] = [
					{
						label: 'Edit a function',
						cargo_ms: res.cargo.wall_ms,
						blaze_ms: res.blaze.wall_ms,
						cargo_rss_mb: res.cargo.rss_mb,
						blaze_rss_mb: res.blaze.rss_mb,
					},
				];

				// 2. Edit a leaf crate used by ripgrep (crates/cli/src/escape.rs)
				const cliFile = path.join(repoDir, 'crates/cli/src/escape.rs');
				if (existsSync(cliFile)) {
					const cliOrig = readFileSync(cliFile, 'utf8');
					try {
						const cliAnchor = /^pub fn escape\([^)]*\)[^{]*\{/m;
						if (cliAnchor.test(cliOrig)) {
							console.error(`[ripgrep] edit kind: library crate fn...`);
							const r = benchAlternating(repoDir, trials, blazeBin, (n) =>
								mutateFunctionBody(cliFile, cliOrig, cliAnchor, n),
							);
							rows.push({
								label: 'Edit a workspace lib',
								cargo_ms: r.cargo.wall_ms,
								blaze_ms: r.blaze.wall_ms,
								cargo_rss_mb: r.cargo.rss_mb,
								blaze_rss_mb: r.blaze.rss_mb,
							});
						}
					} finally {
						writeFileSync(cliFile, cliOrig);
					}
				}

				// 3. Change a signature in crates/core/main.rs
				console.error(`[ripgrep] edit kind: change signature...`);
				const sigRes = benchAlternating(repoDir, trials, blazeBin, (n) =>
					mutateHelperSig(filePath, original, n),
				);
				rows.push({
					label: 'Change a signature',
					cargo_ms: sigRes.cargo.wall_ms,
					blaze_ms: sigRes.blaze.wall_ms,
					cargo_rss_mb: sigRes.cargo.rss_mb,
					blaze_rss_mb: sigRes.blaze.rss_mb,
				});

				// 4. Nothing changed (warm no-op)
				writeFileSync(filePath, original);
				runTimed([blazeBin, 'build'], repoDir);
				runTimed(['cargo', 'build'], repoDir);
				console.error(`[ripgrep] edit kind: nothing changed...`);
				const noopRes = benchAlternating(repoDir, trials, blazeBin, null);
				rows.push({
					label: 'Nothing changed',
					cargo_ms: noopRes.cargo.wall_ms,
					blaze_ms: noopRes.blaze.wall_ms,
					cargo_rss_mb: noopRes.cargo.rss_mb,
					blaze_rss_mb: noopRes.blaze.rss_mb,
				});

				editKinds = {
					project: 'ripgrep',
					detail: `ripgrep@${commit} (10-crate workspace)`,
					rows,
				};
			}
		} finally {
			writeFileSync(filePath, original);
		}
	}

	// Sort slowest cargo first so charts read cleanly top to bottom.
	edits.sort((a, b) => b.cargo_ms - a.cargo_ms);

	const data: BenchmarksData = {
		date: new Date().toISOString().slice(0, 10),
		machine,
		os: process.platform === 'darwin' ? 'macOS' : process.platform,
		arch: process.arch,
		cores,
		load_avg: loadAvg,
		trials,
		blaze_version: blazeVer,
		cargo_version: cargoVer,
		edits,
		edit_kinds: editKinds,
	};

	mkdirSync(path.dirname(outPath), { recursive: true });
	writeFileSync(outPath, JSON.stringify(data, null, '\t') + '\n');
	console.error(`\nWrote ${outPath} (${edits.length} projects, ${editKinds.rows.length} edit kinds)`);
}

main().catch((e) => {
	console.error(String(e));
	process.exit(1);
});

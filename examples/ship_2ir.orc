# Ship Blaze's direct 2-IR pipeline with competing LIR strategies,
# mandatory Bayesian decision-theory priors/probes/stopping, and Bellman fix amortization.
swarm ship_2ir [budget: wall 90m, cpu 6]:

# Agent and run declarations are top-level. Every job declares prior, probe, stop_when, and time ladder.
agent fix_frontend [engine: codex, model: gpt-6.3-astra:low -> gpt-6.3-astra:med @ 10m, lease: crates/blaze-typeck/**, uses: cpu]:
    prompt: "Tighten body lowering and resolve 2-IR typeck mismatches"
    done when: "test -f .swarm/fix_frontend.ok"
    prior: expected = guess(17m, because: "v6 typeck body-lowering sweep took 16m-18m"), p_hang = guess(0.10, because: "codex editing loops stall ~1 in 10 runs")
    probe every 2m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.80 | e_rem > guess(35m, because: "restart with escalated model costs 20m") => abort_and_probe
    at 2m if stage != editing => sample_profile
    at 10m if rate < 2 => escalate
    at 30m => steer("Focus only on blocking diagnostics; skip refactors")
    at 45m => abort

agent fix_lir_a [engine: claude, model: sonnet -> opus @ 12m, lease: crates/blaze-lir/**, uses: cpu]:
    prompt: "Direct LIR lowering strategy A (SSA block-param pass)"
    done when: "test -f .swarm/lir_a.ok"
    prior: expected = guess(14m, because: "SSA block-param refactor measured 14m in prototype"), p_hang = guess(0.12, because: "claude tool loops stall ~1 in 8 runs")
    probe every 2m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.80 => abort_and_probe
    at 2m => sample_profile
    at 12m if rate < 3 => escalate
    at 35m => pivot(fix_lir_b)

agent fix_lir_b [engine: gemini, model: flash -> pro @ 12m, lease: crates/blaze-lir/**, uses: cpu]:
    prompt: "Direct LIR lowering strategy B (region-coalesced pass)"
    done when: "test -f .swarm/lir_b.ok"
    prior: expected = guess(16m, because: "region-coalesced lowering touches more MIR arms"), p_hang = guess(0.12, because: "gemini edit loops stall ~1 in 8 runs")
    probe every 2m: source = stdout_delta, stall_after = 2
    stop_when: p_hang_post >= 0.80 => abort_and_probe
    at 2m => sample_profile
    at 12m if rate < 3 => escalate
    at 40m => abort

race(fix_lir_a, fix_lir_b)

agent neon_bench [engine: neon, model: fast -> deep @ 8m, lease: crates/blaze-emit/**, uses: cpu]:
    prompt: "Verify AArch64 NEON codegen hot loops on 2-IR output"
    done when: "test -f .swarm/neon.ok"
    prior: expected = from_history("blaze_fact_shim_aot"), p_hang = guess(0.08, because: "short bench harness rarely stalls")
    probe every 2m: source = blaze_start, stall_after = 2
    stop_when: p_hang_post >= 0.85 => abort_and_probe
    parallel_when: p_catch = guess(0.25, because: "1 in 4 codegen sweeps caught by NEON microbench"), t_saved = guess(27m, because: "avoids full downstream AOT relink"), c_contention = guess(18s, because: "2-core cap adds ~1% contention"), cores = 2
    at 3m => sample_profile
    at 8m if rate < 2 => escalate
    at 25m => abort

run legacy_aot_probe [cmd: "echo probing legacy_aot mode", reads: crates/blaze-emit/**, writes: .blaze/aot.out, uses: store]:
    prior: expected = from_history("blaze_launcher_aot"), p_hang = guess(0.15, because: "legacy AOT linker probes have heavy tail")
    probe every 1m: source = blaze_start, stall_after = 2
    stop_when: p_hang_post >= 0.80 => abort_and_probe
    at 1m => sample_profile
    at 15m => abort

run build_check [cmd: "echo blaze check --no-verify -p blaze-cli", reads: crates/**, writes: .blaze/check.out, uses: store, after: fix_frontend & (fix_lir_a | fix_lir_b)]:
    prior: from_history("blaze_launcher_aot")
    probe every 1m: source = blaze_start, stall_after = 2
    stop_when: p_hang_post >= 0.80 => abort_and_probe
    at 2m => sample_profile
    at 10m => escalate
    at 25m => abort

run diag_snapshot [cmd: "echo collecting profile snapshot", reads: .blaze/**, writes: .blaze/diag.out, uses: store, on_demand: true]:
    prior: from_history("rules_write_check")
    probe every 30s: source = blaze_profile, stall_after = 2
    stop_when: p_hang_post >= 0.85 => abort_and_probe
    at 1m => sample_profile
    at 5m => abort

fix "buckets_shape_drift":
    symptom: "Buckets offset invariants drifted across sibling crates"
    five_whys: ["manual offset math duplicated across call sites", "no single canonical SoA shape header"]
    sibling_sites: measured(2, from: "blaze query callers Buckets::offset")
    t_recur: guess(15m, because: "average debug + retest cycle per sibling failure")
    gamma: 0.9
    option patch [kind: Patch, t_now: guess(2m, because: "single-site bounds guard"), eliminates_class: false]
    option structural [kind: StructuralDry, t_now: guess(8m, because: "unify shared shape header across all callers"), eliminates_class: true]

on fact(forbid(key, mode)) => cancel_matching(key, mode)
on fact(perf_regression(target)) => steer(neon_bench, "Investigate regression")
on fact(need_diag(node)) => spawn diag_snapshot

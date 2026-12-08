# Ship Blaze's direct 2-IR pipeline with competing LIR strategies.
swarm ship_2ir [budget: wall 90m, cpu 6]:

# Agent and run declarations are top-level. Their ladders are indented.
agent fix_frontend [engine: codex, model: gpt-6.2-sol:low -> gpt-6.2-sol:med @ 10m, lease: crates/blaze-typeck/**, uses: cpu]:
    prompt: "Tighten body lowering and resolve 2-IR typeck mismatches"
    done when: "test -f .swarm/fix_frontend.ok"
    at 2m if stage != editing => sample_profile
    at 10m if rate < 2 => escalate
    at 30m => steer("Focus only on blocking diagnostics; skip refactors")
    at 45m => abort

agent fix_lir_a [engine: claude, model: sonnet -> opus @ 12m, lease: crates/blaze-lir/**, uses: cpu]:
    prompt: "Direct LIR lowering strategy A (SSA block-param pass)"
    done when: "test -f .swarm/lir_a.ok"
    at 2m => sample_profile
    at 12m if rate < 3 => escalate
    at 35m => pivot(fix_lir_b)

agent fix_lir_b [engine: gemini, model: flash -> pro @ 12m, lease: crates/blaze-lir/**, uses: cpu]:
    prompt: "Direct LIR lowering strategy B (region-coalesced pass)"
    done when: "test -f .swarm/lir_b.ok"
    at 2m => sample_profile
    at 12m if rate < 3 => escalate
    at 40m => abort

race(fix_lir_a, fix_lir_b)

agent neon_bench [engine: neon, model: fast -> deep @ 8m, lease: crates/blaze-emit/**, uses: cpu]:
    prompt: "Verify AArch64 NEON codegen hot loops on 2-IR output"
    done when: "test -f .swarm/neon.ok"
    at 3m => sample_profile
    at 8m if rate < 2 => escalate
    at 25m => abort

run legacy_aot_probe [cmd: "echo probing legacy_aot mode", reads: crates/blaze-emit/**, writes: .blaze/aot.out, uses: store]:
    at 1m => sample_profile
    at 15m => abort

run build_check [cmd: "echo blaze check --no-verify -p blaze-cli", reads: crates/**, writes: .blaze/check.out, uses: store, after: fix_frontend & (fix_lir_a | fix_lir_b)]:
    at 2m => sample_profile
    at 10m => escalate
    at 25m => abort

run diag_snapshot [cmd: "echo collecting profile snapshot", reads: .blaze/**, writes: .blaze/diag.out, uses: store, on_demand: true]:
    at 1m => sample_profile
    at 5m => abort

on fact(forbid(key, mode)) => cancel_matching(key, mode)
on fact(perf_regression(target)) => steer(neon_bench, "Investigate regression")
on fact(need_diag(node)) => spawn diag_snapshot

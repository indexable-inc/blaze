---
status: plan
summary: "Operational 4-stage full-send speed playbook once HC13 turns green: fn/crate perfladder curriculum, leaf-first 245-crate convergence, Stage-0..4 self-host budgets (<100 ms 1-edit, 10-60 s cold), top-500 corpus ratchet, .blaze/profile.txt decision tree, and paired AB/BA zero-regression gating."
date: 2026-12-17
phase: partial
built: [scripts/src/bin/perfladder.rs, scripts/src/bin/tasks.rs, scripts/src/bin/bootstrap_fixpoint.rs, scripts/src/bin/corpus.rs]
unbuilt: [tools/orc/kpis.tab]
---

# Full-send speed playbook

## Today

- `scripts/src/bin/perfladder.rs` measures scaling and paired performance. `scripts/src/bin/tasks.rs` manages a dependency queue.
- `scripts/src/bin/bootstrap_fixpoint.rs` compares Stage-2 and Stage-3 executables. `scripts/src/bin/corpus.rs` selects the top N crates and groups failures.
- Not built: The HC13 rollout adds the function and crate curricula, workspace convergence, Stage-0 through Stage-4 verification, staged corpus curriculum and fix queue, swarm automation and the merge gate backed by `tools/orc/kpis.tab`.

## 4-stage curriculum ladder

Once HC13 is green, run stages 1 → 2 → 3 → 4 in order. Advance only when the cheaper stage is green, including its regression checks. On failure, reduce to the cheapest reproducer, fix it and restart at Stage 1 on the new tree.

| Stage | Command | Exit criteria |
| --- | --- | --- |
| 1 — Easy-fn → Hard-fn | `perfladder --suite fn-curriculum` | F0–F6 pass in a `<5 s` inner loop. Repartition identical items across files and crates. Cost must follow changed items and dependents, independent of layout. Require `α̂ <= 1.15` on per-body/per-item hot paths and `O(1)` bytes hashed and outlined per item. |
| 2 — Easy-crate → Hard-crate | `perfladder --suite crate-curriculum` then `tasks converge` | C0–C5 pass, then all 245 workspace crates pass. Fix the failing leaf with the fewest dependencies first. Requeue dependents as their prerequisites turn green. |
| 3 — Self-host | `bootstrap_fixpoint` then `scripts --bin smoke` | Build Stage-0 → Stage-1 → Stage-2 → Stage-3 → Stage-4. Require byte-identical Stage-2/3/4 executables, both time budgets below and a passing exact-tree Mac smoke. Quote its output starting with `blaze-smoke 2`. |
| 4 — Ecosystem | `corpus --top 500` | Pin versions and use default `curriculum` ordering. Advance each crate through `check -> build -> test`. Use Pareto triage on fix-queue.json by distinct crates blocked per cluster. Fix the largest blast radius first, replay affected crates and confirm the full sweep clears the performance and RSS gates. |

Run each group from the repository root on the Mac after checking the previous row. These are the planned post-HC13 invocations. Set `$SEED_BLAZE` and `$RELEASE_BLAZE` to the absolute paths of the seed and release compilers. Set `$FIXPOINT_WORK` and `$SMOKE_DIR` to absolute paths for separate fresh directories. Measure the default JIT path separately from the fixpoint bundle.

```sh
set -e
# 1
blaze run -q -p scripts --bin perfladder -- --suite fn-curriculum

# 2
blaze run -q -p scripts --bin perfladder -- --suite crate-curriculum
blaze run -q -p scripts --bin tasks -- converge

# 3
blaze run -q -p scripts --bin bootstrap_fixpoint -- "{\"command\":\"verify\",\"blaze\":\"$SEED_BLAZE\",\"work\":\"$FIXPOINT_WORK\",\"build_mode\":\"bundle\"}"
blaze run -q -p scripts --bin smoke -- "{\"blaze\":\"$RELEASE_BLAZE\",\"work\":\"$SMOKE_DIR\"}"
# Expected stdout header: blaze-smoke 2

# 4
blaze run -q -p scripts --bin corpus -- --top 500
```

## Self-host budgets

🔅 **One warm edit, <100 ms.** Start at the save of one function body. Stop when the running guest visibly produces the verified new output. Keep the session and store warm.

| Work | Budget |
| --- | --- |
| Parse / lex | <5 ms |
| ZIR / scope | <10 ms |
| Typeck / borrow | <20 ms |
| LIR + JIT | <15 ms |
| Store / metadata | <10 ms |
| Slot-patch / launch | <10 ms |
| Safety margin | 30 ms |
| Total | <100 ms |

🧊 **Cold self-build, 10–60 s.** Time invocation through first useful output with default lazy JIT + PGO. These are planning allocations along the critical path. Count overlapping wall time once.

| Work | Target |
| --- | --- |
| Front-end parse / scope / ZIR | 2–12 s |
| Typeck / borrow | 4–24 s |
| LIR + Tier-0 JIT codegen | 2–14 s |
| Store / metadata I/O | 1–6 s |
| Launch / first useful output | 1–4 s |
| Total | 10–60 s |

For both runs record tree digest, compiler hash, cache state, host and worker count. Report p50 and tail latency (p95) across repetitions. Time output-to-exit separately. Give standalone `--bundle` and AOT export their own results.

## .blaze/profile.txt fast diagnostic decision tree

Compare matched runs. Start with the first matching symptom, change one cause and replay the same input.

| Symptom | Likely cause | First check | Structural fix |
| --- | --- | --- | --- |
| `entries > planned` or repeated recomputation | Key instability | Diff keys for the same unchanged item. Look for a non-item-relative span, ambient path or unnormalized input. | Use item-relative spans, remove ambient paths and normalize inputs before hashing. |
| <50% core utilization across workers | Serial barrier / lock contention | Compare ready work with idle spans. Look for fixed wavefronts, a global lock or a phase barrier. | Wake successors on the last dependency with a Kahn forward-wake DAG. Schedule LPT heaviest-first and shard contended state. |
| High single-item `self_cpu_ns` | O(N²) loop / missing cutoff | Count visits per node and sample the hottest frame for repeated uncached walks. | Index or cache shared results, bound the pass with an explicit limit and gate it with `perfladder`. |
| High peak RSS | Struct padding / retained arena | Inspect hot struct size × live count, crate-scoped bump frames and scratch surviving task completion. | Shrink layouts, split hot fields into `Soa<C>` and release scratch with each per-task frame. |
| `α̂ > 1.35` or `> 1.15` on per-body/per-item hot paths | Algorithmic scaling bug | Sweep input sizes with `perfladder scale --fail-superlinear` and isolate the pass whose work grows superlinearly. | Replace the algorithm and rerun the same size sweep. Enforce the stricter 1.15 hot-path limit separately. |

```sh
blaze run -q -p scripts --bin perfladder -- scale --stressor cfg-borrow --sizes 10,32,100 --fail-superlinear
```

## Zero-regression ratchet

1. Pair baseline A with candidate B on the same host, input, cache state and worker count. Interleave AB and BA pairs to cancel order effects from thermal throttling and drift. For `swarm -- ab`, set `$REV_A` and `$REV_B` to revision IDs, `$PAIRS` to the pair count and `$CMD` to the shell command. For `perfladder ab`, set `$BASELINE_COMPILER` and `$CANDIDATE_COMPILER` to local compiler binary paths.

   ```sh
   blaze run -q -p scripts --bin swarm -- ab --rev-a "$REV_A" --rev-b "$REV_B" --pairs "$PAIRS" --cmd "$CMD"
   blaze run -q -p scripts --bin perfladder -- ab --baseline "$BASELINE_COMPILER" --candidate "$CANDIDATE_COMPILER" --stressor cfg-borrow --record-kpi
   ```

2. Report paired deltas and `BF10`, the evidence for a revision effect relative to no effect under the paired design. Record every run in `tools/orc/kpis.tab` via `scripts --bin swarm -- kpi record` or `perfladder --record-kpi`. Run `scripts --bin swarm -- kpi report` and investigate BOCPD changepoints before accepting a baseline.
3. Compute each matched regression as `100 × (B / A − 1)`. Automatically block merge on any condition below. A gain elsewhere cannot offset a failure.

| Signal | Hard block |
| --- | --- |
| Functionality | Any `PASS -> FAIL` at any curriculum stage or on any corpus crate |
| Latency | `>15%` increase in either p50 or tail latency |
| Memory | `>25%` increase in peak RSS |

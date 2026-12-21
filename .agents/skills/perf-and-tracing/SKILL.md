---
name: perf-and-tracing
description: Load when a command slows down, a build appears stuck or a change needs a performance comparison.
---

# Measure the bottleneck

Profile any compiler phase or command over five seconds, or over 100 ms warm.
On the Mac, run `sample <pid> 8` on the compiler process itself.
For short phases repeat the workload during capture. Record whether the sample covers startup, compilation or cleanup.
Check progress without killing a busy build. Stop only with evidence of a stall, such as sustained idle workers and unchanged stacks.
Keep the [per-test watchdog](../build-and-test/SKILL.md) separate.

## Native compiler

Add `--stats` to the command that showed the slowdown. Save both output streams.
For `blaze build`, compare `bzfn_hits`, `functions_lowered` and `functions_emitted` across a cold run, a repeat and a single edit.
Keep `--function-map` off when measuring cache reuse. It disables a cache path in [build_cmd.zig](../../../compiler/src/cli/build_cmd.zig).
Start with the frame with the most self time. Repeat the profile after each change.

## Compare revisions

Alternate baseline and candidate, then reverse the order. Hold host, workload, worker count and cache state fixed.
Report paired timings and the work counter that explains the difference. Separate cold, unchanged and edited runs.
For per-item work, hold item size fixed and compare 10 and 100 items.
Require a scaling exponent at most 1.15 and constant bytes hashed and outlined per item.

For the older Rust toolchain, select a stressor in [perfladder.rs](../../../scripts/src/bin/perfladder.rs).
For example, measure borrow checking with
`blaze run -q -p scripts --bin perfladder -- scale --stressor cfg-borrow --sizes 10,32,100`.
Check the exponent yourself. The curriculum threshold of 1.35 is looser than the per-item limit.

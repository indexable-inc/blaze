---
name: testing
description: Load when adding regression tests, simulation cases or checks for recovery after failure.
---

# Choose a test

State the property in terms of observable results. Prove it in the type or contract where possible.
For a regression, show the smallest failing input before the fix and repeat it afterward.
Include a nearby valid case when rejecting invalid input.

## Native compiler

Check suite discovery in [build.zig](../../../compiler/build.zig).
Register correctness suites through `compiler/src/all_tests.zig` and hardware tests through `compiler/src/bench_tests.zig`.
Keep the direct import of `sema/lower.zig` so discovery survives narrow filters.
For a command or code generation change, follow `compiler/src/e2e_tests.zig`.
Assert exit status and output from a program that reaches the changed path.
Use the [focused test and count check](../build-and-test/SKILL.md).

## Rust runtime and older compiler

Use `crates/blaze-sim` for concurrent, durable or deleting code.
Make the schedule, clock and faults depend only on the replay tape.
Start with tiny capacities so a short case crosses a split, rollover or eviction.
Check invariants after each operation and after recovery.

| Inject | Require |
| --- | --- |
| Short write, failed sync or full disk | Readers see no partial batch. |
| Crash around rename or directory sync | Every file named by the recovered manifest exists and is intact. |
| Crash between commit and cursor advance | Each input is accounted for exactly once. |
| Deletion while a reader holds a pin | All protected files survive. |
| Switch at each atomic operation | No update disappears. Test persistence separately. |

Remove one safeguard in a test control and require a counterexample within the case budget.
Replay the reported `BLAZE_SIM_TAPE` and save the minimized case as a regression.
For cached state, compare restored output byte for byte with fresh output.

For a Linux kernel wait, follow [filtered.rs](../../../crates/blaze-core/src/wait/filtered.rs).
Register cases with `take_over` and bound each child with `run`. Fail on `Ended::Hung`.
The marked child must finish under the sandbox filter. The unmarked control must fail naming `io_uring_setup`.

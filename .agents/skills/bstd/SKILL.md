---
name: bstd
description: Rust drivers, memory ownership, input validation, shared records or simulation tests.
---

# Drivers and waits

- [blaze-core](../../../crates/blaze-core/src/lib.rs) advances each durability `Effect` on its `Completion`. Preserve pending publication and cleanup across errors.
- One budget for retries and nested searches. Report a stall if blocked without an owned pending operation or future deadline.
- Keep one absolute [Deadline](../../../crates/blaze-core/src/wait.rs) across interrupts and spurious wakes. Distinguish timeout from clock failure. Drop thread-local borrows and guards before fibers can switch threads.
- Record direct macOS libSystem imports and reasons in the [ratchet](../../../tools/ratchets/blaze-sys-libsystem.txt). Exclude dynamic lookups. Test that required private symbols resolve.

## Files and paths

- [Path](../../../crates/blaze-std/src/path.rs) is relative: no root, `..` or `.`. [Dir](../../../crates/blaze-std/src/fs.rs) is the authority, handed in from `main`, narrowed by `read_only`, `flat`, `subdir`, `quota`. No current directory exists. `Dir` itself lists the directory, never `"."`.
- `using dir: &Dir<ReadOnly>` keeps a call short and the signature honest. Never `std::fs`, `std::path`, `impl AsRef<Path>` or a real-disk default behind a trait. Tests hand in the simulation's `Dir`.

## Ownership and input

- [cap::Vec](../../../crates/blaze-own/src/cap.rs) stores no allocator. Keep its growth allocator through element destruction, including `?`. Across helpers use `BrandedAlloc::scope` with `BrandedVec`. Check bounds separately.
- [RelPath::parse](../../../crates/blaze-std/src/safety.rs) checks spelling only. Block symlink traversal during extraction. Transport URLs via `as_str()` since display redacts fields. Escape markup separately.
- Before growth pass minimum encoded element size to [WireSlice::checked_reserve_count](../../../crates/blaze-std/src/safety/wire.rs). Bound recursion with `Depth<MAX>`.

## Shared records

One verified handle for bytes and summary. Keep root-relative paths and item-relative `RelSpan` until rendering.
Merge parallel results in input order. Sort unordered entries. Compare fresh and restored bytes across checkout roots.

## Simulation tests

Drive production effects with [Sim](../../../crates/blaze-core/src/sim.rs). [blaze-sim](../../../crates/blaze-sim/) tape controls schedule, time and faults. Force rollover with tiny capacities. Check each step and recovery after losing unsynced writes.

- Short write, failed sync or full disk → no partial batch visible.
- Crash around rename or directory sync → every recovered manifest file intact.
- Crash between commit and cursor advance → each input counted once.
- Delete under a reader pin → protected files survive.
- Switch at every atomic operation → no lost update. Test persistence separately.

Disable one safeguard in a control. Require a counterexample within budget. Replay `BLAZE_SIM_TAPE` and retain a minimized regression.

Linux kernel waits follow [filtered.rs](../../../crates/blaze-core/src/wait/filtered.rs). Register with `take_over`, bound children with `run`, fail on `Ended::Hung`. Under the sandbox filter the marked child must finish and the unmarked control must fail naming `io_uring_setup`.

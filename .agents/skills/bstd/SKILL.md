---
name: bstd
description: New bstd API, Rust drivers, files and paths, memory ownership, input validation, shared records or simulation tests.
---

# Shape a new call

Give common work one short call that a model would guess and that is also the fast and safe one. First look for the idea in [homes](../../../tools/homes.txt) and extend that home. What decides between designs: [one standard library](../../../docs/philosophy.md#4-one-standard-library-that-people-enjoy).

## Text with holes

Run `blaze test crates/blaze-text/template` for the constant parser of fixed parts and format options. It shares source with blaze-text and needs no output driver. Compiler selection and borrowed values have separate [native tests](../../../compiler/src/rust/tests/ownership.zig).

## Drivers and waits

- [blaze-core](../../../crates/blaze-core/src/lib.rs) advances each durability `Effect` on its `Completion`. Keep pending publication and cleanup across errors.
- Give retries and nested searches one shared budget. Report a stall when something is blocked without an owned pending operation or a future deadline.
- Keep one absolute [Deadline](../../../crates/blaze-core/src/wait.rs) across interrupts and spurious wakes. Tell a timeout from a clock failure. Drop thread-local borrows and guards before a fiber can switch threads.
- Record each direct macOS libSystem import and its reason in the [ratchet](../../../tools/ratchets/blaze-sys-libsystem.txt). Leave out dynamic lookups. Test that required private symbols resolve.

## Files and paths

- [Path](../../../crates/blaze-std/src/path.rs) is relative: no root, `..` or `.`. [Dir](../../../crates/blaze-std/src/fs.rs) is the authority, handed in from `main` and narrowed by `read_only`, `flat`, `subdir`, `quota`. There is no current directory. List a directory through its `Dir`, never through `"."`.
- Take `using dir: &Dir<ReadOnly>`: the call stays short and the signature honest. Never use `std::fs`, `std::path`, `impl AsRef<Path>` or a real-disk default behind a trait. Tests hand in the simulation's `Dir`.

## Ownership and input

- Use a [Pool](../../../docs/plan/design/pools-and-links.md) where you would write an index into a Vec. Store links as `Id<T>`.

- [cap::Vec](../../../crates/blaze-own/src/cap.rs) stores no allocator. Keep its growth allocator alive until its elements are destroyed, also when `?` returns. Across helpers use `BrandedAlloc::scope` with `BrandedVec`. Check bounds separately.
- [RelPath::parse](../../../crates/blaze-std/src/safety.rs) checks spelling only. Block symlink traversal during extraction. Send a URL as `as_str()`, since its display redacts fields. Escape markup separately.
- Before growth pass the minimum encoded element size to [WireSlice::checked_reserve_count](../../../crates/blaze-std/src/safety/wire.rs). Bound recursion with `Depth<MAX>`.

## Shared records

Use one verified handle for bytes and summary. Keep root-relative paths and item-relative `RelSpan` until rendering.
Merge parallel results in input order. Sort unordered entries. Compare fresh and restored bytes across checkout roots.

## Simulation tests

Drive production effects with [Sim](../../../crates/blaze-core/src/sim.rs). The [blaze-sim](../../../crates/blaze-sim/) tape controls schedule, time and faults. Force rollover with tiny capacities. Check each step, and check recovery after unsynced writes are lost.

- Short write, failed sync or full disk → no partial batch visible.
- Crash around rename or directory sync → every recovered manifest file intact.
- Crash between commit and cursor advance → each input counted once.
- Delete under a reader pin → protected files survive.
- Switch at every atomic operation → no lost update. Test persistence separately.

Prove that the test can fail: disable one safeguard in a control and require a counterexample within budget. Replay it with `BLAZE_SIM_TAPE` and keep a minimized regression.

Linux kernel waits follow [filtered.rs](../../../crates/blaze-core/src/wait/filtered.rs). Register with `take_over`, bound children with `run`, fail on `Ended::Hung`. Under the sandbox filter the marked child must finish, and the unmarked control must fail and name `io_uring_setup`.

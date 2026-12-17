---
status: plan
summary: "Five post-compile-loop PL proposals for the 2040 frontier require human sign-off before implementation."
date: 2026-12-17
phase: unstarted
---
# Future PL Design Proposals Requiring Human Sign-Off

These are 2040 frontier proposals for after the compile loop is complete.
Do not implement them autonomously without human review and explicit sign-off.

## 1. Memory-Space Type Parameters (`Vec<T, Space: MemSpace = Host>`) vs. `T in r` Syntax

We rejected `T in gpu` because it overloads `in` alongside `for x in iter` and
contravariant `in T`. It also obscures what lives where. A CPU can hold a
`{ptr, len}` handle while the elements reside in VRAM.

Let the optional space parameter describe the backing memory. Default to
`Host: CpuAccess`. Model device memory with `Vram: GpuAccess`, zero-copy Apple
Silicon memory with `Unified: CpuAccess + GpuAccess`, and RDMA memory with
`Remote`. Require `using gpu: Device<'_>` for borrow-checked `gpu.parallel(...)`.

**Open questions**

- How should `CpuAccess`, `GpuAccess`, and `DmaCapable` relate?
- Can `&[T]` preserve the space, or should views use `Slice<T, S>`?
- Should regions also use type parameters, retiring `T in r` to remove this overload?

## 2. First-Class Incremental / Reactive Queries (`query fn`)

Make `query fn` a primitive for deterministic memoization of pure `/ {}` functions.
Track the inputs and subqueries each call reads so compilers, UIs, CAD tools,
and build systems can reuse results while those dependencies remain unchanged.

**Open questions**

- When may eviction or garbage collection reclaim results and dependency records?
- Should cycles return `CycleError`, or may a query declare a fixed-point computation?
- Which `region` owns cached values, and who supplies `using alloc` when a result outlives its caller?

## 3. Durable Regions (Orthogonal Persistence)

Let a `Durable` region hold typed `Soa`, `Map`, and `Vec` values across restarts.
Recover committed state after a crash. Use `SchemaHash` to detect changes and
`#[blaze::reflect]` to derive automatic migrations for compatible schemas.

**Open questions**

- Where does a transaction opened by `with tx = db.begin()` commit or roll back?
- Which writes may tear on a crash in `blaze-sim`, and which states may recovery expose?
- When a schema drops or splits a field, which migration hooks must the author supply?

## 4. Native Reverse-Mode Autodiff on Pure `/ {}` Functions

Lower `grad(f)` directly in LIR for pure `/ {}` functions over SoA data and
regions. Physics, CAD, rendering, and ML code could compute gradients without
an external graph-tracing framework.

**Open questions**

- Who supplies `using alloc` for the tape, and when can the reverse pass release it?
- How should `#[blaze::adjoint]` declare a custom adjoint?
- Which branch decisions and loop states should the compiler save or recompute at checkpoints?

## 5. Deterministic Live Migration of Running Actors (`machine` + Tier-1 SFI)

Freeze a `machine` actor at a `#[blaze::hot_loop]` safepoint. Transfer its typed
state struct and verified Tier-1 SFI code digest to another node. Verify the
matching code there and resume mid-loop at native speed.

**Open questions**

- How should the wire format represent open handles and capabilities for `tcp.rebind` or `BlockVolume` reattachment?
- How should AArch64 and x86-64 normalize live safepoint state for deterministic migration in either direction?
- What security attestation must each node provide before state and authority transfer?

## Open Ergonomic Follow-Ups

If region placement (`T in r`) and variance (`in T`) coexist, how should the
grammar disambiguate `in`? Choose between `cov T`/`contra T`/`inv T` and
`out`/`in`/`inv`, or move region placement to `T @ r`. Require human sign-off
before syntax freezes.

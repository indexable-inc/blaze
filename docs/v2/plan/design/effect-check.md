---
status: plan
summary: The effect check on the item layer. A fifth effect word, `state`, is decided by one primitive (a shared pointer made mutable: `UnsafeCell::get`'s body), plus mutable or interior-mutable statics, thread-locals and integer-made pointers. A reach walk over blaze-body records which parameter's memory each mutation lands in. Summaries are computed bottom-up over the call graph's strongly connected components and keyed per instance (`EffectSummary`, tag 29). `pure` is the row `panic, alloc, diverge`. Three checks: a declared `expect(..)` is exact, the legacy marks are bounds, and a closure passed to a `#[blaze::pure] F` parameter is checked at the call. This is what replaces bstd Memo's `Immutable`.
date: 2026-11-27
unbuilt: crates/blaze-effects (written, not compiled), the `blaze check` hook (crates/blaze-ladder/src/front2/check.rs), the `EffectFacts` adapter over the checked record
---
# The effect check

**What.** Every body instance gets one summary: which of `panic`, `alloc`, `block`, `diverge`
and `state` it can have through every call it makes. Each word comes with a witness, which is
the site that has it and, for a call, the callee whose summary has it. A refusal therefore
prints the chain down to the primitive. The summary is checked against what the item declares,
and a closure is checked against the row its parameter demands.

**Why.** A shared memo (class 6 of the 2026-11-27 cleanup, shared-memo.md) needs its compute to
be a function of its key. The owner's word (2026-11-27 15:01) is that purity is an effect in the
function type, assertable of a `Fn` the way `alloc` is. The interim auto trait `Immutable`
refuses `&mut` and every `UnsafeCell` by type, so it refuses `&Records` and needs a hatch. It
also misses a `static` atomic.

## The fifth word

`state` means the body reads or writes memory it was not handed exclusively. The primitives, all
read off blaze-body's one body (`Verified`), are:

1. a cast or transmute of a shared pointer (`&T`, `*const T`) to a mutable one (`*mut T`,
   `&mut T`). This is the body of `UnsafeCell::get`, so every `Cell`, `RefCell`, `OnceCell`,
   atomic and lock is caught with no type named;
2. the address of a `static mut` or of a `static` that is not `Freeze` (a frozen static is plain
   data);
3. a thread-local's address;
4. a pointer made from an integer (`from_exposed_addr`, or a transmute to a pointer or between
   two types that may hold pointers);
5. a call the check cannot see (an unknown foreign function, a fn pointer or `dyn` with no row,
   inline assembly, a generic's method whose bound has no row). Such a call has every word.

One word covers reads and writes together. The split into `mutate` and `observe` loses, because
`UnsafeCell::get` hands out one `*mut` for both and a read of shared mutable memory is just as
unrepeatable as a write.

**Whose memory.** The walk (crates/blaze-effects/src/scan.rs) gives each local a set of pointer
facts. A fact is either a local of the body, or memory reached from a root (parameter `j`, or
global) by `Excl` hops (`&mut`, `Box`) or `Shared` hops (`&T`, raw). A pointer is made in one of
three ways, each with its own fact:

- a borrow makes an exact pointer;
- a parameter's own value is `Whole`;
- a pointer loaded from memory is `Opaque`, and its hop is its slot's type (Rust's typing says
  a `&mut` slot only holds exclusive pointers).

The fixpoint is flow-insensitive over a finite domain.

The first primitive's `state` lands where its source pointed:

- in a local of the body: owned, so not `state`;
- in global memory: `state`;
- through parameter `j` by hops `m`: recorded as `via (j, m)`.

At a call, a callee's `via (i, m)` maps through what argument `i` reaches.

**The root's judgement** (check.rs `judge`): `via (j, m)` is `state` when `m` joined with
parameter `j`'s own hop is `Shared`. So:

- `fn bump(c: &Cell<u32>)` has `state`;
- `fn bump(c: &mut Cell<u32>)` does not: the cell is the caller's to hand over, and the
  signature says so;
- a closure's environment is parameter 0, `&Self` for `Fn`, so a captured `&RefCell` that is
  mutated is `state`.

An `Allocator` impl's methods are taken without their `state`: a frame's bump pointer is the
allocator's bookkeeping, and what the call does to its caller is `alloc`.

**Not seen.** A write through a raw pointer read out of a parameter counts as the parameter's
owned memory (a `Vec`'s buffer). So unsafe code that shares raw memory without an `UnsafeCell`
is not caught. Nor is a write through a captured `&mut`, which is exclusive, hence not `state`
(Memo keeps `F: FnOnce`, so a compute cannot be called twice to see it).

## Rows and marks

- **`pure` is `EffectSet::PURE_BOUND`: `panic, alloc, diverge`. Never `state` or `block`.** A
  memo keeps a pure call's result, so the call must read and write nothing another call sees and
  wait on nothing outside itself. It may allocate, may panic (no result is kept for a panicked
  call) and may diverge. `diverge` is allowed because no loop is proved to end yet, and refusing
  it would refuse every loop.
- `#[blaze::expect(..)]` on an item is exact (`check_exact_effects`): a word the body has and
  the list lacks is an error, and so is a stale word.
- `pure`, `noalloc`, `nopanic` and `nonblocking` are bounds, and several marks intersect.
- On a type parameter, `#[blaze::pure] F` or `#[blaze::expect(alloc, panic)] F` is the row the
  value passed for `F` must keep. This spelling is inert under rustc. The type-position form
  `F: FnOnce(&K) -> V expect(alloc, panic)` (and `pure`) is the same row and parses once the
  front end reads it.
- A call of `F` inside the generic body takes `F`'s row, or every word when `F` has no row.

## Summary, keys, needs

`scan` turns one body into its own words, its `via`s, and each call's target with argument
substitutions. `Solver` (solve.rs) walks Tarjan on an explicit stack and settles each strongly
connected component as one monotone fixpoint. A call inside a cycle is `diverge`
(`Cause::Recursion`). When a callee's scan or record is missing, the solve returns
`Answer::Need` and keeps what it has; a later solve resumes on top of it, and a missing callee
is never read as pure. One `EffectSummary` record is kept per instance (blaze-keyed tag 29,
grain Instance, inputs `PerBody`): the body's result digest, plus the callees' summary keys in
`beyond` (rule 21). `Answer` is blaze-query's shape (D225) minus the absent channel.

## Proof it ran

The hook in front2/check.rs runs the check after a body checks, on an item of a crate with
`#![blaze::effects]`. It writes the verdict per item into the check record's findings:
`effects: checked <n> items, <k> refused`. `blaze check`'s report prints that line under the
crate. A crate without the opt-in prints `effects: off`, never a pass.

## Migration

- Opt-in is per crate, with `#![blaze::effects]`.
- Counted per crate on 2026-11-27 (`rg '^\s*#!?\[blaze::NAME\b'` over crates and library):
  noalloc 1575, nopanic 1391, nonblocking 836, pure 464, expect 1.
- First crates to opt in: blaze-int (17 `pure`), then blaze-url and blaze-ids.
- The marks of a crate that has not opted in stay inert, and the docs say so.

## The memo's signature

```rust
pub fn get_or_compute<#[blaze::pure] F>(&self, key: K, compute: F) -> Result<&V, MemoError>
where F: FnOnce(&K) -> V
```

The `Immutable` bound and `AssumedPure` are deleted when the check runs on bstd (the
`tools/switches.txt` row). `&Records`, whose `Cell`s live behind the frame and are reached
through shared pointers, is `state` by this check too. The beginnings search either keeps its
counted escape (a `trusted` row on the call) or moves its cache into an argument it holds by
`&mut`.

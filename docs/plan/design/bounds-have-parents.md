---
status: plan
summary: "Every memory bound is a share of its parent's (D228): a sub-allocator is made with `parent.child(ChildOpts { name, share })`, its bound taken out of the parent's, so children never sum past the parent; a full allocator is a typed `Full { who, bound, used, wanted }` the owner reads one way (`Describe::refusal`) for Root, Frame and SharedBump, and the panic of an infallible allocation prints it. Root constructors are allowed only at real roots (the entry's heap, the scheduler's task frames, tests), enforced by the `freestanding-bound` lint, which also flags literal reservations and literal `Duration`s given to waits. What is built, what is specified only, and what cannot be said yet."
date: 2026-11-27
phase: partial
built: [crates/blaze-own/src/alloc_ref.rs, crates/blaze-mem/src/bound.rs, crates/blaze-lint/src/rules/freestanding_bound.rs, crates/blaze-cli/src/names/scope.rs]
unbuilt: [tools/ratchets/freestanding-bound.txt]
switches: [crates/blaze-mem/src/frame.rs -> crates/blaze-mem/src/bound.rs]
---
# Bounds have parents (D228)

## Why

On 2026-11-27 `SharedBump::new(1 GiB)` sat inside a 4 GiB task frame (names/scope.rs). When
`objc2-foundation`'s expansions filled it, nine workers panicked with "blaze_own: the allocator
refused 1640 bytes aligned to 1 for `u8`": no arena named, no bound, no use. The fix raised a
constant. The class: a bound written down in isolation (a literal, a const nobody derived), not a
part of the bound of the work it serves, and a refusal that loses who refused. Rule 50 says the
kernel's limit is the one ceiling; a bound below it is only honest as a share of an outer bound.

## Today

- **Built:** `Full` / `Describe::refusal` in `crates/blaze-own/src/alloc_ref.rs`, parent-bounded
  `ChildOpts` / `Share` / `Lease` / `Child` / `SharedChild` in `crates/blaze-mem/src/bound.rs`,
  the lint module `crates/blaze-lint/src/rules/freestanding_bound.rs`, and the initial child-share
  port in `crates/blaze-cli/src/names/scope.rs`.
- **Not built:** the per-crate ratchet `tools/ratchets/freestanding-bound.txt`, registering and
  enabling the lint workspace-wide, tree-wide porting of `Frame::with_reserve` sub-allocators
  (`tools/switches.txt`), `SharedBudget` for parallel worker frames, and `Scope` taking `ChildOpts`.

## What

**Naming.** Every blaze-mem allocator knows its name and where it was made: a `Frame`'s and a
`Root`'s name default to their `Tag`'s, the place is the constructor's caller
(`#[track_caller]`), and a child's name is the one its `ChildOpts` gives, with its parent's name
and bound. Nothing at a call site changes to get this.

**Refusal.** `blaze_own::alloc_ref::Full { who: Who, bound, used, wanted }` (`Who { name, at,
parent: Option<Parent { name, bound }> }`). The one way to read it is the trait
`blaze_own::alloc_ref::Describe::refusal(&self) -> Option<Full>`: a blanket impl answers `None`
for any `Allocator` (`min_specialization`), and `Frame`, `&Frame`, `Root`, `&Root`, `SharedBump`,
`&SharedBump`, `Erased<A>` (forwarding to `A`), `Alloc`, `SharedAlloc` and `Bump` (through a new
`Table::refusal` entry) answer for themselves. `try_*` methods keep returning `AllocFailure`
(its shape is matched outside blaze-own); the owner reads `refusal()` of its allocator.
Infallible growth (`RawBuf`, so every `Vec`, `String`, `VecDeque`) panics through
`fail_in(failure, &alloc)`, which prints the failure and the `Full`:

    blaze_own: the allocator refused 1640 bytes aligned to 1 for `u8`: `names: a crate's parallel
    arena (names/scope.rs `PAR_SHARE`)` (made at crates/blaze-cli/src/names/scope.rs:728:9, a
    share of `nameres`'s 17179869184 bytes) is full: 4294967296 of its 4294967296 bytes used,
    1640 more wanted: the parent's budget for it ran out

`Root::refusal` (a `MemError`) becomes `Root::refused_why` (rule 92: it is the kernel's or the
size's reason, not the exhaustion) and `Frame::take_exhaustion` becomes `Frame::take_refusal`
(the `Full`). Each old name stays beside the new one, forwarding, until its last caller outside
blaze-mem ports (`tools/switches.txt`), then is deleted.

**Children.** `ChildOpts { name: &'static str, share: Share }`, `Share::Fraction { num, den }` (of
the parent's bound) or `Share::Rest` (all the parent has not used or granted). A grant is taken
out of the parent's bound at once: the parent's own checks use `bound = limit - granted`, its
current bump end is clamped to it, and the grant comes back when the child drops. So the bounds of
a parent's live children and the parent's own use never sum past its bound; a share that does not
fit is refused when the child is made (`MemError::Exhausted` naming the parent), never later.
Reserving costs nothing: a frame takes chunks as it is used, so a share is a cap, not memory.

- `frame.child(opts, tag) -> Result<Child<'_>, MemError>`: a `Frame` bounded by the share,
  `Deref`/`DerefMut` to `Frame`; `Child::split` gives `(Lease<'_>, Frame)` for an owner that
  holds a `Frame` by value (names/metered.rs), the lease bound first so it drops last.
  `frame.lease(opts)` takes a share alone (a `#[must_use]` `Lease` that gives it back on drop).
- `frame.shared_child(opts, tag, boxed_in) -> Result<SharedChild<'_, '_>, MemError>`: a `Sync`
  child of a single-threaded frame. The share is taken on the owning thread, up front, and a
  `SharedBump` (a `Root`) reserves exactly it; workers then bump inside it lock-free through the
  root's existing shards. No atomic of the root changes (only immutable name fields are added), so
  the root's interleaving tests stand as they are.

**Roots.** `Root::new`, `SharedBump::new`, `Frame::with_reserve` and `Frame::new` stay the root
constructors; they are allowed in the program entry's `Heap`, the scheduler (blaze-std task.rs
`prepare`, frame.rs `task`), blaze-mem itself, a file marked `#![blaze::bound_root = "<why>"]`,
binaries' roots, and tests. Renaming them (`Frame::root`, `Root::root`, rule 92) is a tree-wide
ast-grep the coordinator runs once the lint's ratchet is in place; this piece does not rename.

**The lint `freestanding-bound`** (blaze-lint `rules/freestanding_bound.rs`, a module rule), four
kinds, tests exempt:
1. `root-constructor`: `Frame::with_reserve`, `Frame::new(.. Tag ..)`, `SharedBump::new`,
   `Root::new(.. RootOpts | Tag ..)` outside a bin's root and a `bound_root`-marked file.
2. `literal-reservation`: an integer-literal expression (`1 << 30`, `64 * 1024 * 1024`) as the
   bytes of `Frame::with_reserve` or `SharedBump::new`, wherever it is.
3. `underived-bound`: a `const NAME: usize` whose name ends `FRAME`, `RESERVE`, `SCRATCH`,
   `ARENA` or `BOUND` and whose doc comment does not contain `derived`.
4. `literal-wait`: `Duration::from_{secs,millis,micros,nanos}(<int>)` inside a call of `sleep`,
   `wait`, `wait_timeout`, `timeout`, `recv_timeout`, `park_timeout`. A wait takes a `Deadline`
   from the task's `Cx` (`cx.deadline()`, `cx.until(..)`; `cx.within(Duration, name)` is asked
   of bstd), never a bare length.
Not yet read: `RootOpts { reserve: .. }` literals and a spawn's scratch (`may_overlap`).
Deny for opted-in crates (`#![deny(blaze::freestanding_bound)]`: blaze-mem, blaze-own); elsewhere
a per-crate count that only falls (`tools/ratchets/freestanding-bound.txt`, shaped as casts.txt).

## Built (2026-11-27, uncompiled)

blaze-own: `Full`, `Who`, `Parent`, `Describe`, `Table::refusal`, `fail_in`, `RawBuf` through it.
blaze-mem: names and places on `Frame`/`Root`/`SharedBump`, `bound.rs` (`ChildOpts`, `Share`,
`Lease`, `Child`, `SharedChild`), `Frame::{lease, child, shared_child, bound, who,
take_refusal}`, the `Describe` impls, tests with controls. Port: names/scope.rs (call scratch,
solve scratch and the parallel arena are quarter shares of the crate task frame; `SCOPE_FRAME` is
16 GiB, the sum of the four 4 GiB bounds that sat side by side, so each keeps its room).
front2/check.rs's round scratch is only named (`ROUND_SCRATCH`, derived from `BODY_SCRATCH`): it
lives in the long-lived `Store` (heads.rs), which no body's frame outlives. The lint file, not
yet registered.

## Not built, and what cannot be said yet

- A spawned task's frame as a share of the spawner's: `may_overlap(name, scratch, ..)` takes a
  literal; bstd's `Scope` must take a `ChildOpts` and a grant from the spawning task's frame.
- A per-call frame on a parallel worker (scope.rs `FilePar::call_scratch`) as a child: the task
  frame is not `Sync`, so a worker cannot take a grant from it. It needs a `SharedBudget` (an
  atomic `granted` with a compare-and-swap take, proven by a blaze-check model with a planted
  load-then-store bug). Until then each such frame stays a root bounded by `CALL_SCRATCH`.
- A `Root` that draws pages from a shared budget as it carves (dynamic rather than up-front
  shares) needs `carved` and the budget in one atomic word.
- A child whose share should grow while siblings are idle: shares are fixed when made.
- The other ~85 `fail(` sites in blaze-own (boxed.rs, arc.rs, ...) still print without `Full`;
  each becomes `fail_in(failure, &alloc)` where the allocator is at hand.
- `PREPARES_RESERVE` (stage-wide, no task parent) and `blocks_differential`'s solve frames
  (`SOLVE_FRAME`) stay roots; the stage itself has no frame to be a share of yet.
- A child larger than the frame it would be cut from: many of the 97 should-be-child sites
  reserve more than their task's 64 MiB `TASK_FRAME`, so each port first raises the task's bound
  to the sum, as `SCOPE_FRAME` was.

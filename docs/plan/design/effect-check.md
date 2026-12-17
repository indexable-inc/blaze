---
status: plan
summary: "The effect check on the item layer. A fifth effect word, `state`, is decided by one primitive (a shared pointer made mutable: `UnsafeCell::get`'s body), plus mutable or interior-mutable statics, thread-locals and integer-made pointers. A reach walk over blaze-body records which parameter's memory each mutation lands in. Summaries are computed bottom-up over the call graph's strongly connected components and keyed per instance (`EffectSummary`, tag 29). `pure` is the row `panic, alloc, diverge`. Three checks: a declared `expect(..)` is exact, the legacy marks are bounds, and a closure passed to a `#[blaze::pure] F` parameter is checked at the call. This is what replaces bstd Memo's `Immutable`."
date: 2026-11-27
phase: partial
built: [crates/blaze-effects, crates/blaze-ty, crates/blaze-ladder/src/front2/check.rs, crates/blaze-surface/src/tool_attrs.rs]
switches: [crates/blaze-std/src/sync/memo.rs -> crates/blaze-effects]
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

## Today

- **Built:** `crates/blaze-effects` (`scan.rs`, `marks.rs`, `solve.rs`), `crates/blaze-ty`
  `FnHeader` 5-word effect bits, `FnHead::effects` head record encoding (version 47), and
  attribute registration in `crates/blaze-surface/src/tool_attrs.rs` (kept `Unchecked` until
  the hook lands).
- **Not built:** the `blaze check` hook in `crates/blaze-ladder/src/front2/check.rs`, the
  `BodyFacts` and `EffectFacts` adapters over checked records, the in-signature effect-row
  grammar (waiting on widening `blaze-solve` `FnPtrHeader`), and the type-parameter attribute
  column (`#[blaze::pure] F`). The active switch in `tools/switches.txt` replaces `Immutable` /
  `AssumedPure` in `crates/blaze-std/src/sync/memo.rs` with `crates/blaze-effects`.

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

## What reaches the head (written 2026-11-27, not compiled)

- blaze-ty `FnHeader`: bits 0..8 ABI, 8 unsafe, 9 variadic, 10 "a row is declared", 11..16 the
  five words, 16..32 bound vars. Const asserts keep the fields disjoint and covering. Before
  this, `with_effects` cleared bits 10..15 but wrote 11..16, so it left bit 15 set, and
  `declared_effects` read 4 bits, so it lost `state`. Keys: every key starts with the tool's code
  identity, so no record of the old layout is read. No caller outside blaze-ty's tests set those
  bits, so no value changes meaning.
- blaze-effects `marks.rs`: `MarksReader` turns a fn item's attributes into an `ItemRow`
  (`Unmarked`, `Declared(Exact | Bound)`, or `Malformed(MarkError)`). A wrong form is an error
  kept on the head, never read as unmarked: `expect` without a list, an unknown word, `pure`
  inside `expect(..)`, a repeated word, two `expect`s, a bound mark with arguments, or `expect`
  next to a bound.
- front2 `FnHead::effects` is read in heads.rs's attribute loop beside `cost`. The head record
  (`K_FN`, VERSION 47) stores it as two bytes after the cost contract. Decoding refuses bytes it
  never writes, and `same` compares the field. Heads that carry no text of their own are
  `Unmarked`; `inline for` copies the original's row.
- These rows are recorded and read by no stage. blaze-surface `tool_attrs.rs` keeps `pure`,
  `expect`, `noalloc`, `nopanic`, `nonblocking` and `effects` `Unchecked`, so the commands' note
  counts them as unchecked. They become `Checked(Effects)` in the same commit as the hook.

## In-signature spelling (specified, not built)

```text
FnSig     := 'fn' Name Generics? '(' Params ')' ('->' Type)? EffectRow? WhereClause? FnClauses? (Block | ';')
FnSugar   := ('Fn' | 'FnMut' | 'FnOnce') '(' Types ')' ('->' Type)? EffectRow?     // a bound's path segment
FnPtrTy   := ForLifetimes? 'unsafe'? ('extern' Abi?)? 'fn' '(' Params ')' ('->' Type)? EffectRow?
EffectRow := 'pure' | 'expect' '(' (Word (',' Word)* ','?)? ')'
Word      := 'panic' | 'alloc' | 'block' | 'diverge' | 'state'
```

- `pure` and `expect` are contextual keywords, accepted only where the token's extensions field
  has `Extensions::EFFECTS`. That bit is new (edition `Extensions`, the fourth bit, which is
  still free in the token word) and is set by `#![blaze::effects]` in blaze-file-items, the way
  `&uniq` and records are set. Without the bit, the tokens after `-> R` are what rustc reads, so
  no program the pinned nightly accepts changes: in every position above, rustc allows only
  `where`, `{`, `;`, `,`, `>`, `+`, `=` or `)` after the type.
- One ambiguity: `-> R pure` where `R` ends in a path. `pure` cannot continue a type path
  without `::`, so the parser closes the type first. `dyn Fn() -> R pure + Send` binds `pure` to
  the `Fn` segment.
- **WHY IT IS NOT BUILT: THE CHECK PATH'S FN-POINTER TYPE IS blaze-solve `FnPtrHeader`
  (term.rs:362), ONE BYTE THAT IS ALREADY FULL (6 ABI, variadic, unsafe).** Holding a row in
  `fn() pure` and `dyn Fn() pure` means widening it to 16 bits, plus the solve and typeck relate
  rule (a fn pointer of row `a` coerces to row `b` iff `a ⊆ b`; `dyn` the same), the portable
  type encoding, and every head record that holds a type. That is a type change that crosses
  crates, one batch on its own. If only the parse were built, the row would be read and then
  dropped, which is a quiet ignore (rule 3). So the grammar waits for that batch. The attribute
  forms are the whole surface until then.
- `#[blaze::pure] F` on a type parameter, specified: blaze-lower drops a type parameter's
  attributes (machine.rs `TYPE_PARAM` produces `GenericParam::Type { name, bounds, default }`).
  The form gets an `effects: ItemRow` column read through the same `MarksReader`, then a
  `FnHead::param_rows` list (parameter index to row), stored in the head record after
  `effects`. That list is what `check_bound_args`'s `EffectFacts::bound` answers from.

## The hook: route and cost (chosen, not built)

- **(a) An adapter over the flow IR: not possible as it stands.** blaze-flow's `Value` has only
  Use, Borrow and Aggregate. `Operand::Const` carries no value. `StmtKind::Call` has no callee.
  There are no casts and no asserts. So there are no callees, no statics and no int-to-pointer
  casts, which are three of the five words. Adding them would widen the borrow check's IR, which
  every body of every crate pays for on the hot path.
- **(b) Lower an opted-in body to blaze-body: chosen.** `blaze_body_lower::keep(view, done,
  facts, alloc)` is already the run path's lowering. Its caller is meant to be front2
  borrows.rs `borrows_of`, after `gather_facts_planted` (task.rs `keep_checked`). Cost: zero
  for a crate without `#![blaze::effects]`. For an opted-in body: one more lowering, linear in
  the body's size and on the order of the flow lowering it sits beside, plus `scan`'s
  flow-insensitive pass and a fixpoint over its SCC.
- Pieces, in order:
  1. A `BodyFacts` adapter over front2 `Records`: literal values from `Body.lowered`,
     discriminants, `trait_item`, deref/index/fn-trait lang fns, closure kinds. task.rs
     `FrontEndKeepFacts` is the model; this adapter is its check-path twin and the two merge
     into one (rule 30).
  2. An `EffectFacts` adapter over the same records and the heads' `effects` and `param_rows`.
  3. `EffectSummary` records demanded as `Need`s through the engine (blaze-keyed tag 29).
  4. A finding `error[effects]` located at the item's name, whose notes are `chain`'s witness
     down to the primitive.
  5. One `effects` stage in blaze-cli work.rs `CHECK_STAGES`, keyed by the crate's opt-in, so a
     crate without it is not "NOT checked: effects".

## Proof it ran

The hook in front2/check.rs runs the check after a body checks, on an item of a crate with
`#![blaze::effects]`. It writes the verdict per item into the check record's findings:
`effects: checked <n> items, <k> refused`. `blaze check`'s report prints that line under the
crate. A crate without the opt-in prints `effects: off`, never a pass. Until the hook lands,
the opt-in attribute itself stays `Unchecked` and is counted in the unchecked-attributes note.

Source-text tests the hook lands with (the scan-level forms are already in blaze-effects
tests.rs). The removal named for each is what flips it:

1. `#[blaze::pure] fn f(c: &Cell<u8>) { c.set(1) }` is refused with the chain `f → Cell::set →
   UnsafeCell::get`. Removing `c.set(1)` makes it pass.
2. The same write two calls down (`f → g → h`) is refused, and the chain names all three.
   Removing `h`'s write makes it pass.
3. `#[blaze::pure] fn f() -> u32 { N.load(Relaxed) }` with `static N: AtomicU32` is refused as
   `state`. Removing the load makes it pass.
4. `memo.get_or_compute(k, || { c.set(1); v })` against `#[blaze::pure] F` is refused at the
   call. Removing the capture of `c` makes it pass.
5. `#[blaze::expect(alloc)] fn f() {}` is refused as stale. In a Rust-edition fixture,
   growing a `std::vec::Vec<u8>` on the global heap supplies the effect. Removing `alloc`
   from the list then refuses it as missing.
6. `#[blaze::pure] fn f(n: u64) -> u64 { if n == 0 { 0 } else { f(n - 1) } }` passes: the
   recursion adds only `diverge`, which `pure` allows. Adding `#[blaze::nopanic]`, plus a
   `panic!()` in the body, makes it refused.

## blaze-int, opted in (predicted, not run)

All 17 marks are in time.rs, all `const fn` arithmetic on `Nanos(u64)` and `Deadline`. The
prediction is that all 17 pass. Their words are `panic` (`Duration::from_nanos`'s and
`checked_*`'s overflow paths) and `diverge` at most, with no `state` and no `block`. The only
way one is refused is `Unseen`: the driver's intrinsic table lacks `mul_with_overflow` or
`saturating_add`/`saturating_sub`, or a `core` body (`Duration::from_nanos`, `checked_mul`) did
not lower. That would be a bug in the table, not in the crate.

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

---
status: plan
summary: "Errors must be handled (class 1): an error is propagated, matched by variant, `absent_if`'d for named variants or given to `bstd::error::ignored(err, why)`, the one counted sink; built: the bstd forms, the token lint `blaze::discarded_error` with a per-crate ratchet, blaze-cas ported and denying it; built 2026-11-27 (D233, uncompiled): `#[blaze::must_handle]` on error enums refused by phase 2, linear.md's flow drop check, directly (phase 1's typed rule skipped); not built: phase 2's generic-callee admission."
date: 2026-11-27
---
# Errors must be handled

## What and why

Class 1 of the 2026-11-27 cleanup: an error dropped where nothing says so. Blaze's own code
wrote `.ok()`, `let _ =`, `unwrap_or_default()`, `unwrap_or_else(|_| ..)`,
`Err(_) =>` or `if let Ok(..)` with no `else`. One of them, a failed `stat` read as mtime 0, let gc
delete a live run's files. Rule 3 (no-fallback) says the same thing in prose. This makes it a
check. An rg approximation of the lint's shapes, outside test code, counts about 5,100 sites
in 137 crates; the ratchet's first `write` replaces that with the lint's own count.

An error may be:

1. **propagated**: `?`, or returned;
2. **matched by variant**: `Err(E::NotFound { .. }) => ..`, with the rest propagated;
3. **turned into `None` for named variants only**:
   `r.absent_if(|e| matches!(e, E::NotFound { .. }))?` (`bstd::error::Absent`,
   `crates/blaze-std/src/error.rs`);
4. **dropped on purpose**: `bstd::error::ignored(err, Why::X)`. This records an event with target
   `blaze::ignored` and fields `why`, `file` and `line` on the profile ring (blaze-trace's one
   no-handle hook), so every ignored error appears in a profile by reason. `rg 'ignored\('`
   lists them all. `Why` is a trait each crate implements on its own reason enum, so the reasons
   live in one place per crate.

Nothing else drops one.

## Chosen design, and the loser

- **Chosen:** an opt-in ADT mark, `#[blaze::must_handle]`, on error enums. Until the typed rule is
  built, a token lint covers everything else.
- **Lost:** a checker rule on every `Result<T, E>`. It would fire on `binary_search`'s insertion
  point and `compare_exchange`'s found value, and on every crate at once, so it could not be
  rolled out crate by crate.

## Built in this pass

- **bstd forms:** `Why`, `ignored` and `Absent::absent_if`, in `crates/blaze-std/src/error.rs`.
- **The lint:** `blaze::discarded_error`, rule 49, a module rule in
  `crates/blaze-lint/src/rules/discarded_error.rs`. Its module doc lists:
  - the seven token shapes;
  - the exemptions: `binary_search*` and `compare_exchange*`, whose `Err` is no error, and a
    closure or arm whose body is `panic!`/`unreachable!`/`return Err`/`Err(`;
  - what it misses: `unwrap_or` on a `Result` of an unknown call, and a `Result` bound to a name
    and never used;
  - its one noisy kind: `let _ = <call>` where the call returns a non-`Result`. The fix there is to
    write the call as a statement.

  It has no mechanical fixes. Its level is advice, and deny in a crate that says
  `#![deny(blaze::discarded_error)]`.
- **The ratchet:** `tools/ratchets/discarded-errors.txt` holds a per-crate count of the lint's
  findings outside test code. A crate with no row is held to 0. The count only falls, through
  `scripts/src/bin/lint_ratchet.rs` (`suite: "discarded"`, check / write / findings / selftest).
- **The proof crate:** blaze-cas is ported. Its error enums carry `#[blaze::must_handle]` (inert
  until the checker), and its root denies the lint. Integer conversions that hid an error behind
  `unwrap_or(MAX)` became blaze-int's named ones: `saturate`, `widen_to`, `truncate_to`,
  `narrow()?`, and `narrow_or_stop()` with its invariant beside it.

## The checker rule

**Status (2026-11-27, D233; written, not compiled).** Phase 2 is built directly, so phase 1 is
not to be built (it would be deleted when phase 2 lands, rule 24, and phase 2 landed with the
linear check it reuses). `#[blaze::must_handle]` is `Checked(Ownership)` in
`crates/blaze-surface/src/tool_attrs.rs`, read from the head record's `AdtRow::linear` byte;
the pass is `crates/blaze-flow-lower/src/linear.rs`, its facts
`crates/blaze-ladder/src/front2/borrow_linear.rs`, its findings code `must_handle`. Built as
specified: a variant pattern of the marked enum (unguarded, no field still holding one)
consumes it, a binding moves it, `?` consumes it (the `Try::branch` call takes it), a move into a
struct's field consumes it (struct fields carry no must-handle bit). `let _ =`, an expression
statement, `if let Ok(..)` with no `else`, `is_ok`/`is_err`/`iter` on a temporary, and
`Err(_)`/`_` arms all leave it to its temporary's or scope's end: refused there. `ok`,
`unwrap_or`, `unwrap_or_default`, `unwrap_or_else`, `map_or`, `map_or_else`, `or`, `and` on a
`Result` holding one are refused at the call (`Discarded`); `mem::drop`/`mem::forget` too.
Stricter where unknown: an `Err(_)` arm consumes nothing, a guarded arm consumes nothing.
Not built: the generic-callee admission below (any call taking the value consumes it, so
`Vec::push(r)` and `drop_in_place`-like generics pass: the one hole, shared with linear.md
rule 4), and unwind paths are not walked.

**Phase 1: a typed rule (superseded by the status above; not to be built).** It was
flow-insensitive, in blaze-typeck's rules beside `capability.rs`.

- **Storage:** a `TypeAttrs::MUST_HANDLE` bit, bit 25 in `crates/blaze-typeck/src/world.rs`. It
  is set where front2 reads an ADT's tool attributes, the same way `CAPABILITY` is set.
- **Walk:** over the typed body, for each expression whose type is `Result<_, E>` or `E` with `E`
  marked, refuse when the expression is:
  1. the receiver of a method of core `Result` that drops `E`: `ok`, `unwrap_or`,
     `unwrap_or_default`, `unwrap_or_else`, `map_or`, `map_or_else`, `is_ok`, `is_err`, `or`,
     `and`, or `iter`; the last two count because `Err` is dropped when `Ok` is not taken. (The
     list comes from core's split impls, linear.md rule 4: every method of the unmarked impl that
     takes `self` and returns no `E`);
  2. the initialiser of `let _ =`, or an expression statement (`r;`);
  3. a scrutinee whose arms bind `E` with `_`/`..` in an `Err` (or `E`'s own) pattern, or that has
     no arm for `Err` and no `else`;
  4. an argument to `mem::drop` or `mem::forget`.
- **Allowed:** a variant pattern, a binding (`Err(e)`), a move into a field, a return, `?`, and a
  call of `bstd::error::ignored`, which is `#[blaze::consumes]`.
- **Output:** a finding `TypedFinding::MustHandle { span, ty, how }`, registered as
  `Rule::typed()` like `capability-in-sans-io`.
- **Proof that it runs:** a test body for each refused form, against a control with one token
  changed (`Err(_)` vs `Err(e) => return Err(e)`).

**Phase 2: the drop check.** Run linear.md's MIR drop analysis with three differences:

- a variant test consumes the value;
- any move consumes it, including into a struct field: the struct is ordinary;
- a generic callee admits the value only if its effect summary says that parameter is never
  dropped (the "may drop a linear value" bit, extensions.md section 4).

This catches the flows the typed rule misses (a `Result` bound to a name and never read), and
then the typed rule is deleted (rule 24). Unwind paths are exempt, as they are for linear.

## Migration

1. Every crate gets a row in the ratchet, seeded by the lint's counts. CI fails a crate that grows.
2. A crate that reaches 0 adds `#![deny(blaze::discarded_error)]` and marks its error enums
   `#[blaze::must_handle]`.
3. When phase 1 lands, it is deny for marked types. The lint stays for unmarked crates until the
   ratchet is all zeros, then it is deleted with phase 2.

## How it is proven

- Each lint kind is tested against a control that differs only in what the rule reads, and the
  comment beside it names the line whose removal flips the pair.
- `absent_if`'s tests flip if its guard arm is removed.
- The ratchet's selftest plants a discard and expects a failure.
- blaze-cas denying the lint means a new discard there fails `blaze check`.
- Not yet run: `blaze check .`, `blaze test crates/blaze-lint -- discarded`,
  `blaze test crates/blaze-std -- error`, and `blaze run -q -p scripts --bin discarded --
  selftest`.

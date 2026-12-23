---
status: plan
summary: "Query answers (class 2): a fact asked of the world is `blaze_query::Answer<T, Q>`, have / absent / need, with errors outside (`Result<Answer<T, Q>, E>`, read with `??`); the need is a linear `Needed<Q>` that `?` passes up and nothing turns into absent. Built: the crate, blaze-borrow `Selected`'s four clause facts ported with their implementor and callers; written, not registered: the lint `blaze::query_option` on `#[blaze::query]` traits; planned: the other query traits (compiler/tools/dev/switches.txt)."
date: 2026-11-27
---
# Query answers: "not computed yet" is not "no"

## What and why

Class 2 of the 2026-11-27 cleanup. A demand-driven query against the world has three
answers: the record is made and holds the fact (**have**), the record is made and says there
is none (**absent**), or the record is not made yet (**need**: the driver makes it and enters
the task again, end-state.md D161). Blaze's query traits answer with `Option` or `bool`,
which have two: `None`/`false` means "none" and "not made" at once. The first case is a
correct answer; the second, read as the first, is a wrong one that the next build quietly
fixes. That is the class: a lookup made before its record is filed sees an empty answer, so
an impl is not found, a clause is not assumed, a call is refused or accepted for a fact
nobody looked up, and the result depends on the order of the work (rule 21's `TwoValues`).

Counted on 2026-11-27, the query traits answer this way 290 times: blaze-ladder `FrontEnd`
42 `Option` + 2 `bool` + 11 `Result<Option|bool>`; blaze-build `Adts` 33 + 2; flow-lower
`Facts` 27 + 13; front2 `AnalysisFacts` 7 + 1; consteval `ConstWorld` 6 + 1; scope `World`
5 + 2; blaze-borrow `Selected` 4 + 8 (the 4 ported here); build `LayoutFacts` 3 + 3; engine
`Source` 2 + 1; solve `Source` 1 + 1; typeck `World` 1 + 1; surface `Items` 4.

## The design (decision D225)

- **One type**, `blaze_query::Answer<T, Q>`, in a crate with no dependency, below every
  crate that asks or answers. Variants private: nobody matches it, so no `_ =>` arm drops a
  need. Built by `have`, `absent`, `need(q)`; `Q` names what to make (blaze-borrow's
  `HeadNeed { item }`).
- **Errors outside.** A query that can fail returns `Result<Answer<T, Q>, E>`: the error is
  terminal and reported, the need resumable and made, the absence data. Three receivers,
  three channels.
- **The short form is `?`, and it is correct.** `Answer: Try` with `Output = Option<T>` (a
  true absence once the need has left) and residual `Result<Infallible, Needed<Q>>`, which
  converts only into an `Answer`/`Must` of the same `Q` or a `Result<_, F: From<Needed<Q>>>`
  (a stop reason holding the need in its own variant: `Refused::Unmade`). It does not convert
  into `Option` or `bool`, so the old shapes (`.ok()?`, `matches!(ask(..), Ok(_))`) cannot
  hold an answer. A caller writes `let Some(x) = ask(..)?? else { .. }`.
- **`Needed<Q>` is `#[blaze::linear]`**: handed up (`?`, `hand_up` for the driver and a stop
  reason's `From`), never dropped. Until linear.md's check runs on the new layer, the private
  variants and the residual's conversions hold it; `hand_up` is the one greppable exit.
- **The conversions:** `require(what) -> Result<Must<T, Q>, Missing<W>>` (absence is this
  caller's error, the need stays a need: `ask(..).require(w)??`); `have_or_absent(&proof)`
  for a caller holding a proof that its records are made (rule 74: a gate's settled set, a
  finished prerequisite; `Covers<Q>` reads it), where a need is a typed `GateGap`
  (`Contradicted` / `Uncovered`), never an absence; `map_need` renames the need into another
  world's words; `zip` keeps the first need over an absence. No `ok()`, no `unwrap_or`, no
  `from_option`, no `is_need()`.

**The losing alternative**: a fourth variant `Answer::Error(E)`. It makes one residual hold
both the need and the error, so every receiver splits them again, and an `Err(_) =>` there
catches both: classes 1 and 2 merged back. Kept apart, `??` names each exit and
`discarded-error` (D224) keeps holding the error channel.

The other answer types (blaze-facts `Answer`'s `Missing`/`Unknown`, consteval machine.rs
`Answer<T>{Done, Need}`, blaze-ask's `Need` as data) are its callers to be: blaze-ask's `Need`
is a `Q`, the facts and consteval enums are `Answer` with their own `Q` (rows in
compiler/tools/dev/switches.txt as each trait is ported).

## The lint (`blaze::query_option`, deny)

A trait marked `#[blaze::query]` is held: each fn directly in it that returns `Option<..>`,
`bool`, `Result<Option<..>, ..>` or `Result<bool, ..>` is a finding (four kinds). The mark is
the opt-in, so there is no escape hatch: a two-valued pure function does not belong in a
query trait. Misses (a type would tell): a type alias, an associated type. Written as a
module rule (`rules/query_option.rs`); its registration (lib.rs ids, `MODULES` row,
blaze-lint-defs row, `Scope::query` set in the engine's `hole` from `marks_query`, the
`query` row of blaze-surface's tool attributes) is the coordinator's.

## The proof port: blaze-borrow `Selected`

`trait_clauses`, `assoc_clauses`, `opaque_clauses` answer `Clauses<'s> = Result<Answer<(u32,
&[ClauseView]), HeadNeed>, FactRefused>`, `rpitit_target` `Rpitit<'s>`; required, no provided
body (a table that forgets one does not answer "none"). `head_read` is the one map from a
region read: `NoHead` is the need, another `UnreadWhy` the error. `Refused` gains `Unmade` and
`Fact`; the walk (relate.rs, 10 sites) reads each with `??`. The implementor (flow-lower
one_call.rs `CallSel`) drops two silent paths: `trait_lifetimes` as a second source of a
trait's lifetime count, and two disagreeing RPITIT rows read as "no target" (now
`FactRefused::TwoSources`). `OneRuleWhy` gains `HeadUnmade` and `FactRefused`.

Not marked `#[blaze::query]` yet: `Selected`'s eight `bool` facts forward flow-lower
`Facts`' (`false` = "no" and "not known"); they are ported with `Facts`.

## How it is proven

- blaze-query tests: `?` passes the need up (planted: a need read as `Ok(None)`), errors and
  needs leave by their own `?`, `require` keeps the need, `have_or_absent` gives a gap never
  an absence, `zip` keeps a need over an absence, `map_need`/`transpose` keep it.
- blaze-borrow tests: the opaque-clause proof with the opaque's head unmade refuses as
  `Refused::Unmade(HeadNeed { item })`; its control (the head made) proves; reading the need
  as absent gives the negative control's `Unselected`.
- The lint's tests: each kind in a marked trait, the same trait unmarked finds nothing.
- On real code: `Production = OneRule`, so a head not filed now refuses a call by name
  (`OneRule HeadUnmade`) where it used to skip a proof source. The flow census on tempo and
  reth is the measure; a rise is the class made visible, each one a head the driver must make
  before the walk (the next piece: the driver parks the body on `HeadUnmade` and makes it).

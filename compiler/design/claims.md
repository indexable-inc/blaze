# One question about a definition

## What exists in the joined batch

- [Contracts](/compiler/design/contracts.md) describes the trusted model.
  [Search](/compiler/src/rust/flow/contracts.zig#L521) tries range reasoning,
  an algebraic law and then at most 256 assignments. Lines 283 and 395
  restrict the domain to native requirements. Line 594 loses the distinction
  between enumerating that domain and deriving the result.
- [Findings](/compiler/src/rust/body/contracts.zig#L5) already carry the
  clause index, source, count and reduced call. [The law query](/compiler/src/project/bodies.zig#L29)
  projects one finding. [Diagnostics](/compiler/src/rust/check.zig#L433)
  consume the same rows.
- [Guards](/compiler/src/rust/flow/build/mod.zig#L1399) and
  [caller bounds](/compiler/src/rust/flow/contracts.zig#L78) depend on
  Answer.proved. [Laws](/compiler/src/base/laws.zig#L9) already have a
  decision for permission to rewrite.
- [The saved answer](/compiler/src/project/bodies.zig#L258) keys the whole
  contract file by compiler stage, layout, options and a
  [transitive crate digest](/compiler/src/project/verdicts.zig#L253).
  A changed helper invalidates the file even if the clause is unchanged.
- [World](/compiler/src/rust/world/mod.zig#L198) knows each item's dependencies.
  [Body facts](/compiler/src/rust/world/bodies.zig#L394) locate unsafe
  declarations and line 435 locates unsafe blocks.

## Read the evidence where the code stands

Ask for claims on one world item. Use its existing identity and source spans.
The same list covers written clauses, safety obligations and compiler questions.
An unsafe site asks whether its caller or implementation meets the safety
obligation there. Keep one per site and count them even when the answer is open.
No new build error follows from asking.

For next(x) with requires(x < 100) and ensures(result > x), the requirement
is a caller obligation. A proof of the result names the requirement by clause
index in this same list. A caller needs a proof or guard of that premise.
A law returning true on a sample has no such authority.

Derive state from evidence, in this order.

1. Broken carries the reduced failing call, for example next(99).
2. Proven names range reasoning, an operation law or all assignments.
   Even one unsupported assignment spoils enumeration.
3. Tested gives the completed count and deterministic starting seed.
4. Open includes unsupported models and missing evidence.

Read the flow answer for the current inputs. Never persist an independent
verdict in an index by name. A miss starts open and may immediately be solved
again. Never pass a world report back into code generation.

Ask whether arithmetic fits, a call cannot panic, it ends, it allocates
nothing, and its effects stay within the declared allowance. A missing
warning proves none of these. Keep a question open until its analysis can
supply positive evidence covering the whole body and calls, including drops.
Follow [effects](/compiler/design/effects.md) for indirect calls and cycles.

For a set of package worlds, rank open rows by distinct other definitions
using their owner. Count a user once across signature and body. Preserve
input order for ties. This measures direct dependence, not execution frequency.
Report unread definitions with the inventory so missing coverage is visible.

## Read it today

`blaze world DIR` writes a `claims` array on each definition and
`unsafe_count` on each crate header. For a workspace, filter the arrays
to `state == "open"` and sort by ascending `rank` across the selected
members. The typed query is `world.openClaims(allocator, asked)` on the
worlds of one check. The ranks use the shared definition IDs before printing
local names like `crate::f`. Each program and test configuration has its
own definitions. Unselected dependencies do not contribute users.

A written row's `clause` is its zero-based index. `assumes` names indices,
`at` identifies the source token, and `call` reproduces a failure. Samples
start at index zero in the deterministic generator. A `sound` row names
the unsafe site. A `touches_only` row names the allowed effects.

The first automatic proof is a total scalar term in typed source. All
parameters are primitive and the whole expression translates to bounded
operations with no calls, loops or drops. This proves all five questions
together. Guards can run code, so a function with clauses is still open
for these questions. Next, let individual analyses answer independently
and attach their premises. Trait implementation obligations point to
the declaration that owns their clause indices. Report counts cover the sites read successfully.

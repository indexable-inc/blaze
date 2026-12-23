---
status: plan
summary: "Require a specialization to apply even after lifetimes are erased."
date: 2026-11-02
phase: unstarted
---
# Sound specialization

Specialization (RFC 1210, tracking issue rust#31844) has been unstable since 2015. The full
feature is unsound because codegen erases lifetimes: an impl that applies only when `'a ==
'static`, or when two lifetimes are equal (`impl<T> Tr for (T, T)`), can't be selected after
erasure, so typeck and codegen pick different impls (aturon, "Shipping specialization: a
story of soundness", 2017, with withoutboats' follow-up in the same internals thread). std
ships the sound core, `min_specialization`, behind a feature, plus an unsound escape hatch,
`#[rustc_unsafe_specialization_marker]`, used for `Copy`, `TrustedLen` and `FusedIterator`.

blaze must keep accepting std's `min_specialization` and `specialization` (superset-of-rust),
and it adds a sound subset that user crates can opt into.

## The rule: always applicable

From Niko Matsakis, "Maximally minimal specialization: always applicable impls" (2018), and
aturon, "Sound and ergonomic specialization for Rust" (2018). A specializing impl must be
*always applicable*: whenever its parent applies and its header unifies, it applies, whatever
the lifetimes are. rustc's `check_min_specialization` checks this
(`rustc_hir_analysis/src/impl_wf_check/min_specialization.rs`). Use the same checks for Rust crates:

- **parent**: the nearest impl it specializes. For an impl of an always-applicable trait
  that specializes no impl, the parent is the trait, and the impl may assume nothing. `#[marker]`
  traits are skipped.
- **parent's arguments**: equate the trait refs and prove the parent's where clauses. A
  parameter left unresolved is refused ("could not resolve generic parameters on overridden
  impl").
- **no empty specialization**: an impl that specializes another must define an item.
- **no `'static`**: among the parent's arguments not constrained by its own projections.
- **no repeated parameter**: in those same arguments.
- **only always-applicable bounds**: each of the impl's (elaborated) where clauses must meet
  one of these:
  - global;
  - one of the parent's;
  - needed for the header's types to be well-formed;
  - a bound on an always-applicable trait or one of its supertraits;
  - a `ConstArgHasType`.

  Anything else is refused: a trait bound, an associated type equality, an outlives bound.

blaze's subset, `Rules::Blaze`, is rustc's rule with three changes:

1. A bound on a `#[rustc_unsafe_specialization_marker]` trait is refused (`Rule::UnsafeMarker`).
   rustc allows it, and that is the known hole.
2. Only `default fn` is specialized. `default type`, `default const` and `default impl` are
   refused: projecting a `default type` needs the reveal rules the full feature never got
   right.
3. An impl of a `#[blaze::specialization_trait]` trait is checked as always applicable in every
   crate. The trait's author opted in, so a downstream crate without the extension can't add
   an impl that breaks the trait's guarantee.

In every mode that specializes (`Blaze`, `Rustc` and `Unchecked`), rustc's
`check_specialization_validity` (E0520) also applies. Walking up the impls an impl specializes,
the first one with the overridden item must mark it `default` or be a `default impl`, and one
without it passes the question up only if it is a `default impl`. The error is at the
overriding item and names both impls and the item.

## Spelling

```rust
#![blaze::specialization]          // crate root: this crate may specialize, under blaze's rules

#[blaze::specialization_trait]     // a trait an impl may specialize on; its impls are checked
trait Fast {}

impl<T> Pick for T { default fn pick(&self) -> i32 { 1 } }
impl<T: Fast> Pick for T { fn pick(&self) -> i32 { 2 } }
```

Both attributes are inert `blaze::` tool attributes. rustc refuses them, since the `blaze`
tool is not registered, so a crate that uses them builds only under blaze, which is what an
extension may do. `#![blaze::specialization]` overrides either feature. Under it, `default fn`
needs no `#![feature]` and gets no feature-gate warning.

## Modes

| crate says | mode | checked by | may specialize |
|---|---|---|---|
| `#![blaze::specialization]` | `Blaze` | blaze's subset | yes |
| `#![feature(min_specialization)]` | `Rustc` | rustc's rule, unsafe markers allowed | yes |
| `#![feature(specialization)]` only | `Unchecked` | nothing, as rustc | yes |
| neither | `Off` | impls of `#[blaze::specialization_trait]` traits only; an impl of a `#[rustc_specialization_trait]` trait is refused as unstable | no |

Use the [native impl ordering](../../../compiler/src/rust/types/solve/specialize.zig).
Look up an item on the nearest ancestor that defines it. Leave a default method
out of line until its arguments settle. Check region handling against rustc on
the pinned standard library before enabling the extension.

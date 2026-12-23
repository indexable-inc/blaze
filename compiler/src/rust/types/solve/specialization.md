# Sound specialization

Specialization (RFC 1210, tracking issue rust#31844) has been unstable since 2015. The full
feature is unsound because codegen erases lifetimes: an impl that applies only when `'a ==
'static`, or when two lifetimes are equal (`impl<T> Tr for (T, T)`), can't be selected after
erasure, so typeck and codegen pick different impls (aturon, "Shipping specialization: a
story of soundness", 2017, with withoutboats' follow-up in the same internals thread). std
ships the sound core, `min_specialization`, behind a feature, plus an unsound escape hatch,
`#[rustc_unsafe_specialization_marker]`, used for `Copy`, `TrustedLen` and `FusedIterator`.

Blaze accepts Rust’s `min_specialization` and `specialization` feature gates.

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

`check_specialization_validity` (E0520) also applies. Walking up the impls an impl specializes,
the first one with the overridden item must mark it `default` or be a `default impl`, and one
without it passes the question up only if it is a `default impl`. The error is at the
overriding item and names both impls and the item.

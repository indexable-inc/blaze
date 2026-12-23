---
status: plan
phase: unstarted
summary: "When a sealed trait can make a blanket impl local without invalidating upstream coherence."
date: 2026-11-02
---
# Sealed traits and orphan impls

Let crate L declare `#[blaze::sealed] trait S {}` and implement a foreign trait
for every `T: S`. The test for soundness is whether L could write each expanded
impl by hand without any other crate gaining a conflicting impl.

## The hazard (why "just turn the orphan check off" is unsound)

From the IRLO thread "Allow disabling orphan rules for applications" (steffahn's posts) and
rust-lang/rust#136979:

1. **Coherence negative reasoning upstream.** Crate `up` has `impl<T: Tr> Other for T` and
   `impl Other for Foo`; `up`'s overlap check accepts them because `Foo: Tr` cannot hold: `Tr`
   and `Foo` are both `up`'s, so by the orphan rule no other crate can add that impl
   (`trait_ref_is_knowable`). A downstream orphan `impl Tr for up::Foo` makes `Foo: Other`
   ambiguous between two impls that were each checked in a world without it.
2. **Codegen upstream.** `up` monomorphizes knowing `Foo: !Tr`: a vtable slot whose method has
   `where Self: Tr` gets a stub; std's internal specialization picks the general impl. The same
   instance built downstream picks the other one. Two answers for one instance.
3. **Auto-trait and marker reasoning.** Explicit impls of auto traits change auto-impl
   candidates for everything that contains the type (rustc's E0321).
4. **Associated types.** Two impls that both apply give two values for `<Foo as Tr>::Assoc`,
   a safe transmute (Boxy, "An Incoherent Rust", 2026-03-23).

The orphan rule's real job: every impl that could exist has exactly one crate that may write
it, and every crate that can name the trait-ref also sees that crate. A relaxation is sound
exactly when it keeps that property, or when blaze replaces it with a check run where all the
impls involved are visible and re-runs every result that assumed the property.


## Checks in the sealing crate

1. Check every crate that can name S, including dependency bodies. Reject any
   outside impl of S or outside trait that includes S transitively in its
   supertraits, including `where Self:`. Otherwise a downstream trait object
   can implement S without an explicit impl.
2. Require S to be non-auto and every implementing type local to L by the orphan
   walk. Reject aliases and parameters exposed through fundamental types. Walk
   all arguments of a fundamental type as Rust does, including the case where
   a second argument could supply a downstream local type.
3. Count a parameter as local only with a direct bound on such a closed trait
   defined in L. The same predicate governs orphan and uncovered-parameter
   checks. Try all bounds so reordering them cannot affect acceptance.
4. Apply the extra checks only where ordinary Rust would reject the impl.
   Refuse negative impls, auto or fundamental traits, and traits with built-in
   solver or language checks. Require every sealed parameter to be sized so
   no trait object can add an implicit instance.
5. Reject any other uncovered parameter without a closed sealed bound.
   Otherwise `impl<T: S, U> F<U> for T` could overlap a downstream
   `impl F<DLocal> for l::A`. A covered `F<Vec<U>>` avoids this.
6. Check overlap against every visible impl, including derived, blanket and
   reservation impls. Refuse specialization here. Name both conflicting impls.
7. During coherence, exclude downstream impls of S from consideration.
   Preserve possible upstream conflicts.

Key each answer on the sealed declarations, all impls of the bounds and
foreign trait, and the traits read to check candidate predicates. A newly
sealed trait must invalidate dependent checks.

## Workspace coherence domain

Declaration: `[workspace.metadata.blaze] coherence-domain = ["a", "b", "c"]` in the workspace
root manifest only, path members only. The key in a member's own manifest, or in any registry
or git package, is refused with an error (a published crate can never opt its dependents in).

Semantics: an impl in domain member Y passes the orphan check when its trait or its local key
type is defined in any domain member. To stay sound:

1. **Domain view for solving.** Every query that reasons about impls (the solver, coherence,
   method resolution, codegen's impl lookup, vtables, specialization) for a domain member runs
   with the domain root view: the impls of all domain members and their dependencies.
   The crate a solve is for becomes a coherence view (a crate, or a domain). This removes
   hazard 2.
2. **Negative reasoning re-checked.** Each member's overlap check runs in the domain view
   (hazard 1).
3. **Whole-domain overlap check** at the root: E0119 across members.
4. **What stays refused** (typed errors naming both impls): an orphan impl whose trait and type
   are both from outside the domain; an orphan impl of an auto trait or a builtin-checked lang
   item; a domain member depended on by a crate outside the domain.
5. **Keys.** The view is part of every key of a query that reads impls; the domain list is an
   input whose digest goes into each member's unit key.

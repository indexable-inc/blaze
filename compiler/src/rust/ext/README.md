# Blaze extensions in the Rust front end

This tracks the [historical probes](../../../../docs/plan/design/extensions.md#2-the-probe)
and the additional forms in the [edition](../../../../docs/plan/design/edition.md)
and [contextual traits](../../../../docs/plan/design/contextual-traits.md) plans.
A stage names the coverage verified in this front end. Accepting an inert attribute
does not count. `pending` means no verified coverage here. Use `done` only when all
applicable stages work and link the exact Zig test name to its file.

| Feature | Written form | State | Test |
|---|---|---|---|
| Edition | `edition = "blaze-2026.11"` | done | [rust.ext_types edition](types/edition.zig) |
| Error unions | `A \| B` | syntax, names, items, body | [rust.ext_types canonical sets and injection paths](types/unions.zig) |
| Union widening | `f()?`, coercion | body, flow | [rust.ext_types canonical sets and injection paths](types/unions.zig) |
| Member match and remainder | `match e { A { .. } => a, rest => b }` | body, flow (as for every enum, not yet when the payload moved out needs a drop) | [rust.ext_types member match reaches the held value](types/unions_flow.zig) |
| Pattern types | `T is 1..=3` | syntax, names, items (ranges) | [rust.items range pattern endpoints and alternatives](../items/lower.zig) |
| Variant refinement | `T is T::A` | pending | — |
| Arbitrary integers | `u1` through `u128`, `5u3`, in every edition | names, items, body, layout; code refuses them | [rust.ext_types integer literals and shadowing](types/integers.zig) |
| Packed bits | `#[blaze::bits]` | pending | — |
| Capability parameters | `fn f() using a: A {}` | pending | — |
| Capability bindings | `with a = value { f() }` | pending | — |
| Named implementations | `impl W: Trait for T {}`; impls of one name in one scope form one witness, and supertraits must be written out, not derived | syntax, names, items, body | [rust.ext_types named impls are refused by name](types/witness.zig) |
| Witness types | `T via W`; inherent methods and fields need a conversion to `T` first | syntax, names, items, body, flow; code refuses the cast by name | [rust.ext_types witnesses never meet another impl](types/witness.zig) |
| Scoped selection | `with W { f(x) }` | pending | — |
| Witness conversion | `#[blaze::converts(T)]` | pending | — |
| Implementation capabilities | `impl W: Trait for T using log: Log {}` | pending | — |
| Records | `{ a: T, b: U }` | pending | — |
| Named arguments | `f({ a: x })` | pending | — |
| Default arguments | `opts: { a: bool = false }`, `f({ .. })` | pending | — |
| Views | `&self.{a}` | pending | — |
| Unique references | `&uniq T` | pending | — |
| Handles | `#![blaze::handles]`, `#[lang = "blaze_handle"]` | pending | — |
| No reference counting | `#[blaze::norefcount]` | pending | — |
| Implied bounds | `#![feature(blaze_implied_bounds)]` | pending | — |
| Anonymous parameters | `fn f(x: _)` | pending | — |
| Constant predicates | `where const { COND }` | pending | — |
| Generic constant expressions | `[T; N + 1]` (`blaze_const_exprs`) | pending | — |
| Sealed traits | `#[blaze::sealed]` | pending | — |
| Specialization | `#![blaze::specialization]` | pending | — |
| Specializable traits | `#[blaze::specialization_trait]` | pending | — |
| Drop policy | `#[blaze::drop(early)]`, `#[blaze::drop(scoped)]` | pending | — |
| Early drop | `#![blaze::early_drop]` | pending | — |
| Contextual teardown | `#[blaze::drop_with]` | pending | — |
| Pipes | `x \|> f(a, _)` | pending | — |
| Postfix match | `x.match { ... }` | pending | — |
| Effect checking | `#![blaze::effects]` | pending | — |
| Effect rows | `#[blaze::expect(...)]`, `fn() expect(...)` | pending | — |
| Legacy effect declaration | `#[blaze::may(...)]` | pending | — |
| Allocation | `#[blaze::noalloc]` | pending | — |
| Blocking | `#[blaze::nonblocking]` | pending | — |
| Panic | `#[blaze::nopanic]` | pending | — |
| Purity | `#[blaze::pure]` | pending | — |
| Memoization | `#[blaze::memo]` | pending | — |
| Caching | `#[blaze::cache]` | pending | — |
| Request handling | `#[blaze::answers_request]` | pending | — |
| Bounded work | `#[blaze::bounded_turn]` | pending | — |
| Lock checking | `#[blaze::lock_checked]` | pending | — |
| Suspension | `#[blaze::may_suspend]` | pending | — |
| I/O isolation | `#[blaze::sans_io]` | pending | — |
| Capability checking | `#![blaze::capabilities]` | pending | — |
| Position rendering | `#[blaze::renders_positions]` | pending | — |
| Linearity | `#[blaze::linear]` | pending | — |
| Consumption | `#[blaze::consumes]` | pending | — |
| Held resources | `#[blaze::holds]` | pending | — |
| Required handling | `#[blaze::must_handle]` | pending | — |
| Program lifetime | `#[blaze::program_lifetime]` | pending | — |
| Trust | `#![blaze::trust(...)]` | pending | — |
| Canonical encoding | `#![blaze::canonical_cbor]` | pending | — |
| Policy fields | `#[blaze::policy]` | pending | — |
| Pairing | `#[blaze::pairs_with]` | pending | — |
| Check elimination | `#[blaze::checkfree]` | pending | — |
| Invariants | `#[blaze::invariant(...)]` | pending | — |
| Proven unreachable | `blaze::unreachable!()` | pending | — |
| Overflow lint | `blaze::implicit_overflow` | pending | — |
| Cast lint | `blaze::lossy_as` | pending | — |
| Theorems | `#[blaze::theorem]` | pending | — |
| Verification clauses | `requires`, `ensures`, `decreases`, `recommends` | pending | — |
| Contract testing | `#[blaze::contract_test]` | pending | — |
| Compile-time iteration | `inline for` | pending | — |
| Computed fields | `x.[f]` | pending | — |
| Static constants | `const static {}` | pending | — |
| Reflection | `#[blaze::reflect]` | pending | — |
| Marks | `#[blaze::mark(M)]` | pending | — |
| Attribute definitions | `#[blaze::attr]` | pending | — |
| Reflected types | `type_of!(desc)` | pending | — |
| Multiple target versions | `#[blaze::multiversion]` | pending | — |
| Portable SIMD | `#![blaze::simd]`, `native_lanes!()` | pending | — |
| Differentiation | `#[blaze::differentiable]` | pending | — |
| Loop dispatch | `#[loop_match]`, `#[const_continue]` | pending | — |
| Tail calls | `become f()` | syntax, body lowering | — |
| Extension crates | `blaze-ext` | retired with the old host, see [history](../../../../docs/plan/design/extensions.md) | — |

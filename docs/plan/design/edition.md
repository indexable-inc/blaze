---
status: plan
summary: "Blaze edition defaults, dual canonical projection, expression syntax and the staged language changes."
date: 2026-11-09
---
# The blaze edition

Rust has the hard part right: ownership, traits, enums, no null, no exceptions. Its friction
comes from two places. It asks for marks that tell the reader nothing (`.clone()` on an `Arc`),
and it is silent about what the reader needs (does this function touch the disk, allocate,
panic?). The edition fixes both directions.

```toml
[package]
edition = "blaze-2026.11"
```

See [edition selection](std.md#the-blaze-edition-opting-in) for the manifest and standard
library. Edition selection is per package, including dependencies.

## What belongs in an edition

The best design we know, with no duty to look like Rust. Only Rust editions keep Rust's meaning.
A feature that cannot change valid Rust may work in every edition too. See the
[philosophy](../../philosophy.md#2-rust-always-works-and-blaze-is-its-own-language) and
[how the two mix](contextual-traits.md#what-an-edition-may-change).

## Safe by default

[`BlazeEdition`](../../../crates/edition/src/lib.rs) defines the policy for `blaze-2026.11`.
Crates default to `#![forbid(unsafe_code)]`. Production code denies `unwrap`, `expect`,
`panic!`, `todo!`, `unimplemented!`, `unreachable!`, unchecked indexing and narrowing `as`.
Name every finite enum variant, order observable and hashed collections deterministically,
and [bound wire counts and recursion](using-alloc-unification.md#safety-packs-14).
Closed effects by default begin in `blaze-2027`.

Use [`bstd::cap::Vec<T>`](using-alloc-unification.md) with `using alloc`. It stores zero
allocator bytes. Use `blaze_own::cap::BrandedVec<'id, T>` when growth and teardown must
prove allocator identity. `blaze-own` removed unused containers and several unbranded teardown methods.
`blaze::legacy_vec_in_blaze_edition` flags legacy containers.

From `blaze-2026.11` onward, `BlazeEdition::denies_macros()` bans Rust declarative and
procedural macros. The [proc-macro hook](../../../crates/blaze-proc-macro/src/hook.rs)
forwards the optional Blaze edition from `ExpandCx` to [expansion](../../../crates/blaze-expand/src/expand.rs),
which rejects user macros when that edition is present. Compiler built-ins remain available.
Rust 2015–2024 retain [macro compatibility](proc-macros.md). Read manifest policy
from `PackageEdition`. The syntax-only `Edition` uses Rust rules even for Blaze packages.

Use `#[blaze::reflect]` and `inline for` to traverse fields or variants.
`BlazeEdition::enables_comptime_type_fns()` sets the policy for
[`comptime fn(...) -> Type`](comptime.md) to synthesize structs and enums.

## Dual canonical projection

The design gives one content-addressed semantic graph two deterministic exports.

- The GitHub `.rs` mirror renders normalized source for review. Repeated export of the
  same graph must produce identical bytes, independent of checkout paths and traversal order.
- The compact `.cdb` snapshot encodes items and their references as lossless S-expressions.
  Import must reconstruct the graph and reproduce every semantic `ItemId` bit for bit.
  Reject a mismatched identity. Re-export must reproduce the snapshot bytes.

This is a format contract. The checkout has [content keys](../../../crates/blaze-ids/src/lib.rs)
and [local demand indices](../../../crates/blaze-lazy-demand/src/lib.rs). A local `ItemId(u32)`
cannot serve as the persistent identity. The snapshot codec and round-trip proof remain open.

## Omitted types

Where the expected type is known, `.Foo`, `.Foo(x)`, `.Foo { a }` and `.{ a: 1, .. }` leave it out,
in expressions and patterns. Only that type is searched: its variants, inherent constants and
inherent functions that return it. An unknown type is refused, never guessed. The
[Rust front end](../../../compiler/src/rust/extensions.md) checks this in every edition; the
older compiler still refuses it.

## Pipes and postfix match

The [parser](../../../crates/parser/src/grammar/expressions.rs) and
[ZIR](../../../crates/blaze-zir/src/body/desugar.rs) support left-associative pipes
and postfix match in `blaze-2026.11`.

- `x |> f` calls `f(x)`. `x |> f(a)` calls `f(x, a)` and `x |> obj.m(a)` calls `obj.m(x, a)`.
- `x |> f(a, _)` calls `f(a, x)`. Only one direct argument may be `_`.
  ZIR diagnoses nested or repeated placeholders such as `f(g(_))` or `f(_, _)`.
- `x |> match { ... }` and `x.match { ... }` both
  [lower to](../../../crates/blaze-zir/src/body/machine.rs) `match x { ... }`.
  Postfix binds tighter than a pipe. Match the whole result with
  `(x |> f(a, _)).match { ... }` or `x |> f(a, _) |> match { ... }`.

The input evaluates once, before the stage. ZIR binds it to a hygienic temporary
when substitution could reorder effects or change a local read.

The [formatter](../../../crates/blaze-fmt/src/parse/lower/mod.rs) rejects `PIPE_GT`.
Its [printer](../../../crates/blaze-fmt/src/matches.rs) supports postfix match, but
[AST lowering](../../../crates/blaze-fmt/src/parse/lower/expr.rs) selects prefix form.

## Row shorthand and scaled literals

Both [short forms](quoted-code.md) work in every edition. In a call or method argument,
`.name` reads a row field. The nearest argument becomes a closure, so
`f(.name.ends_with(".rs"))` means `f(|row| row.name.ends_with(".rs"))`.
`.Name`, `.name(x)`, `.name { a }` and a name followed by `::` still leave out the type.
So does `.name` outside an argument or inside a block, closure or struct literal
within it.

A scaled decimal literal gives an untyped integer. `1.5k` means `1500` and
`4KiB` means `4096`. A fractional result is invalid.

## Design criteria

Three tests decide what goes in:

1. **Write what informs.** A mark stays only if it tells the reader something the checker could
   not tell them more cheaply.
2. **Infer everywhere, and show it when asked.** Effects, views and contexts may be left out of
   any function. The editor and one command show the full signature.
3. **Each addition deletes something**: a pattern, a crate or a tool people use today.

## The changes

Each is its own feature attribute first (`#![blaze::handles]`, ...), usable in any crate, and the
edition turns them all on. The spec column is where the design lives; this page does not repeat
it.

| # | change | deletes | spec | size |
|---|---|---|---|---|
| 1 | **Handles copy themselves.** `Handle` marks types whose clone is a second reference to the same thing (`Arc`, `Rc`, channel senders, interned ids). Where a handle would be moved and is used again, it is copied; the last use moves. | `.clone()` on handles, clone-then-move blocks | here | small |
| 2 | **Error unions.** `A \| B` in type position is an anonymous enum, order-free; `?` widens a smaller set into a larger one; `match` on it is exhaustive. | error enums, `From` impls, `anyhow`, `thiserror` | [error-sets](error-sets.md), here | medium |
| 3 | **View types.** `fn old_keys(&self.{lru})` says which fields a method borrows. | structs split to please the borrow checker | here | medium |
| 4 | **Records and named arguments.** `{ a: T, b: U }` is a type, equal to any record with the same fields; fields may have defaults. | builders, options structs, one-off structs | [records](records.md) | medium |
| 5 | **Capabilities as parameters.** With [bstd](std.md), a function touches only what it is handed, so one with no `Fs` or `Dir` parameter cannot reach the disk. Use `using` to declare a capability and `with` to bind it. | ambient files, clock, network, allocator | [std](std.md) | large |
| 6 | **Effects are what a function is expected to do.** `#[blaze::expect(panic, alloc, block, diverge)]` lists a function's effects exactly: an unlisted one is checked absent, and a word of its own list is checked present; a module's `#![blaze::expect(..)]` is the default of the functions in it; pure is derived; ambient, unsafe and may-suspend follow the same form; a function that takes a closure does what the closure does. | `async`/`await`, and the async, const and `try_` twins of every API | [effects](effects.md), [extensions](extensions.md) 6.3 | medium |
| 7 | **Values that must be used up.** A `#[blaze::linear]` value cannot be dropped; every path hands it to a function that takes it by value. | forgotten commits, drop bombs | [linear](linear.md) | medium |
| 8 | **Contracts and pattern types.** `requires` and `ensures` on a function; `usize is 1..` puts a range in the type, and `Conn is Conn::Open { .. }` a variant. | preconditions in doc comments, restated checks, `unreachable!()` after a match already made | [contracts](contracts.md), here | medium |
| 9 | **Compile-time reflection.** `inline for f in fields_of::<T>()` in ordinary typed code. | derive boilerplate | [comptime](comptime.md) | large |
| 10 | **`&uniq T`.** The unique reference is spelled for what it guarantees. `&mut T` means the same and is the old spelling. | the belief that `&` means immutable and `&mut` means mutable | here | small |
| 11 | **Early drop.** A value whose destructor only frees memory (`Vec`, `String`, `Box`, a struct of them, a type marked `#[blaze::drop(early)]`) is dropped after its last use; a guard keeps its scope. `#![blaze::early_drop]`. | `drop(x);` written to end a borrow, blocks opened to end one, memory held to the end of a long function | [early-drop](early-drop.md) | medium |
| 12 | **Portable SIMD.** The pinned nightly's `core::simd` with no `#![feature]`, `simd::native_lanes!`, and `#[blaze::multiversion]` (`#![blaze::simd]`). Requires no new syntax. | `#![feature(portable_simd)]`, per-architecture `core::arch` code, hand-written feature dispatch | [simd](simd.md) | medium |

Gates added since, each off unless a crate asks (the table above lists changes, these are the
features some of them are written with):

| gate | what | spec |
|---|---|---|
| `#![feature(blaze_comptime)]`: `where const { COND }` | a where predicate that is a `bool` constant over the generic parameters; a blanket impl gated on it derives a trait from a type's shape | [ownership](ownership.md) |
| `#![feature(blaze_const_exprs)]` | const generic arguments and array lengths that are expressions over generic parameters, unified by value or by a normal form | [ownership](ownership.md) |
| `#[blaze::holds]` | a type that holds its type arguments where no field shows it, so a handle over a linear value is linear (part of change 7) | [linear](linear.md), rule 7 |
| `#![feature(blaze_implied_bounds)]` | the bounds a struct, enum, union or trait declares hold in every function, impl and trait whose header names it, unwritten | [implied bounds](implied-bounds.md) |
| `#![feature(blaze_anon_params)]` | a `_` type argument in a parameter or impl header introduces a parameter bounded by its position (`fn len<T>(p: &Pool<T, _>)`) and enables implied bounds | [implied bounds](implied-bounds.md) |

### Selected language rules

**1. Handles.**
- `Handle` is a marker trait with `Clone` as its supertrait; implementing it promises the clone
  is cheap, cannot fail and yields the same object. `Vec`, `String` and maps are never handles:
  their clones allocate and make a different value, and stay written.
- A use of a handle that would move it, when the handle is used again on some later path, is a
  copy. The last use on every path is a move, so nothing is counted twice needlessly. A closure
  that must own its captures takes a copy of each handle it names.
- No mark at the use (upstream's experiment writes `cfg.use`): it tells the reader nothing. Where
  the cost matters, `#[blaze::norefcount]` on a function, an effect beside `noalloc`, makes each
  implied copy an error naming the line.
- Observable difference: a value lives until its last copy drops, and `Arc::strong_count`,
  `get_mut` and `try_unwrap` can see copies. So it is edition-only, never on ordinary Rust.

**2. Error unions.** (What is built, its cost and bstd's port: [error-sets](error-sets.md).)
- Members are concrete named types at first; a type parameter in a union is refused (with two
  parameters equal, `T | U` would be ambiguous).
- Layout is an enum with one variant per member, sorted by the member's type identity, so the
  same set is the same type in every crate.
- `Err(e: io::Error) =>` matches by member. `?` converts when the source set is a subset of the
  target's; otherwise the error names the member that is missing.
- **Unions are not only for errors.** `type AnySpec = OsSpec | VmSpec | WasmSpec;` is the closed
  family "one of these", with no wrapper enum to declare and no `From` impls to keep in step.
- **A union implements a trait when every member does, by delegation**: calling a method calls
  the held member's. An associated type of the union is the union of the members' (`Spec::Sandbox`
  of `AnySpec` is `OsSandbox | Vm | WasmSandbox`), so one call maps a family onto another. A
  trait whose methods take a second `Self` by value or reference (`PartialEq`, `Add`) is not
  delegated, since the two values might hold different members; `Debug`, `Display`, `Error`,
  `Clone` and `Hash` are.
- **One arm can handle every member**: `match x { each v => f(v) }` checks `f(v)` once per
  member type and is the delegation rule written by hand, for when no trait fits.

**3. View types.**
- `&self.{a, b}` and `&mut self.{a}` borrow only those fields; two calls whose views are disjoint
  do not conflict. Private methods have their view inferred from the body; a `pub` method writes
  it, since narrowing it later is a promise and widening it breaks callers.
- A view is part of the method's type for the borrow checker only; layout and ABI are unchanged
  (the method still receives the whole pointer).

**4. Records.** (Spec: [records](records.md).)
- `{ path: PathBuf, size: u64 }` is structural: field names and types, in any order. It has
  `Clone`, `Debug`, `Eq`, `Hash` and `Default` when its fields do, as a tuple has. To give it
  methods or other traits, name it.
- A record parameter with defaults is how arguments are named:
  `fn open(path: &Path, opts: { create: bool = false, mode: u32 = 0o644 })`, called as
  `open(p, { create: true, .. })`.
- Layout is the fields sorted by name then laid out as `repr(Rust)`, so equal records are one
  type everywhere.

**5. Capabilities.** Declare a requirement with `using alloc: Alloc<'_>` and supply
it with `with alloc = frame.provide() { ... }`. See [allocator capabilities](using-alloc-unification.md).

**10. `&uniq` and `let` vs `let mut`.**
- `&uniq T`, `&uniq self`, `&uniq expr` and `ref uniq` in patterns are exactly `&mut T`,
  `&mut self`, `&mut expr` and `ref mut`: the same type, so code in the two spellings mixes
  freely, across crates too. `uniq` is a keyword only in those positions.
- What `&` and `&uniq` promise is aliasing: shared, or unique. Whether the target can change
  follows from that (unique: yes; shared: only through a cell or a lock), which is why
  `&Atomic<u32>` can be written to and the old names mislead.
- **`let` vs `let mut`:** Under the Blaze edition, `let x = ...;` permits taking `&uniq x`
  directly (borrow checking enforces uniqueness), while `let mut x` is reserved strictly for
  rebinding the local (`x = ...`, `x += ...`). The `blaze::mut_for_uniq_borrow` lint flags and
  mechanically auto-fixes `let mut x` bindings that are never rebound and only uniquely borrowed.
  `*mut T` and `*const T` stay.
- Diagnostics and docs say "shared" and "unique" in every crate; under the gate they print
  `&uniq`.
- **Function-type effects (`blaze-ty::effect_ty`):** `FnHeader` packs an explicit 4-bit
  `EffectSet` (`panic | alloc | block | diverge`) into bits `10..15` (`fn(u32) -> u32 expect()`),
  with effect subtyping (`fn() expect() <: fn() expect(alloc) <: fn()`) and polymorphic
  `EffectRow` (`expect(base | e)`) for higher-order callbacks and `dyn Fn` trait objects.

**8. Pattern types cover enum variants.** (The rest of change 8 is in [contracts](contracts.md).)
- `T is PAT` is `T` restricted to the values that match `PAT`. A range is one case
  (`usize is 1..`); a variant is another: `Provider is Provider::Host(_)`,
  `Option<T> is Some(_)`, `Conn is Conn::Open { .. } | Conn::Draining { .. }`. There is no
  separate "variant type" feature.
- **Same bytes.** A narrowed value has the enum's layout, so `T is PAT` to `T`, and
  `&(T is PAT)` to `&T`, are free and implicit. The other direction needs proof.
- **A constructor has the enum's type** (`Some(x)` is an `Option`), as today. Narrowing happens
  in two places only: where the type is written, and where control flow proves it. In a `match`
  arm or after `if let`/`let else`, the scrutinee, when it is a local that is not reassigned, has
  the type narrowed to that arm's pattern, and can be passed to a function that asks for it.
- **A `match` on a narrowed type needs only its variants**, and a field of the variant can be
  read directly (`conn.socket` on a `Conn is Conn::Open { .. }`): no `unreachable!()`, no second
  match.
- **A unique reference cannot change the variant.** Through `&uniq (T is PAT)` the fields may be
  written, but the whole value may not be assigned or swapped, since that could store a value
  outside `PAT`.
- With error unions: handling one member in a `match` leaves the rest narrowed
  (`E is not io::Error` is written as the union of the remaining members).

## What the edition removes

The table includes both edition defaults and proposed removals.

| removed | instead |
|---|---|
| lossy `as` casts (truncating, sign-changing, float to int, pointer to int) | `From`, `TryFrom`, the named methods (`wrapping_`, `cast_signed`), `ptr::addr` |
| integer arithmetic whose overflow is the profile's (`+ - * << >>`, unary `-`) where blaze can't show it fits | `checked_*`, `wrapping_*`, `saturating_*`, `overflowing_*`, or a check that bounds it ([explicit-overflow](explicit-overflow.md)) |
| `async` and `await` | the inferred may-suspend effect |
| the ambient file, clock, network, environment, process and thread APIs | capabilities of [bstd](std.md) |
| the global allocator | an allocator the code was handed |
| global mutable state: `static mut`, a `static` with interior mutability, thread-locals | a value someone owns and passes, or a context |
| `unsafe` outside the trusted list | safe code, or a reviewed entry in the list |
| the spelling `&mut` | `&uniq` |
| `macro_rules!` and procedural macros | typed reflection and compile-time type functions |

Traits gain context-dependent impls ([contextual-traits](contextual-traits.md)). Coherence itself is
unchanged.

Not touched: ownership and borrowing, monomorphization, enums and `match`, `Result` and `?`,
`unsafe` as a marked boundary, and the syntax everything else already reads.

## The lints

Pack 3 ships these four [token lints](../../../crates/blaze-lint/src/rules.rs).
The macro rule covers Blaze editions, including tests. The other three cover production code.

| lint | flags | fix |
|---|---|---|
| `blaze::no_macros_in_blaze_edition` | `macro_rules!` and proc-macro definitions | use typed functions or reflection |
| `blaze::lossy_map_err` | `map_err` drops the cause | preserve it or propagate an error union |
| `blaze::ignored_fallible_result` | `let _ =` discards a known fallible call | handle the result or propagate with `?` |
| `blaze::unused_non_unit_return` | a statement discards a syntactically identifiable non-unit value | use the value or remove the expression |

The broader migration plan includes the following rules. Enable the `blaze::edition`
group with `#![warn(blaze::edition)]` and apply available fixes with `blaze check --fix`.

| lint | flags | fix |
|---|---|---|
| `blaze::as_cast` | every `as` cast | `T::from(x)` when lossless; else the named widening, truncation, sign change, rounding or pointer method |
| `blaze::implicit_overflow` | integer `+ - * << >>`, unary `-`, compound forms and value-losing casts the prover can't show fit; `strict_*`, `pow`, `abs`, `sum` | `checked_*` with `?` and `try_from` in an `Option` function, `try_from(x)?` where the error takes `TryFromIntError` |
| `blaze::global_state` | a `static mut`, a `static` whose type has interior mutability (an atomic, a lock, a cell), a `thread_local!` | none: says where the state is used, so its owner can be chosen |
| `blaze::async_fn` | `async fn`, `async` blocks, `.await` | none until the inferred may-suspend effect is the runtime of the crate |
| `blaze::ambient` | reaching ambient IO (the effect of [std](std.md)) | none: names the capability to take |
| `blaze::global_alloc` | allocating from the global heap | `new_in(..)` when an allocator is in scope |
| `blaze::untrusted_unsafe` | `unsafe` outside the trusted list | none |
| `blaze::mut_ref` | `&mut` and `ref mut` where `&uniq` is available | rewrites to `&uniq` and `ref uniq` |
| `blaze::handle_clone` | `.clone()` on a `Handle` (once change 1 exists) | removes it |
| `blaze::error_wrapper` | an error enum that is only `From` variants (once change 2 exists) | rewrites to a union |
| `blaze::undeclared_effect` | a function that may panic, allocate from the global heap, block or not return where its `#[blaze::expect(..)]`, its trait method's, a module's default or the gate (`#![blaze::effects]`) does not allow it ([effects](effects.md)); `deny` wherever something is declared | writes the list with the missing words: under the gate, `#[blaze::may(..)]` with exactly the inferred effects on every function that needs one |
| `blaze::unfulfilled_effect` | a word of a function's own list for an effect it is proved not to have, private or public; `deny` | takes the word off |
| `blaze::negative_effect` | `#[blaze::nopanic]`, `#[blaze::noalloc]`, `#[blaze::nonblocking]` where effects are declared positively | rewrites to the `#[blaze::expect(..)]` they stand for |
| `blaze::many_bools` | a call passing two or more bare `bool` literals by position ([records](records.md), change 4) | none: suggests a record parameter |
| `blaze::options_struct` | a function whose last parameter is a struct used only as its options (once change 4 is in a release; not built) | none at first |
| `blaze::unmarked_pure`, `unmarked_nopanic`, `unmarked_noalloc`, `unmarked_nonblocking` | a function the effects walk proves has that property and that lacks its attribute; `pub` functions by default, every function with `unmarked-effects-private = true` | adds the attribute; never one the check would then refuse |
| `blaze::unused_guard` | `let _ = expr;` where `expr`'s type keeps its scope's drop (a guard): it is dropped at once (once change 11 exists) | `let _guard = expr;` |
| `blaze::program_lifetime` | a type declared `#[blaze::program_lifetime]` whose instances could not all live until exit ([facts](facts.md)); `deny` wherever the attribute is | none |
| `blaze::could_be_program_lifetime` | a private struct with no `Drop` whose every instance is leaked or built into a `static` | none: names where instances are kept and the gain |
| `blaze::could_be_ref32` | a field of a holder stored many times that holds a program-lifetime type by `&'static`, `Arc`, `Rc` or `Box` | the field becomes `Ref32<T>` when it is a private `&'static T` every literal writes from a `Ref32` |
| `blaze::derivable_by_reflection` | a derive that reflection covers (once change 9 exists) | none at first |
| `blaze::proc_macro_derive`, `proc_macro_attribute`, `proc_macro_fn_like` (the group `blaze::proc_macro`) | a procedural macro defined in the workspace, by name and kind | suggests a generic impl, reflection or a typed function |
| `blaze::build_script_ambient` | a workspace build script's use of the standard library's ambient file system, environment, processes, network or clock, one finding per item with its count: code blaze must run and trace to key | none: names the capability to take |
| `blaze::std_use` | a use of an item of Rust's `std` that [bstd](std.md) replaces or forbids (ambient authority, a hidden cost, a global-heap allocation, a renamed type), by what it resolves to, one finding per item per function with its count; `build_script_ambient` is the same table and walk over a build script | the renames (`Arc` to `bstd::sync::Shared`, ...); none for the rest, which change what a function is handed |

The [readiness switches](../../../crates/blaze-lint-defs/src/ready.rs) govern migration
warnings for derives, attribute macros, build scripts and `std` use. They do not relax
the Blaze edition's expansion rules.

## Order of work

Payoff per unit of compiler work, and what leans on what.

| step | what | needs |
|---|---|---|
| E1 | The lint group with `as_cast`, `global_state`, `async_fn`; turned on in blaze's own crates one at a time | nothing |
| E2 | Handles (change 1) and `handle_clone` | nothing |
| E3 | Error unions (change 2) and `error_wrapper` | nothing |
| E4 | View types (change 3) | nothing |
| E5 | Records and named arguments (change 4) | nothing |
| E5b | `&uniq` (change 10) and `mut_ref` with its fix; blaze's own crates rewritten by the fix | nothing |
| E5c | Pattern types over enum variants, with narrowing in `match` and `if let` (change 8) | nothing |
| E6 | Capabilities as parameters (change 5): blaze's crates on bstd with `using` and `with` | S1 to S3 of [std](std.md) |
| E7 | Effects inferred and declared at the border; closures pass their effects through; `async` removed for crates on the may-suspend effect (change 6) | E6 |
| E8 | Linear values, contracts and pattern types, reflection (changes 7 to 9), each finishing its own spec | their specs |
| E14 | Early drop (change 11) and `unused_guard` | nothing |
| E9 | `edition = "blaze-2026.11"`: everything above on, everything removed an error, `blaze fix --edition` | E1 to E8, S5 |

Every change follows the rules for an extension: semantics in the front end's query crates, the
smallest general primitive, off unless asked for, used by blaze's own crates as soon as it
exists, and a test that a crate not using it builds to the same bytes.

## Why it also gives a REPL

Session bindings are handles, so a later cell copies them and ownership never strands a value.
Records give every intermediate table a type with no declaration. A cell's `with` clause is its
permission request. Effects tell the host which cells are pure and can be cached and replayed.
With live patching for redefinition, the tool and the code base are one language.

## Decided

- **`#[blaze::linear]` is the one name** for a value that must be used up; there is no second
  attribute.
- **Unions hold concrete types only** until a sound rule for parameters exists.
- **Handles need no mark at the use**; the off switch is an effect.
- **Capabilities are explicit.** Bind a provider with `with`.
- **Rust's syntax stays where nothing better is known**, not because it is Rust's.
- **bstd's extern name is `std`** (2026-11-16, [std](std.md#the-blaze-edition-opting-in),
  [toolchain](toolchain.md)): blaze gives the crate bstd under that one name with no manifest
  line; `bstd::..` is a finding whose fix rewrites it to `std::..`.
- **No opt-in to Rust's `std`**: under the edition Rust's `std` has no name in the crate.

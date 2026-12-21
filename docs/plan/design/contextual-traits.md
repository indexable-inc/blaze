---
status: plan
summary: "The native checker tracks source editions and checks explicit witnesses on concrete types. Lowering, scoped selection and capabilities remain planned."
date: 2026-12-21
phase: partial
built: [compiler/src/front/edition.zig, compiler/src/front/macro/source.zig, compiler/src/front/parser/types.zig, compiler/src/sema/typeck/contextual.zig, compiler/src/sema/check/tests.zig]
---

# Editions and contextual traits

## Today

The native compiler reads Cargo editions, including inherited editions. A file keeps
only the offsets where expansion changes the edition. A path's file and token identify
its source edition. Signature caching includes that edition. The body checker uses the
method name's token to decide whether an inherent method declared in Blaze source in
the sysroot can take precedence over an ordinary trait method.

The macro matcher uses the definition's edition for expression fragments, including
`expr_2021`. It screens contextual syntax in Rust fragments. It still scans token
boundaries and does not implement a full Rust grammar. Tests cover mixed template and
capture origins, arm selection, method shadowing and all five ordinary names in Rust
2015, 2018, 2021 and 2024.

The parser accepts `impl Name: Trait for T` and `T via Name`. The checker indexes named
impls separately. For a concrete receiver and a witness in the same scope, it interns
the receiver and witness together, checks calls against the witness's methods and
recognizes the selected trait in simple generic bounds. The layout comes from the
receiver. Direct values, matching references, arrays, slices and tuples can convert.
Tests check both directions of the `BTreeSet` mismatch and diagnostics for fixed and
unsafe traits, unknown witnesses and wrong receivers.

Build and run refuse code generation for `via`. Qualified witnesses, explicit `via`
arguments at call sites, scoped selection and impl capabilities are unsupported.
The checker reports unsupported scopes before attempting inference. It does not yet
implement public escape analysis, full impl conformance, blanket re-solving, derived
supertraits, opt-in struct conversions or the library spelling. The sections below
describe the intended behavior.

Editions: `compiler/src/front/edition.zig`. Fragments: `compiler/src/front/macro/source.zig`.
Syntax: `compiler/src/front/parser/types.zig`. Checking: `compiler/src/sema/typeck/contextual.zig`.
Fixtures: `compiler/src/sema/check/tests.zig`.

### Checking these claims

From `compiler/`, run the matcher, loader and checker regressions together.

```sh
zig build -j4 test -Dfilter=contextual -Dfilter=edition -Dfilter='macro fragment' --summary all
```

- [Macro matching](../../../compiler/src/front/macro/match.zig) selects the arm.
  [Expansion](../../../compiler/src/front/macro/source.zig) tests the provenance of
  template tokens and captures after a second expansion.
- [Workspace loading](../../../compiler/src/sema/workspace/directory.zig) checks
  explicit, inherited and omitted Cargo editions against the arm selected.
- [Checker fixtures](../../../compiler/src/sema/check/tests.zig) check method
  results, completed bodies, container mismatches and refusal before lowering.

## What an edition may change

1. **If rustc accepts a crate, blaze gives it the same meaning.** This holds for every Rust
   edition and has no exceptions.
2. **New features work in every edition.** They use syntax rustc rejects, so they cannot
   change a program that already compiles.
3. **Only the blaze edition may change what valid Rust means.** Where Rust chose badly, the
   fix goes there and nowhere else.
4. **Any crate may depend on any other.** An edition is a property of the source text. After
   name resolution both kinds of crate share one type system.

| Every edition | Blaze edition only |
|---|---|
| `using` and `with`, effect rows, `linear` | overflow in `+ - *` traps in release builds too |
| `T is PAT`, contracts, `proof fn`, `ghost` | `unwrap`, `expect` and narrowing `as` are errors |
| `comptime fn`, `reflect`, error unions | `macro_rules!`, proc macros, `async` and glob imports are errors |
| named impls, `T via W` | the scope's impl is chosen without writing `via` |

Three places where an added feature could break rule 1:

- **Keywords.** `using`, `with`, `linear`, `is` and `via` are contextual. `let with = 1;`
  still compiles.
- **Macro matching.** `$e:expr` in a Rust-edition macro must parse Rust's grammar only.
  Otherwise new syntax would match an arm that used to fall through to the next one.
- **Method lookup.** A new method on a std type can shadow a crate's trait method. Such
  additions are visible only from blaze-edition source, and use the span's edition, as Rust
  does for its own changes.

The check: every crate rustc accepts must give the same tests and output under blaze, with
the new features compiled in.

## The problem with one global impl

Rust allows one `Ord` for a type in the whole program. So sorting by length needs a wrapper
type, a crate cannot implement a foreign trait for a foreign type, and an impl cannot use a
capability such as a file system because nothing can pass it in.

Choosing impls by scope fixes this but is unsound if done simply. A `BTreeSet<str>` built with
one order and searched with another returns wrong answers, and Rust crates contain `unsafe`
code that relies on this never happening.

## The design

An impl may have a name. A named impl is never chosen by itself, so it may overlap others and
may be for foreign traits and types.

```rust
impl ByLength: Ord for str {
    fn cmp(&self, other: &str) -> Ordering { self.len().cmp(&other.len()) }
}

with ByLength {
    names.sort();              // blaze edition: the scope's impl is used
}
sort::<str via ByLength>(names) // any edition: written out
```

**`T via W` is a type.** It has the layout of `T`. It takes the trait from `W`. Any other trait
that `T` gets from a blanket impl is solved again for `T via W`, so `ToString` follows a `Display`
taken from `W`. The rest come from `T`'s own impls. `with W { f(x) }` is shorthand for calling `f` with `T via W` in place of `T`.

That one rule gives the rest:

- **Soundness.** `BTreeSet<str via ByLength>` and `BTreeSet<str>` are different types, so they
  cannot be mixed. Each type still has exactly one impl of each trait, so coherence holds
  below this feature and existing `unsafe` code stays correct.
- **Interop.** A Rust crate's `fn f<T: Ord>` receives an ordinary type with an ordinary impl.
  It needs no change and no special call path. Rust editions can also name the type as
  `bstd::Via<T, W>`.
- **Cost.** None at run time. The choice is part of the type arguments, so specialization,
  caching and incremental checking need no new key. Bodies that never use the trait compile
  to the same code and are shared.

### Converting between `T` and `T via W`

A value converts freely in both directions. A container converts only if its type does not
depend on the trait: `&[T]` to `&[T via W]` is fine, `BTreeSet<T>` is not.

References, slices, arrays and tuples convert. A struct's type parameter converts only if the
struct declares it with `#[blaze::converts(T)]`. The default is no, because `BTreeSet<T>`
does not say in its definition that it depends on `Ord`.

### Supertraits

`W` must supply the supertraits that have to agree with it. `ByLength: Ord` also provides
`PartialOrd`, `Eq` and `PartialEq`, derived from `cmp` unless written out. Taking `Eq` from
`T` would let `a == b` disagree with `cmp`.

### Impls that need a capability

```rust
impl Audited: Write for File using log: Log { .. }
```

- **Blaze edition callee.** Its bound may be met by an impl with `using`. The capability is a
  hidden argument and appears in the caller's signature like any other.
- **Rust edition callee.** It has nowhere to put a hidden argument, and may store the value or
  send it to a thread. So the capability travels in the value: `Audited::new(file, &log)` is
  a pair with the lifetime of `log`, and the borrow checker does the rest.

### Refused

- Two impls for one trait and type in the same `with` scope. The innermost scope wins, and
  within one scope the error names both.
- `via` for `Copy`, `Drop`, `Sized`, `Send`, `Sync` or any unsafe trait. These state facts
  about `T` that a scope cannot change.
- Leaving a `with` scope with an inferred `via` in a public signature. It must be written out.

## Order of work

1. The type checker keeps the source edition on each path and method lookup, and has tests
   for the three hazards above.
2. Named impls in the parser and `via` in type position.
3. `T via W` in the interner, impl selection and conversion.
4. `with W { .. }` in the blaze edition.
5. `using` on impls: hidden arguments for blaze callees, then values for Rust callees.

Done when a blaze crate sorts through the real `alloc` crate with `ByLength`, mixing the two
`BTreeSet` types is an error that names both impls, and ripgrep's tests give the same results
with the feature compiled in.

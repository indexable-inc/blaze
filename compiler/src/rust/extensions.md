# Blaze extensions in the Rust front end

This tracks the forms in the [edition](/compiler/design/edition.md) plan.
A stage names the coverage verified in this front end. Accepting an inert attribute
does not count. `pending` means no verified coverage here. Use `done` only when all
applicable stages work and link the exact Zig test name to its file.

| Feature | Written form | State | Test |
|---|---|---|---|
| [Test declarations](/compiler/design/syntax-without-habits.md) | `test adds_two { assert_eq!(2 + 2, 4); }` in a Blaze module. Only the test runner can invoke the body. Keep `cfg`, `ignore`, `should_panic` and grants on the declaration. | syntax, names, harness | [rust.syntax test declarations are contextual module items in Blaze](syntax/modes_test.zig), [rust.builtin test declarations are reserved for the runner](names/builtin/harness.zig) |
| Build inputs | `blaze-2027` rejects build scripts. Use `const fn` over included data, `cfg` or `if const`, and `#[link]` for libraries. On macOS `#[link(kind = "host")]` binds an extern block to the main executable. `env!("BLAZE_COMPILER_ABI")` gives 16 hex digits identifying compiler and target ABI. | pending verification | [rust.package rejects either script before scheduling even a dependency's host program](package/no_script.zig), [project.archives only the declared host symbol can link without a definition](/compiler/src/project/archives.zig) |
| User macros | `blaze-2027` refuses definitions and calls before expansion. The writer's edition and the defining crate decide. Only macros of core, alloc and std stay. | pending verification | [rust.names the writer's edition and resolved crate decide which macros may run](tests/solve.zig) |
| Callback parameters | In `blaze-2027`, `f: fn(A) -> B` means `f: impl Fn(A) -> B` and `move f: fn(A) -> B` means `move f: impl FnOnce(A) -> B`. A row limits the callback. `mut f` still lends a writable pointer slot. | pending verification | [rust.ownership callback parameters accept captures, items and pointers](tests/ownership.zig) |
| [Found names](names/found-names.md) | `HashMap::new()` without `use` when only one item fits in `blaze-2027` | pending | [rust.names found names consider std and direct dependencies together](tests/solve.zig) |
| Inferred named constants | In `blaze-2027`, `const TABLE = build(size: 8);` when the initializer fixes its type before body checking | syntax, items, body, flow, code, reuse | [rust.syntax inferred named constants](syntax/modes_test.zig), [rust.items inferred named constants](tests/items/written.zig), [rust.calls inferred named constants](tests/programs.zig), [rust.reuse inferred named constants](tests/reuse.zig) |
| Constant text literals | In `blaze-2027`, `ls("src")` can call a `#[blaze::literal] const fn` on the expected type | names, items, body, flow, code | [rust.body literal only converts tokens with a known expectation](tests/body/literal.zig) |
| Literal constructors | In `blaze-2027`, one per type for text, lists and whole numbers. A non-constant call contributes its effects to the caller. | pending verification | [rust.body literal selects by kind and passes the element expectation](tests/body/literal.zig), [rust.body literal charges the caller for the constructor's effects](tests/body/literal.zig) |
| [Value or errors](/compiler/design/signature.md) | `T ! E`, `T ! A \| B`, `T ! _` and `! E` in `blaze-2027`, wherever a type stands | names, items, body, flow, code | [rust.signature a value and its errors are one type wherever a type stands](tests/signature.zig) |
| [Exits](/compiler/design/signature.md#exits) | In a function written `T ! E` in `blaze-2027`, an exit gives `T` and `fail e` the error | names, body, flow, code | [rust.signature an exit gives the value and `fail` an error](tests/signature.zig), [rust.signature exits run](tests/signature.zig) |
| [Clauses](/compiler/design/signature.md) | `never a, b`, `may a`, `requires e`, `ensures e` after the types in `blaze-2027`, in this order | syntax, names, items, body, flow | [rust.signature clauses stand in one order](tests/signature.zig), [rust.signature a clause limits effects as the attribute does](tests/signature.zig), [rust.contracts a condition after the signature is searched as the attribute is](tests/solve.zig) |
| [Value on entry](/compiler/design/signature.md#conditions) | `before(e)` in an `ensures` clause in `blaze-2027`; only the value is kept | syntax, names, body, flow, code | [rust.signature `before` keeps what holds on entry](tests/signature.zig), [rust.contracts a condition compares what a mutable loan holds with what it held on entry](tests/safe.zig), [rust.contracts a value on entry takes part in a proof](tests/safe.zig) |
| [Value that may be missing](/compiler/design/signature.md) | `T?` in `blaze-2027`, wherever a type stands | syntax, names, items | [rust.signature a type with `?` may have no value](tests/signature.zig) |
| [Some errors handled](/compiler/design/signature.md#handling-some-errors) | `f() else { Missing => value }?` in `blaze-2027` | syntax, names, body | [rust.signature `else` handles some errors and `?` passes the rest](tests/signature.zig) |
| [Range of a parameter or an answer](/compiler/design/signature.md#a-range-as-a-type) | `x: 0..100`, `-> -5..=5` and `x: u8 is 1..=9` in `blaze-2027`: the value travels as the integer, the range is a condition | syntax, names, items, body, flow | [rust.signature a range is a condition on a parameter or an answer](tests/signature.zig), [rust.contracts a range in a signature is proved where it can be](tests/safe.zig) |
| Type without values | `Never` in `blaze-2027`, a name that a type of the program can take | names, items, body | [rust.signature `Never` is the type without values](tests/signature.zig) |
| Empty exits | In `blaze-2027`, falling through or a bare `return` calls `Try::from_output(())` for a known return type with unit output | pending verification | [rust.ownership omitted exits call the user's Try implementation](tests/ownership.zig) |
| Collection methods | Import `blaze_iter::Items`. `v.map(f)` borrows and `v.len()` stays available. Options and arrays keep their inherent `map`. Iterators use `Iterator::map`. If the reference itself is an iterator, qualify `Items::map` or `Iterator::map`. | library only, prelude integration pending | [borrowed_pipeline and iterator_precedes_borrow](/packages/iter/src/items/tests.bl) |
| Omitted type | `.Foo`, `.Foo(x)`, `.Foo { a }`, `.{ a: 1, .. }` in expressions and patterns, every edition; the expected type's variants, inherent constants and inherent functions only. `return .Foo` and `break .Foo` need the blaze edition, where older ones read a field access; after a block statement `.foo` is still a method call; a constant is refused as a pattern | syntax, body, flow | [rust.ext_safe a path without its type takes the expected type][safe] |
| Default field values | `struct S { a: i32 = 1 }`, `S { .. }`; not for enum variants | names, body, flow | [rust.ext_safe a path without its type takes the expected type][safe] |
| [Open and sealed](body/sealed.zig) | Public by default, `sealed struct` and `sealed union` in `blaze-2027` | pending | — |
| Edition | `edition = "blaze-2026.11"` | done | [rust.ext_types edition](edition.zig) |
| [Traits given by fields](types/solve/given-traits.md) | `#[blaze::given(format)]` on a trait, `#[blaze::no(Debug)]` in `blaze-2027` | pending | [rust.ext_types given opt-outs belong to the declaring type](tests/given.zig) |
| Error unions | `A \| B` | syntax, names, items, body | [rust.ext_types canonical sets and injection paths](tests/unions.zig) |
| Union widening | `f()?`, coercion | body, flow | [rust.ext_types canonical sets and injection paths](tests/unions.zig) |
| Inferred errors | `fn f() -> Result<T, _>` | names, items, body ([how](items/error_set.zig)) | [rust.ext_types a body says the errors of its function](tests/unions.zig), [rust.reuse a caller reads the errors that a body says and not the body](tests/reuse.zig) |
| Member match and remainder | `match e { A { .. } => a, rest => b }` | body, flow (as for every enum, not yet when the payload moved out needs a drop) | [rust.ext_types member match reaches the held value](tests/flow/unions.zig) |
| Pattern types | `T is 1..=3` | syntax, names, items (ranges) | [rust.items range pattern endpoints and alternatives](items/lower.zig) |
| Variant refinement | `T is T::A` | pending | — |
| Arbitrary integers | `u1` through `u128`, `5u3`, in every edition | names, items, body, layout; code refuses them | [rust.ext_types integer literals and shadowing](tests/body/integers.zig) |
| Plain data and zero bytes | `impl Plain for H {}`, `impl Zeroable for H {}` for the traits marked `#[lang = "plain_data"]` and `#[lang = "zeroable"]`, every edition: the impl is safe to write because the layout proves it, or refuses it at the field at fault. Every field has to implement the trait too. A generic struct is plain data only when its fields are all one type; a generic enum is never proved zeroable. A cast between two types is library code over these traits; `TransmuteFrom` is not answered | items, body, flow, code | [rust.ext_safe the layout proves plain data and zero bytes][safe] |
| Packed bits | `#[blaze::bits]` | pending | — |
| Capability parameters | `fn f() using a: A {}`, every edition; a call takes the value from its scope by type, and as a value (`fn(&A)`) the function shows the parameter. Either side of `where` | syntax, names, items, body, flow, code | [rust.ext_types a using parameter runs with the value in scope](tests/body/given.zig) |
| Capability bindings | `with a = value { f() }`, every edition; two values of one type in one scope are refused | syntax, names, body, flow, code | [rust.ext_types a using parameter comes from its scope or is refused](tests/body/given.zig) |
| Records | `(a: T, b: U)` | partial, unverified. Closed records, rest patterns and updates | [rust.ext_comptime line descriptions](tests/comptime.zig) |
| Named arguments | `f(a: x)` | partial, unverified. `blaze world` reports `named_arguments` at local declarations. `World.nameArguments` proposes one edit set for private scalar functions with direct calls. | [rust.world naming parameters](tests/world.zig) |
| Default arguments | `fn f(a: bool = false)`, `f(a: true)`, `f()` | partial, unverified. Direct calls, closed aliases and method declarations | [rust.ext_named](tests/programs.zig), [omission after an edit](tests/reuse.zig) |
| Views | `&self.{a}` | pending | — |
| Unique references | `&uniq T` | pending | — |
| Implied bounds | `fn total<I>(it: Wrapper<I>) -> I::Item` in `blaze-2027` or with `#![feature(blaze_implied_bounds)]` | pending | [rust.items implied bounds follow the edition of the header](tests/solve.zig) |
| Anonymous parameters | `fn len(pool: &Pool<_, _>)`, `impl Block<_>` for type or const arguments in `blaze-2027` or with `#![feature(blaze_anon_params)]` | pending | [rust.body anonymous parameters are independent and inferred at the call](tests/solve.zig) |
| Constant predicates | `where const { COND }` | pending | — |
| Generic constant expressions | `[T; N + 1]` (`blaze_const_exprs`) | pending | — |
| Sealed traits | `#[blaze::sealed]` | pending | — |
| Drop policy | `#[blaze::drop(early)]`, `#[blaze::drop(scoped)]` | pending | — |
| Early drop | `#![blaze::early_drop]` | pending | — |
| Head temporaries | In `blaze-2027`, `match`, `if let`, `while let`, `let … else` and `for` release temporary guards before the body. Copy a field out or name the guard with `let` to borrow it. A temporary that [only frees memory](flow/early-drop.md#1-which-values) keeps its usual scope. | pending verification | [rust.ownership a head releases its guards before the arm in 2027](tests/ownership.zig), [rust.flow a head borrowing a guard names the guard, a vector of integers can stay](tests/flow/pattern.zig) |
| Contextual teardown | `#[blaze::drop_with]` | names, flow, code | [rust.ext_effects drop_with ends each value once, in reverse order][linear] |
| Postfix match | `x.match { ... }` | pending | — |
| Row shorthand | `f(.a > .b)` means `f(\|row\| row.a > row.b)` in every edition; not as a macro's `$e:expr` | syntax, body, flow, code | [rust.ext_row argument closures and omitted types run natively](tests/row.zig) |
| Scaled literals | `10k`, `2MB`, `4KiB`, `1.5k` are untyped integers in every edition | syntax, names, items, body, code | [rust.ext_types scaled literals run natively](tests/body/integers.zig) |
| What code does, as a number | `blaze_code_digest::<F>()` gives 32 bytes over the instance and all that it reaches. A call that can run unknown code is refused | code | [rust.digest](tests/code_digest.zig) |
| Code of a closure | `blaze_code_of::<F>()` gives the typed body of this instance as a `&'static str` | code | [rust.code blaze_code_of names typed expressions and trait calls](tests/quote.zig) |
| Borrowed text | `f"{x}"` for a text parameter in `blaze-2027` | pending verification | [rust.ownership text keeps typed holes and a constant template without allocation](tests/ownership.zig) |
| Code parameters | `fn once(code check: fn() -> bool)` | pending verification | [rust.ownership a code argument runs once and exposes its expression](tests/ownership.zig) |
| Code evaluation | Direct calls, once per path before effects | pending verification | [rust.flow code must run once on both arms and before a loop or effect](tests/flow.zig) |
| Closure source and template | `blaze_source_of::<F>()` and `blaze_text_template::<F>()` | pending verification | [rust.code source tokens and decoded text belong to the closure type](tests/quote.zig) |
| Effect rows | `fn f() -> T / {io}` in the blaze edition. A row limits the function's own code. What a value of a type parameter does, called or dropped, [counts for the caller](/compiler/design/effects.md#what-a-caller-gives). `fn() expect(...)` and `#[blaze::expect(...)]` are pending | syntax, instance check | [rust.ext_effects instances and witnesses][effects], [callbacks](tests/effects_own.zig) |
| Limits | `#![blaze::limit(alloc, panic)]` on a module, `#[blaze::limit(block)]` or `#[blaze::may(alloc)]` on a function | pending verification | [module limits and exceptions][effects] |
| Empty effect row | `pure fn(&T) -> U`, also on declarations. A pointer widens to `fn`. Constant reification refused. | syntax, types, instance check | [rust.ext_effects pure pointers check targets and widen only to ordinary pointers](tests/effects.zig) |
| Trusted effects | `#[blaze::limit(alloc, trusted = "reason")]` vouches for the function’s own code. Effects of callbacks still count for the caller. | pending verification | [trust and callbacks](tests/effects_own.zig) |
| [Test footprints](#test-footprints) | `#[blaze::footprint(clock, trusted = "samples a timer")]` | pending verification | [rust.check tests run again according to trusted footprints in their own crate](/compiler/src/project/commands.zig) |
| Memoization | `#[blaze::memo]` | pending | — |
| Capability checking | `#![blaze::capabilities]` | pending | — |
| Linearity | `#[blaze::linear]`; `<#[blaze::linear] T>` is merged into the check of each instance | names, flow | [rust.ext_effects linear values and errors end exactly once][linear] |
| Consumption | `#[blaze::consumes]` | names, flow | [rust.ext_effects linear values and errors end exactly once][linear] |
| Held resources | `#[blaze::holds]` is merged into a `PhantomData<T>` field, which owes what `T` owes | names, flow | [rust.ext_effects linear values and errors end exactly once][linear] |
| Required handling | `#[blaze::must_handle]` | names, flow | [rust.ext_effects linear values and errors end exactly once][linear] |
| Trust | `#![blaze::trust(...)]` | pending | — |
| Policy fields | `#[blaze::policy]` | pending | — |
| Checked arithmetic | in the blaze edition `a + b` and `a[i]` lose their check when proved; one that stays is a panic, in every build, which a function that promises none cannot have; what always overflows is refused | flow; the proof removes the check | [rust.ext_safe arithmetic that may overflow keeps its check unless the function promised not to panic][safe] |
| No silent panic | a written row is a promise about panics too; without one they are inferred | instance check | [rust.ext_safe a function with a row does not panic unless the row says so][safe] |
| Named hazards | `unsafe(ptr \| bounds) { }`, `unsafe(ffi) fn f()`; required in the blaze edition, allowed in all | syntax, items, body | [rust.ext_safe a grant allows only the hazards it names][safe] |
| Complete enum matches | no `_` arm over a finite enum in the blaze edition | body | [rust.ext_safe a match on a finite enum names every variant][safe] |
| Invariants | `#[blaze::invariant(...)]` | pending | — |
| Proven unreachable | `blaze::unreachable!()` | pending | — |
| [Function conditions](/compiler/design/contracts.md) | `#[blaze::requires(x > 0)]`, `#[blaze::ensures(\|out\| *out > 0)]` | pending verification | [rust.contracts](tests/solve.zig), [rust.contracts a claim over a slice is tried on small slices](tests/solve.zig) |
| Compile-time iteration | `inline for f in fields_of::<T>()`, `inline for v in variants_of::<E>()`; fields of a struct, a tuple or a variant, and variants | syntax, types, mono | [rust.ext_comptime loops over fields run natively](tests/comptime.zig) |
| Finite field bounds | `where for<F: Field<T>> F::Type: Debug`, also written `where each T: Debug`, in Blaze editions. A caller proves the trait for every field in declaration order or supplies the same bound for generic `T`. In an inline field loop the bound applies to `x.[f]`. | syntax, names, items, types, body, flow | [rust.ext_comptime each field implements Debug](tests/comptime.zig) |
| Computed fields | `x.[f]` | types, mono | [rust.ext_comptime loops over fields run natively](tests/comptime.zig) |
| Static constants | `const static {}` | pending | — |
| Reflection | `#[blaze::reflect]` opens private fields to `fields_of` | types | [rust.ext_comptime refuses by name and names the field](tests/comptime.zig) |
| Marks | `#[blaze::mark(M)]` | pending | — |
| Attribute definitions | `#[blaze::attr]` | pending | — |
| Reflected types | `const { ROW }` in a type | partial, unverified. [Status](/compiler/design/type-of.md) | [rust.ext_comptime line descriptions](tests/comptime.zig) |
| Portable SIMD | `#![blaze::simd]`, `native_lanes!()` | pending | — |
| Loop dispatch | `#[loop_match]`, `#[const_continue]` | pending | — |
| Tail calls | `become f()` of a function or a function pointer, also in `rust-preserve-none`. x86-64 and aarch64 jump; wasm refuses until it does. Win64 passes four arguments in registers, so a call with more refuses there. | syntax, body, flow, code | [rust.code become calls a function ten million deep in one frame](tests/tail.zig) |

## Test footprints

Any crate may declare one [fact](effect.zig) with a nonempty reason. The function's own fact takes precedence over the nearest enclosing module's default. Use `ordinary` to restore normal traversal. Without a declaration the compiler follows calls and treats unknown system operations as outside. A false promise can hide a failing test.

- `clock`, `environment`, `files`, `random`, `thread` and `process` require another run. So do `file_time`, `inode`, `descriptor` and `other_metadata`, which explain why a file record is insufficient.
- `world_clock`, `world_environment`, `world_files`, `world_random` and `scheduled` promise the harness controls or records every observation and change behind the call. The implementation still counts towards the key. Declaring a fact does not install a virtual clock, record a file or schedule a thread.
- `hooks` changes panic handling for all tests. `sets` writes the environment. Outside the test world that can affect every `traces` call, which relies on backtraces being disabled.
- `hidden` promises a passing test cannot observe the implementation, including through shared state. Arguments still count. `location` makes source positions observable. `instruction` vouches for direct machine helpers without relocations being deterministic.
- A `settled` static has its final value before tests start. A `compares` function only compares addresses of `sentinel` statics. Other users of the same static still share its contents.

## Limits of row shorthand

Only the nearest argument of a call or method call becomes a closure. Its row
has no name the program can use. A block, closure or struct literal cuts off
the enclosing argument's scope. The field name must start with a lower-case
letter. Before `(`, `{` or `::`, the dot still leaves out the type.
Write `x.where(..)` to call a method defined as `fn r#where`.

## Limits of scaled literals

Only decimal literals take a scale. `k M G T` multiply by successive powers
of 1000 and `Ki Mi Gi Ti` by successive powers of 1024. Each can end in `B`.
The result must be whole. `1.5k` gives 1500 and `0.0001k` is invalid.

## Limits of the code of a closure

The crate declares the intrinsic. The [text format](flow/quoted-code.md#blaze_code_of)
uses `(opaque "why" (ROW))` for statements, loops, matches, assignments, `return`,
`?` and coroutines. Other types give `"not a closure"` with every effect.

## Limits of linearity and teardown

- A closure cannot capture an owed value (`linear_lost`), and an async function
  cannot take one (`GapLinearCapture`).
- Parts behind an index, a dereference or a `Box` are not tracked one by one.
- A returned value whose type holds an obligation counts as owed.
- An unmarked struct or tuple ends field by field, in declaration order, and each
  linear field finds its own context. Arrays, enums, types with `Drop` and
  marked types cannot use this field-by-field teardown.
- [The context is the one named binding in scope that fits](tests/linear.zig). A binding that a later one of the
  same name hides is no choice, and neither is a second name for the same unchanging value, as in
  `with alloc = scratch`.
- [A call that says it cannot panic](tests/linear.zig), by `nopanic`, `pure` or a row without `panic`, owes nothing on
  a way out by a panic. So a value may live across it with several contexts in scope. A method of a
  trait does not count, since its impl is not known yet.
- [`#[blaze::consumes]` on the destructor](tests/linear_library.zig) promises
  to end the linear fields of an unmarked owner without `DropWith`, including
  on error exits. This is trusted. Type arguments and `must_handle` errors
  keep their obligations. Overwriting a field bypasses the destructor.
- [`#[blaze::consumes]` on a field](tests/linear_library.zig) says that unsafe code can
  end the value through a borrow of the field. The value stays owed: a type with such a
  field is owed while the field holds a linear value. The debt ends when the field is
  moved out, or its borrow goes to an unsafe function (a shared borrow only if the call
  gives a linear value back). A type with its own `Drop` or `End` takes the debt over,
  and that body must then end it on every path. `ManuallyDrop` is written so.
- To give a value up on purpose, call the unsafe `core::mem::abandon`. `mem::forget`
  refuses a linear value.
- A teardown borrows and checks lifetimes like a written call to the trait method.
  The call takes ownership. Its body drops remaining fields even on unwind.
  A whole teardown mixed with partial moves that need glue is refused (`GapTeardownPart`).

## Limits of loops over members

The body is checked once: the type of `f` and the type of `x.[f]` are two
parameters of the body, and a goal about them holds when it holds for each
member. Each instance then unrolls the loop on typed HIR before flow.

- The domain is `Fields<T>` or `Variants<E>`. `v.of(&x)` gives the value as a view of
  one variant, and `x.[f]` on a view reads through a downcast. An enum with written
  discriminants is `GapExplicitDiscriminant`. `Fields<T, P>` with a filter
  (`GapMemberFilter`) and a container that is a type parameter
  (`GapGenericMembers`) are not lowered yet.
- A loop inside a closure is `GapMemberLoopScope`. In a loop body, a closure
  (`GapMemberClosure`), a capture of `x.[f]` (`GapMemberCapture`), an inline
  constant (`GapMemberConst`) and inline assembly (`GapMemberAssembly`) are not
  copied yet.
- The member in `x.[f]` is the binding itself (`GapMemberExpression`).

[safe]: tests/safe.zig
[effects]: tests/effects.zig
[linear]: tests/linear.zig

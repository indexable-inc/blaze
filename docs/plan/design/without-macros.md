---
status: plan
summary: "No macro is needed, not even println!: text with holes is a typed value, an argument can be code, a literal becomes the type that is wanted, and the rest is comptime. What replaces each standard macro, and what is no longer written: to_string on a literal, vec!, Ok(()), iter()."
date: 2026-12-23
phase: partial
built: [compiler/src/rust/names/interpolation.zig, compiler/src/rust/flow/code_param.zig, crates/blaze-text/src/interpolation.rs, crates/blaze-std/src/assert.rs]
---
# Without macros, also the standard ones

A language that bans macros and still needs `println!` has a gap. A standard macro does one of five things that a Rust function
cannot. Each is a feature of its own here, open to every library.

| What the macro does | Feature | State |
|---|---|---|
| reads a text with holes at compile time | `f"{name} has {n + 1:>4}"` | typed path pending verification |
| takes any number of values of any type | a list or tuple, and `where each T: Bound` | known tuples work, generic bounds await a compiler run |
| sees the code of its argument | [code as an argument](quoted-code.md) | works for closures |
| makes a value of the type that is wanted | [typed literals](look-change-keep.md) | any type, from text, in a constant. Not from a list or number, not with an allocation |
| writes impls and tables | [reflection and comptime](comptime.md) | works |

| Rust | Blaze |
|---|---|
| `println!("{x}")`, `eprintln!` | `print(f"{x}")`, `eprint(f"{x}")` |
| `format!("{x}")` | `f"{x}"` |
| `write!(w, "{x}")?` | `w.write(f"{x}")?` |
| `vec![1, 2]`, `vec![0; n]` | `[1, 2]` where a `Vec` is wanted, `Vec::filled(0, n)` |
| `assert!(a == b)`, `assert_eq!(a, b)` | `assert(a == b)`: shows both sides, as it has the code |
| `matches!(x, Some(1..=9))` | `x is Some(1..=9)` |
| `panic!("..")`, `todo!()`, `unreachable!()` | functions that return `!` |
| `include_str!`, `env!` | comptime functions. What they read is an input of the build |
| `cfg!`, `line!`, `file!` | constants, and a default argument that names the caller |
| `#[derive(..)]` | given by the shape of the type |
| `thread_local!` | none: state has an owner |
| `asm!` | stays built into the compiler |

A macro can also invent syntax and names. That is what the ban is for: a reader, a search and a checker cannot know what such a call
means. Tables of flags are packed bits, impls for each integer type are one generic impl, and a small language inside a text is parsed at compile time.

## Today

Steps 2 and 3 have native compiler and library tests pending verification. Run
`blaze test crates/blaze-text/template` to check the constant parser alone.
The [compiler tests](../../../compiler/src/rust/tests/ownership.zig) use a small
output function to isolate the effect of the argument. A custom output sink
can still dispatch dynamically and a host error can allocate.

## Text with holes is a value

`f"..{a}.."` has a type of its own: the fixed parts are known at compile time, and the holes are borrowed values with their types.

- Where a `String` is wanted, or nothing says what is, it becomes a `String`, as today.
- Where a function takes text with holes, it gets the parts. `print` and `write` put them out one by one and allocate nothing.
- A function can check the parts at compile time and treat holes as values: `sql(f"select * from users where id = {id}")`
  sends `id` as a parameter. It never becomes part of the statement, so nothing can be injected.

`Text::PARTS` starts at the first fixed part. Each `next()` returns the text before a hole
and its options without the colon. `remaining()` gives the suffix. Literal braces stay
doubled. A driver accepting a single integer parameter can split the query at compile time
and send the two slices and the value separately.

```rust
use bstd::Text;

fn sql<'a, T: Text<Holes = (&'a i32,)>>(query: T)
    -> (&'static str, i32, &'static str)
{
    let (before, after) = const {
        let mut parts = T::PARTS;
        let Some((before, options)) = parts.next() else { panic!("expected one parameter") };
        if !options.is_empty() || parts.next().is_some() { panic!("expected one plain parameter") }
        (before, parts.remaining())
    };
    (before, *query.holes().0, after)
}

fn example(id: i32) -> (&'static str, i32, &'static str) {
    sql(f"select name from users where id = {id}")
}
```

The value is a pair of a capture-free template closure and a tuple of shared borrows.
`Text::TEMPLATE` reads the normalized format string from the closure type.
An ordinary `&str` has no holes and supplies its contents through `template()`.
`print` and `eprint` take `using out: &Out, cx: &Cx`. Supply the matching stream
in each scope. A different stream gives an error. Rendering accepts up to eight
`Show` values, debug output and explicit alignment with literal widths.

## An argument that is code

A parameter marked `code` gets the argument as a closure with [its code](quoted-code.md): `fn assert(code check: fn() -> bool)`. A call looks like
any other call, so it has to behave like one: the function must run the code exactly once on each path, before anything else that has an effect. The compiler checks that.
Whoever wants to run it later or not at all takes a closure, and the caller writes `|| ..`.

Direct calls to resolved functions wrap the expression. A library can name the closure
type with `fn verify<F: FnOnce() -> bool>(code check: F)` and read `blaze_code_of::<F>()`.
`blaze_source_of::<F>()` prints the tokens with the spacing of `stringify!`.
Call code parameters directly in declaration order. A preceding call needs an empty
declared effect row. Move `?`, `return`, `break` and `continue` out of the argument
to keep their original destinations. Method and indirect calls still need explicit closures.

## Any number of values

There is no form for "any number of arguments". Such values are one argument, and the language has both kinds already:

| Values | Argument | Call |
|---|---|---|
| of one type | a list | `total([1, 2, 3])` |
| of different types | a tuple | `log((user, 3, "ok"))` |

```rust
fn log<T: Struct>(values: T) where each T: Debug {
    inline for f in fields_of(values) { write(&values.[f]); }
}
```

`where each T: Debug` means `where for<F: Field<T>> F::Type: Debug`. A trait alias cannot take a trait as an argument.
In `Each<Debug>` the argument would have to be a type. Here `Debug` stays in the usual place for a bound.

The bound applies to the immediate fields in declaration order. An empty tuple always qualifies. A nested tuple is one field
and needs its own `Debug` implementation. A struct must expose every field or opt in with `#[blaze::reflect]`.
Packed structs are excluded. The loop borrows `values` once to determine its type. Use `fields_of::<T>()` when only the type
is available. The compiler unrolls the loop at each concrete type so the target is the same code as the calls written out.

Why no special parameter: a tuple can be stored, returned and handed on as it is. A parameter pack needs its own rules for each of
these, for its place among named and default arguments, and for errors. The price is one pair of brackets.

## Four things not written any more, and the primitive behind each

The compiler does not know the names `String`, `Vec` or `Result` for any of this. Whatever they get, a type of yours gets in the
same way. A rule that works only for our own types is refused.

| Left out | Primitive | Who writes it |
|---|---|---|
| `.to_string()` on a literal, `vec!` | a type says how it is made from a literal | the type: `#[blaze::literal]` |
| `Ok(())` at the end | `?` takes a value out of a type, the end of a body puts one in: both use the trait `Try` | the type: `impl Try` |
| `.iter()` before `map` | `self` looks. So `map` on a collection is a method that looks | the library, no change in the compiler |
| `as usize` for an index | `Index` is generic over whole numbers | the library, no change in the compiler |

**Literals.** One constructor for each kind of literal: text (`&'static str`), a list (`[T; N]`) and a number. It is called where the type is
wanted and known. If it is `const`, it runs when the program is compiled, so a wrong literal is a compile error: `let p: Path = "a//b"`.
If not, it runs in place and its effects are in the row, such as `alloc` for `String`. A type parameter or `impl Into<..>` is not a wanted type.
A literal is new, so there is only one thing it can mean. A variable is different: `name.to_string()` copies a value that exists, and stays written.

**The end of a body.** When a body ends without a value and its type is a `Try` whose output is `()`, the end gives `from_output(())`.
A body that ends in a value of another type stays an error: to wrap it could hide a mistake.

**Methods of collections.** A trait of bstd for every type whose `&T` can be iterated has `map`, `filter`, `sum` and the rest, lazy, with `self`.
An iterator itself has its own. `move` before the collection hands the items over.

**Indexes.** A number outside the range stops, as today, also a negative one. The check compares in the type of the index, so it costs no more than now.

Written still: `?` in a file, a copy, a conversion that can lose something, `move` and `mut` at a call. These change what the program does.

## Order

1. Literal constructors for lists and numbers, and ones that are not `const`. The end of a body through `Try`. Methods of collections and indexes in the library.
2. The typed value behind `f".."`, then `print`, `eprint`, `write`, `panic` as functions of bstd.
3. `code` parameters, then `assert`.
4. Let any crate register a runner for an entry point or a test. The compiler must
   check the function's parameters against the runner's grants. A runner needs
   the entry's manifest or the test's setup and seeds before it can call the function.
5. In `blaze-2027` the standard macros are refused too. Each has a fix that the compiler applies.

### Replacing bstd calls in blaze-2027

The only `blaze-2027` package, [row-cells](../../../crates/blaze-rows/cells/src/lib.rs),
uses plain `#[test]`. It calls none of these macros. Rust callers keep their spelling.

| Definition | What to write while standard macros remain available |
|---|---|
| [main](../../../crates/blaze-std/src/entry.rs) | Use `fn main()` for a plain entry. Hosting with a grant manifest needs the runner above. |
| [test](../../../crates/blaze-std/src/simtest.rs) | Use `#[test]`. Call `bstd::test::seeded` explicitly for simulation. The runner would supply the setup automatically. |
| [path](../../../crates/blaze-std/src/path.rs) | Write `"src"` where a `Path` is expected. Its `#[blaze::literal]` constructor checks the spelling. Without an expected type use `const { Path::literal("src") }`. |
| [var](../../../crates/blaze-std/src/env.rs) | Validate the name with `const KEY: EnvVar<'static> = EnvVar::new("MODE");` and call `KEY.to_var_name()`. Reading the value also needs an `Env` capability. |
| [id](../../../crates/blaze-kit/src/id.rs), [newtype](../../../crates/blaze-kit/src/newtype.rs) | Use `blaze_kit::TypedId<Tag>` and `blaze_kit::Newtype<T, Tag>`. Declare a distinct tag type for each meaning. |
| [format_in](../../../crates/blaze-own/src/macros.rs) | Use `blaze_own::text::format(alloc, core::format_args!("{x}"))`. Step 2 lets the formatter borrow the holes and allocate only in the supplied allocator. |
| [`__bstd_test_assert_eq` and `__bstd_test_assert_ne`](../../../crates/blaze-std/src/test_asserts.rs) | For values with `Debug`, use `core::assert_eq!(a, b)` or `core::assert_ne!(a, b)`. Step 3 lets `assert(a == b)` and `assert(a != b)` show both sides by reflection through a `code` parameter. |

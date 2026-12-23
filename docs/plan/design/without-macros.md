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
| takes any number of values of any type | the holes of such a text | same |
| sees the code of its argument | [code as an argument](quoted-code.md) | works for closures |
| makes a value of the type that is wanted | [typed literals](look-change-keep.md) | constant types only, not `String` or `Vec` |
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

## A literal becomes the type that is wanted

`"abc"` where a `String` is wanted is a `String`, `[1, 2, 3]` where a `Vec` is wanted is a `Vec`. In both cases the value is new, so there is
only one thing it can mean. The allocation is in the effect row, where `blaze sig` shows it.

A variable is different. `name.to_string()` copies a value that exists, and stays written. The compiler offers it as a fix.
A parameter that only looks at a `String` should be a `str`: the fix changes the parameter, not each caller.

## Not written any more

| Left out | Why it is safe |
|---|---|
| `Ok(())` at the end of a function | the function has no other value to give |
| `.iter()` before `map`, `filter` and the like | to look is the default. `move` before the collection hands it over |
| `as usize` for an index | any integer is an index. One that is out of range stops, as today |
| `.as_str()`, `.as_ref()` for an argument | a parameter that looks takes every form that can be looked at |

Written still: `?` in a file, a copy, a conversion that can lose something, `move` and `mut` at a call. These change what the program does.

## Order

1. Literals for `String` and `Vec`. `Ok(())` left out. Iterator methods on collections.
2. The typed value behind `f".."`, then `print`, `eprint`, `write`, `panic` as functions of bstd.
3. `code` parameters, then `assert`.
4. In `blaze-2027` the standard macros are refused too. Each has a fix that the compiler applies.

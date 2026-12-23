---
status: plan
summary: "No macro is needed, not even println!: text with holes is a typed value, an argument can be code, a literal becomes the type that is wanted, and the rest is comptime. What replaces each standard macro, and what is no longer written: to_string on a literal, vec!, Ok(()), iter()."
date: 2026-12-23
phase: unstarted
---
# Without macros, also the standard ones

A language that bans macros and still needs `println!` has a gap. A standard macro does one of five things that a Rust function
cannot. Each is a feature of its own here, open to every library.

| What the macro does | Feature | State |
|---|---|---|
| reads a text with holes at compile time | `f"{name} has {n + 1:>4}"` | works, but always makes a `String` |
| takes any number of values of any type | the holes of such a text | same |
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

## Text with holes is a value

`f"..{a}.."` has a type of its own: the fixed parts are known at compile time, and the holes are borrowed values with their types.

- Where a `String` is wanted, or nothing says what is, it becomes a `String`, as today.
- Where a function takes text with holes, it gets the parts. `print` and `write` put them out one by one and allocate nothing.
- A function can check the parts at compile time and treat holes as values: `sql(f"select * from users where id = {id}")`
  sends `id` as a parameter. It never becomes part of the statement, so nothing can be injected.

## An argument that is code

A parameter marked `code` gets the argument as a closure with [its code](quoted-code.md): `fn assert(code check: fn() -> bool)`. A call looks like
any other call, so it has to behave like one: the function must run the code exactly once on each path, before anything else that has an effect. The compiler checks that.
Whoever wants to run it later or not at all takes a closure, and the caller writes `|| ..`.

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
4. In `blaze-2027` the standard macros are refused too. Each has a fix that the compiler applies.

---
status: plan
summary: "Closures whose code a library can read: `.field` in an argument is a closure over the row, `10k` is a literal, `blaze_code_of::<F>()` gives a closure's typed body as text, and `crates/blaze-rows` plans `ls(\"src\").where(.size > 10k).sort(-.size)` from it. `blaze eval` runs one such cell."
date: 2026-12-23
phase: partial
built: [crates/blaze-rows, compiler/src/rust/mono/quote.zig, compiler/src/rust/syntax/scale.zig, compiler/src/cli/eval_cmd.zig]
---
# Code that a library can read

Target, run by `blaze eval` and as an ordinary program in every edition:

```rust
ls("src").where(.size > 10k).sort(-.size)
```

The compiler knows nothing about queries. It supplies two short forms and one fact about a closure;
planning is a library. Splicing changed code back into a program is not part of this step.

## Today

The target line runs, through `blaze eval` and in a program, on the native compiler. A name filter
runs before any size is read, and `explain()` shows the plan.

- In a macro, `$e:expr` does not take a bare `.name`, so that no Rust macro picks another arm.
  Take tokens (`$($e:tt)*`) instead.
- A program cannot put changed code back yet, so a planner can move a filter but not compile a new
  one. Differentiating a closure needs that too.
- `blaze repl` is still missing from the native compiler.

## 1. Row shorthand (syntax, body lowering)

- In an argument of a call or method call, `.name` with a lower-case first letter, not followed by
  `(`, `{` or `::`, reads field `name` of the row. The nearest enclosing argument becomes a closure
  with one parameter, the row: `f(.a > .b)` is `f(|row| row.a > row.b)`.
- Everything after it is ordinary postfix: `.name.ends_with(".rs")`, `-.size`, `!.is_dir`.
- `.Name`, `.name(..)`, `.name { .. }` keep meaning "the type is left out". So does every `.name`
  outside an argument, and one inside a block, closure or struct literal within an argument.
- The row has no name a program can write or capture by accident.
- `x.where(..)`: `where` is a method name after a dot. The definition is `fn r#where`.

## 2. Scaled literals

Decimal literals, every edition: `k M G T` are powers of 1000, `Ki Mi Gi Ti` powers of 1024, each
with an optional `B` (`10k`, `2MB`, `4KiB`, `1.5k`, `1_000k`). The value is an untyped integer
literal. A fraction must come out whole; anything else is refused as an invalid literal.

## 3. `blaze_code_of`

```rust
#[rustc_intrinsic]
const fn blaze_code_of<F>() -> &'static str;
```

Declared by the crate that uses it, matched by name like every intrinsic. For a closure type it is
the typed body of that instance; for any other type `(code 1 0 (opaque "not a closure"))`.
It never fails on code it cannot say: that part is `(opaque "why")`.

```
code   = (code 1 PARAMS EXPR)
EXPR   = (int DIGITS TYPE) | (int -DIGITS TYPE) | (float "TEXT" TYPE) | (bool true|false)
       | (char DIGITS) | (str "TEXT")
       | (arg N) | (field EXPR "NAME" INDEX)
       | (capture INDEX OFFSET val|ref "TYPE")
       | (not EXPR) | (neg EXPR) | (OP EXPR EXPR) | (and EXPR EXPR) | (or EXPR EXPR)
       | (if EXPR EXPR EXPR) | (deref EXPR) | (call "PATH" EXPR*) | (opaque "WHY")
OP     = add sub mul div rem bitand bitor bitxor shl shr eq ne lt le gt ge
```

- One space between parts, no newline. Strings escape `\\`, `\"`, `\n`, and other control bytes as `\u{HEX}`.
- `and` and `or` are `&&` and `||`. An `OP`, `not` or `neg` is the primitive one. An overloaded
  operator is a `call` of the trait's method: `(call "core::cmp::PartialOrd::gt" L R)`.
- `PATH` is the definition's path as `type_name` prints it, without generic arguments. A trait's
  method is named by the trait, not by the impl.
- Borrows, built-in dereferences, parentheses and blocks that are only a tail are left out: this
  says what value is computed. An implicit or written overloaded dereference is `(deref X)`.
- `INDEX` counts fields in declaration order. `OFFSET` is where the capture starts in the closure,
  in bytes; `ref` when the closure holds a reference to it. `TYPE` is the
  `type_name` of the captured value, without that reference.
- Statements, loops, matches, assignments, `return`, `?` and coroutines are `opaque` for now.

## 4. `crates/blaze-rows`

`code.rs` indexes version 2 text from `blaze_code_of` in fixed storage. `plan.rs`
splits conjunctions at compile time and emits one `blaze_code_run` program per
stage of each closure. It rewrites row fields into stage arguments and keeps
capture offsets and numbered calls. The limits are 256 nodes per quote and
16 KiB per emitted program. A closure with an opaque part stays intact on the
whole row, since its text cannot reconstruct that part.

For `a && b` and `.where(a).where(b)`, b may run before a when b has a row
within {alloc} and a has a row within {alloc panic diverge unbounded}. Now b
may run on more rows, so it must not panic, loop or touch anything. Now a may
run on fewer rows, so its panic may not happen. `positions`, `state`, `io`,
`block` and `suspend` forbid both directions. A call carries the inferred row
of its instance. Unknown rows have every effect.

`Source` declares when fields are available. `ls` and `walk` check entries
before metadata, then entries with sizes, then full files. `project.check()`
checks decoded rows locally. `explain()` lists steps and reasons for checks
that stayed behind, such as `check is_new(path) after size: it may do io`.

A matching ascending source order removes a sort. An unsorted `take` stops
the source. An immediate `take(n)` bounds a stable sort to n rows. For
`-.size`, a listing handle supplies metadata before constructing the path
or row of a losing candidate unless a predicate needs them. Scan errors stop
the query. Statistics are outside this plan.

## 5. `blaze eval`

`blaze eval 'EXPR'` compiles EXPR as the tail of `main` in the blaze-rows prelude, runs it confined
with the working directory readable, and prints the value. `ls` rows print as a table.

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

The compiler supplies two short forms and lets a library read and compile typed code.
The library plans the query.

## Today

The target line runs, through `blaze eval` and in a program, on the native compiler. A name filter
runs before any size is read, and `explain()` shows the plan.

- In a macro, `$e:expr` does not take a bare `.name`, so that no Rust macro picks another arm.
  Take tokens (`$($e:tt)*`) instead.
- A generic associated constant can pass `blaze_code_of::<F>()` to a planner. Each instance
  receives its own code and effects. The library gives the resulting program to `blaze_code_run`.
- `compiler/src/cli/eval_cmd.zig` runs the cell. `compiler/src/rust/syntax/scale.zig` reads the scale in
  `10k`, and `compiler/src/rust/mono/quote.zig` records the expression before lowering.
- [REPL cells](../../repl.md#search-and-change-files) use the same prelude as `blaze eval`.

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
pub trait Program { type Words; const TEXT: &'static str; }
#[rustc_intrinsic]
fn blaze_code_run<F, P: Program, A, R>(f: &F, args: A) -> R;
```

The crate declares the intrinsics by name in any edition. `Program` is the bound on `P`, whatever its name. `blaze_code_of` returns the typed
body of this closure instance. Other types give a zero-parameter `opaque` with reason
`"not a closure"` and all effects.

```
code   = (code 2 PARAMS EXPR)
EXPR   = (int DIGITS TYPE) | (int -DIGITS TYPE) | (float "TEXT" TYPE) | (bool true|false)
       | (char DIGITS) | (str "TEXT")
       | (arg N) | (field EXPR "NAME" INDEX)
       | (capture INDEX OFFSET val|ref "TYPE")
       | (not EXPR) | (neg EXPR) | (OP EXPR EXPR) | (and EXPR EXPR) | (or EXPR EXPR)
       | (if EXPR EXPR EXPR) | (call K "PATH" (ROW) EXPR*) | (opaque "WHY" (ROW))
       | (word K EXPR*)
ROW    = panic? alloc? block? diverge? io? suspend? positions? unbounded? state?
OP     = add sub mul div rem bitand bitor bitxor shl shr eq ne lt le gt ge
```

- One space between parts, no newline. Strings escape `\\`, `\"`, `\n`, and other control bytes as `\u{HEX}`.
- `and` and `or` are `&&` and `||`. Operators are primitive. Count `panic` for integer
  `div rem shl shr add sub mul neg`. Overloaded operators, dereferences and indexing are
  calls, as in `(call 0 "core::cmp::PartialOrd::gt" () L R)`.
- Number all calls in the closure from zero in text order, outer call before arguments.
  A library can also write `word` to call function item or closure K in the tuple `P::Words`.
- Rows list inferred effects of this instance in enum order, e.g. `()` or `(panic alloc)`.
  A cycle contributes `diverge unbounded`. An opaque expression joins its parts' effects.
  Unknown effects include every word, including calls through `dyn` or pointers without a row.
- `PATH` is the definition's path as `type_name` prints it, without generic arguments. A trait's
  method is named by the trait, not by the impl.
- Omit borrows, built-in dereferences, parentheses and blocks containing only a tail.
- `INDEX` counts fields in declaration order. `OFFSET` is where the capture starts in the closure,
  in bytes; `ref` when the closure holds a reference to it. `TYPE` is the
  `type_name` of the captured value, without that reference.
- Statements, loops, matches, assignments, `return`, `?` and coroutines are `opaque` for now.

`blaze_code_run` compiles `P::TEXT` at the call. `PARAMS` is the length of tuple `A`.
Arguments select tuple fields. Capture metadata must match `F`, and field names must match
their indices. Call K keeps its original callee, generic arguments and impl. The path must
match. The compiler checks effects independently of the supplied row. The call to
`blaze_code_run` counts the effects of calling `F`, every word and `panic`.

Types must agree after built-in dereferences and shared borrows. Reading a place by value
requires `Copy`. The typed body passes through flow, borrow and effect checks. Invalid text
gives `bad_code` at the intrinsic with the reason and byte position in `TEXT`.

For `a && b` and `.where(a).where(b)`, the library may move b before a when b's row is
within `{alloc}` and a's within `{alloc panic diverge unbounded}`. Then b may run on more
rows, so it must not panic, loop or touch anything. The library may run a on fewer rows,
so its panic may never happen. `positions`, `state`, `io`, `block` and `suspend` forbid both.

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

In `walk("src").where(.name.ends_with(".rs")).lines().where(.text.contains("TODO"))`,
the file query emits only survivors to the text reader. Line predicates see complete
rows. An unsorted line limit stops both scans. Batch edits consume the same file query.

`blaze eval 'EXPR'` compiles EXPR as the tail of `main` in the blaze-rows prelude, runs it confined
with the working directory readable, and prints the value. `ls` rows print as a table.

## Putting code back

[Splice](../../../compiler/src/rust/mono/splice.zig) specializes a function of `(&F, A)`
for `F, P, A, R` and the bytes of `P::TEXT`. The caller still evaluates both arguments once,
even when the program repeats a field or omits every capture.

For example, a planner can change `(field (arg 0) "size" 1)` to
`(field (arg 0) "size" 0)` when it supplies a smaller row with `size` first.
The new tuple determines that field's type. A call number still refers to the original
closure, even when its call moves to the front.

The reader consumes the text once and refuses nesting beyond 200. Positions in
`bad_code` count UTF-8 bytes from zero. A syntax error points at the bad token and a
type or identity error at the opening parenthesis of the expression. Opaque expressions,
unsafe or variadic calls and closure words needing captures are refused. A word supplies
only a type, so there is no environment from which to read those captures.

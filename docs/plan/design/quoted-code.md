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

One crate, `std` only (the new compiler does not build bstd yet), no macros, no dependency:
`code.rs` parses section 3 and reads captures, `query.rs` plans, `files.rs` is the source `ls`.

- Order: only the conjuncts before the first one the source does not understand may move. The
  whole predicate then runs on what is left, so effects and panics stay as written.
- Files: tests of the name run before any `stat`; an entry that fails them is never `stat`ed.
- `sort` followed by `take(n)` keeps n rows, not all of them.
- `.explain()` prints the plan. Tests assert on it and on the number of `stat` calls.
- An I/O error is returned, never skipped.

## 5. `blaze eval`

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

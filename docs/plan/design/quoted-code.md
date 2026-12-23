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

The native planner reads sizes with names. `explain()` shows which filters run during the scan.
The target spelling needs the conversion from string literals to bstd paths.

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

The Blaze edition crate uses `#![no_std]`, `alloc` and bstd. `code.rs` reads section 3 and
captures. `query.rs` plans. `files.rs` implements `Listing` for bstd directories.

- `ls_all()`, `ls(path)` and `walk(path)` use `dir: &Dir<ReadOnly>`. The query keeps a read-only
  clone. Flat handles support only the directory itself. Named listings use `entries_confined`.
- `run`, `count` and `show` use `cx: &Cx`. `show` also uses `out: &Out`. A failed scan returns
  the first `FsError` with its path.
- Only the understood prefix of conjuncts can move. The whole predicate runs on survivors.
  Text filters on paths go through `as_str()`.
- `list src with sizes` means one listing supplies names, kinds and sizes. Tests meter the
  simulated folder checks and listings to catch extra file stats.
- `sort` followed by `take(n)` retains at most n rows in the heap.

## 5. `blaze eval`

`compiler/sources.zig` follows active path dependencies from the rows manifest at build time.
The installed compiler writes their manifests, sources and inherited workspace settings into
the cell. The cache key covers these inputs, the wrapper, expression and compiler version.

The launcher passes one canonical read root to the sandbox and to `main`. It defaults to the
invocation folder. `--grant fs=ro:PATH` replaces it. The generated program creates one native
world and binds the read-only directory, task context and output around the unchanged expression.

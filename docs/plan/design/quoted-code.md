---
status: current
summary: "How a library reads a quoted closure and writes a replacement expression."
---
# Rewrite a closure in a library

Read the typed closure, choose which operations to move, then return a program that the compiler checks.
See the [row planner](../../../packages/rows/src/plan.rs) for a filter split across stages.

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

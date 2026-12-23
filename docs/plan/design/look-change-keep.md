---
status: plan
summary: "Ownership in the 2027 edition: a parameter looks (`x: T`), changes (`mut x: T`) or keeps (`move x: T`), a call says `mut` and `move`, `&` is left where a borrow is returned or stored, and no lifetime has to be written. Also `is`, `??`, `f\"{x}\"` and `blaze sig`."
date: 2026-12-23
phase: partial
built: [compiler/src/rust/names/modes.zig]
---
# Look, change or keep

This serves the first half of [the goal](../../philosophy.md#the-goal), fewer tokens until correct: a
program says once what happens to an argument, and the checker and the optimizer get the same
references as from Rust. The cost is a spelling that models know less well than Rust's `&`.

`edition = "blaze-2027"`. A Rust edition and `blaze-2026.11` keep their meaning exactly.

```rust
fn total(items: [Item]) -> u32 { .. }              // looks
fn add(mut items: Vec<Item>, move item: Item) {    // changes one, keeps the other
    items.push(move item);
}
struct Parser { text: &str }                       // holds a borrow; no `<'a>`
impl Parser {
    fn word(mut self) -> &str from self.text { .. }
}

add(mut cart, move item);
let n = total(cart);
```

Rust asks for `&` in the signature, at every call, and again in the lifetime. All three say one thing:
what happens to the argument. Here the signature says it once and a call repeats it only where the
caller has something to lose: its value may change, or be gone.

Everything below is a way to write a Rust type. The checker, the borrow checker and the ABI see
ordinary references, so a crate of either kind calls the other and nothing is less safe.

## Today

`compiler/src/rust/names/modes.zig` decides which parameters stand for borrowed places.
See the [ownership guide](../../language/ownership.md) for Rust and Blaze examples.

## 1. Parameters

| written | type others see | in the body `x` is |
|---|---|---|
| `x: T` | `&T` | a `T` that is only read |
| `x: T`, where `T` is a number, `bool`, `char`, `()`, `!`, `&U`, `*const U` or an unsafe or foreign function pointer | `T` | the value |
| `f: fn(A) -> B` | `&impl Fn(A) -> B` | a callback it can call repeatedly |
| `move f: fn(A) -> B` | `impl FnOnce(A) -> B` | a callback it can call at most once |
| `mut x: T` | `&mut T` | a `T` that can be changed |
| `move x: T` | `T` | the value; `move mut x: T` can change it |
| `self`, `mut self`, `move self` | `&self`, `&mut self`, `self` | the same |

- The second row is decided by [syntax and names](../../../compiler/src/rust/names/modes.zig), not by `Copy`. An alias counts as a `T`.
- Only a whole parameter gets the callback rule. Fields, results, aliases and nested types such as `Option<fn()>` keep pointers. `mut f: fn()` lends a slot the callee can overwrite. Use `mut f: impl FnMut()` to change captures.
- `pure fn()` and `fn() / {}` both require a callback with no effects. `blaze sig` marks functions compiled per callback. A method with such a parameter cannot be called through `dyn`.
- `x: str`, `x: [T]` and `x: dyn Tr` are fine: they are `&str`, `&[T]`, `&dyn Tr`.
- `x` stands for the place. `x.len()` reads it and `x = v` writes it through `mut`. Moving out of it is
  the usual error, E0507. To return or store the borrow, write `&x`.
- With a pattern, `(a, b): (A, B)`, each name follows section 3.
- A typed receiver is a type as in Rust: `self: Pin<&mut Self>`. `&self` and `&mut self` are refused, with the new spelling in the message.
- Not for closures, `Fn(..)`, `fn(..)`, `using` parameters or a function with a foreign ABI. Those list types: `Fn(&Row) -> bool`.
- An impl of a Rust trait needs no rule. `fn cmp(self, other: Self) -> Ordering` has the type that `Ord` asks for.

## 2. Calls

For arguments of functions and methods, by the type of the parameter. A tuple constructor is not a call: it stores what it gets.

| parameter | `f(e)` | `f(mut e)` | `f(move e)` |
|---|---|---|---|
| `&U` | borrows `e`; a reference is passed as it is | `needless_change` | E0308 |
| `&mut U` | `unmarked_change`; what a call returns, and `&mut e`, pass | borrows `e`, or lends it again if it is a `&mut` | E0308 |
| any other | passes the value; `unmarked_keep` if `e` is a named place whose type is not `Copy` | passes `&mut e` | gives `e` away |

- The rule is that of the edition the call is written in, whatever crate the callee is from.
- A named place is a local, a static, a field, an index or a `*` of one.
- A receiver is never marked. `v.push(move x)`.
- `mut e` starts to be exclusive when the call is made, so `f(mut v, v.len())` works.
- A reference to an unsized value is borrowed once more for a generic `x: T` whose `T` must be `Sized`.
- `==`, `!=`, `<`, `<=`, `>`, `>=` look through a reference to a number, `bool` or `char` on either side.

## 3. `match`, `if let`, `while let`, `let` with a pattern, `for`

`match e` looks at a named place, `match mut e` changes it, `match move e` takes it apart. A name in the
pattern then stands for the part itself, as a parameter does: `match opt { Some(n) => n + 1, None => 0 }`.
What is not a named place is taken apart as in Rust. So is `let x = e;`, which moves.

`for x in e` borrows a named place, `for x in mut e` borrows it to change the items, and `for x in move e` uses it up.
An iterator in a variable is `for x in mut it`. The name `x` is the item the iterator yields. If it yields `&T`,
`x` is that reference and `*x` is the place it points to.

## 4. Lifetimes

None has to be written. A written one still works.

- **A result.** With a `self` that is borrowed, a lifetime left out of the result is that of `self`. Otherwise all
  borrowed parameters of the function share one lifetime and the result has it. That is always sound, because the body is checked against it.
- **`from`** says it more exactly: `-> &str from a`, `from a, b`. The others are then free. `from self.text` is
  the lifetime that the field `text` holds, which can outlive the borrow of `self`.
- **A type.** A `struct`, `enum` or `union` that declares no lifetime and leaves one out in a field, as in `&str` or `Parser<'_>`,
  has one hidden lifetime, before its other parameters. All that its fields leave out is that one.
  Each file shows it: a holder of a `Parser` writes `Parser<'_>`. Rust sees `struct Parser<'a>`.
- `impl Parser { .. }` and `impl Tr for Parser` may leave it out.

## 5. Shorter forms

- In `blaze-2027`, the expected type can give one inherent `#[blaze::literal]` function per kind in its own crate.
  Text takes `&'static str`, a list takes `[T; N]` with `const N: usize`, and a whole number takes an integer
  that must hold the value, including its sign. Write `move xs: [T; N]` to take the array by value in this edition.
  Each element gets the expected type `T`, so `let names: Vec<String> = ["a", "b"];` uses both constructors.
  A constructor returns `Self` or `&'static Self`. A `const fn` runs at compile time and can supply a promoted borrow.
  An ordinary function runs in place after its arguments, in source order. Its effects count in the caller's row.
  An unknown target leaves the literal alone. A variable holding text stays `&str`.
- **`e is pat`** is `bool`, and binds as `let pat = e` in a condition does: `if x is Some(n) && n > 3`. It binds like `==`.
  Outside a condition its names are gone after it.
- **`a ?? b`** gives what is in the `Some` or `Ok` of `a`, or else computes `b`. Lower than `||`, higher than `..`, right to left.
  `x??` with nothing after it that starts an expression is refused: write `(x?)?`.
- **`f"{name} has {n + 1:>4}"`** defaults to a `String`. A [text parameter](without-macros.md#text-with-holes-is-a-value) gets borrowed holes. `{{` is a brace.
  The `f` touches the quote. A string inside the braces needs a name of its own first, for the first `"` ends the text.

## 6. Effects

A function that writes no row may do anything, and the compiler works out what: `blaze sig` prints it. A written row is a
promise, `/ {}` for none, and the body and all it calls are held to it. So `fn main() { println!(..) }` needs no `/ {panic}`, which `blaze-2026.11` asks for.

## 7. `blaze sig`

`blaze sig PATH` prints what a function or type leaves out: for `Parser::word`, its Blaze form with
effects, and below it the Rust signature with every reference, lifetime and bound. This is the
[one command](../../philosophy.md#3-write-for-a-reader-who-can-see-only-this-function) that the philosophy asks for.

## How it is built

| stage | adds |
|---|---|
| syntax | `param.mode`, `item_fn.from`, `expr_mode`, `expr_is`, `expr_default`, `expr_text`. A receiver becomes the `param_self` that Rust's spelling gives |
| names | what they name, including a template and the operands of `format!` for `f".."` |
| items | the types of section 1, and section 4 |
| body lowering | a parameter or binding that is a reference is a `through` local, each use of it the `deref` of it. `Body.passes` lists what section 2 judges, `look` how a pattern takes a place |
| body check | section 2; `look` as the pattern's first binding mode |
| flow, code | nothing |

What a macro of another edition wrote keeps the rules of that edition, and so does what `derive` writes.

---
status: current
summary: "How to borrow and move values in Blaze 2027, with Rust equivalents and fixes for five common errors."
---
# Ownership in Blaze 2027

A call says what happens to each argument:

| Write | What the function may do | Afterwards you |
|---|---|---|
| `total(cart)` | look at the cart | still have it |
| `add(mut cart, ...)` | change the cart | still have it, perhaps changed |
| `add(..., move item)` | keep the item | no longer have it |

To use these rules, set `edition = "blaze-2027"` in the package manifest. Rust editions and
`blaze-2026.11` keep Rust's spelling. The caller's edition determines how to write
a call, even when the function comes from a dependency.

## What can I use after the call?

This cart holds one item. Adding an item replaces the previous one.

```rust
struct Item(i32);
struct Cart { item: Item }

fn add(mut cart: Cart, move item: Item) { cart.item = item; }
fn total(cart: Cart) -> i32 { cart.item.0 }

fn f()->i32 {
    let mut cart = Cart { item: Item(0) };
    let item = Item(37);
    add(mut cart, move item);
    let n = total(cart);
    n
}
```

- **Look.** `total(cart)` borrows the cart for reading. You can read it again.
- **Change.** `mut cart` lends the cart exclusively. The caller sees the replacement
  when the loan ends. The local needs to be mutable.
- **Keep.** `move item` gives the item to the function. The cart now owns it.
  Reading the old variable would be an error.

Numbers, booleans, characters, unit, the never type, explicit references, raw pointers
and function pointers pass directly. The compiler looks at the written type. A type
alias or a struct still gets a shared borrow by default, even if it implements `Copy`.
When a function takes ownership, a caller may omit `move` for a copy or a fresh value.

## Translating from Rust

Read the function's signature first. Mark ordinary arguments at the call. A method's
receiver needs no mark at the call. Within a function, use a borrowed parameter as
the place itself. Assigning to a change parameter writes through to the caller.

| Rust | Blaze 2027 |
|---|---|
| `fn total(cart: &Cart) -> i32` | `fn total(cart: Cart) -> i32` |
| `total(&cart)` | `total(cart)` |
| `fn add(cart: &mut Cart, item: Item)` | `fn add(mut cart: Cart, move item: Item)` |
| `add(&mut cart, item)` | `add(mut cart, move item)` |
| `fn reset(x: &mut X)` | `fn reset(mut x: X)` |
| `change(&mut x)` | `change(mut x)` |
| `fn keep(x: X) -> i32` | `fn keep(move x: X) -> i32` |
| `keep(x)` | `keep(move x)` |
| `fn largest<T: Ord>(items: &[T]) -> &T` | `fn largest<T: Ord>(items: [T]) -> &T` |
| `largest(&items)` | `largest(items)` |
| `fn area(x: &dyn Shape) -> i32` | `fn area(x: dyn Shape) -> i32` |
| `fn select(row: &Row, f: &impl Fn(&Row) -> bool) -> bool` | `fn select(row: Row, f: impl Fn(&Row) -> bool) -> bool` |
| `fn cmp(&self, other: &Self) -> Ordering` | `fn cmp(self, other: Self) -> Ordering` |
| `fn next(&mut self) -> Option<i32>` | `fn next(mut self) -> Option<i32>` |
| `fn add(self, other: Self) -> Count` | `fn add(move self, move other: Self) -> Count` |

The callback still spells out `&Row`. Function types and closures keep Rust's rules.
For a collection in a variable, `for x in items` reads each item, `for x in mut items`
lets you update it and `for x in move items` consumes the collection. A match on a
variable makes the same three choices.

## Returning a borrow

Keep the ampersand when you store or return a borrow. This parser returns all the
text on the first call and an empty slice on the second.

```rust
struct Parser { text: &str, used: bool }

impl Parser {
    fn word(mut self) -> &str from self.text {
        if self.used { return ""; }
        self.used = true;
        self.text
    }
}
```

The parser has one hidden lifetime for the borrowed text. By default, a method's
borrowed result lasts only as long as the borrow of its receiver. Here
`from self.text` ties the result to the original text. You can call `p.word()`
again while you still use the first slice. The text must outlive both uses.
Use `blaze sig PATH` to inspect the inferred Rust references and lifetimes.

## Five common errors

| Diagnostic | Fix |
|---|---|
| `unmarked_change` at `reset(x)` | Write `reset(mut x)` to let the function replace the caller's value. |
| `unmarked_keep` at `keep(x)` | Write `keep(move x)` if this is the last use. |
| `needless_change` at `read(mut x)` | Write `read(x)`. The function only reads. |
| E0382 at `read(x)` after `keep(move x)` | Read the value before giving it away. |
| E0594 in `fn reset(x: X)` | Change the parameter to `mut x: X` and pass `mut x` at the call. |

The [edition rules](../plan/design/look-change-keep.md) have every case. The
[paired programs](../../compiler/src/rust/tests/ownership.zig) run the Blaze form next to the Rust one.

# The signature says what a function gives, how it fails and what it promises

For `.bl` files of `blaze-2027`. Rust files and older editions read none of this.

```rust
fn half(x: u32) -> u32 ! Zero | TooBig
    never alloc, block
    requires x < 1000
    ensures result < 50
{
    if x == 0 { fail Zero() }
    if x >= 100 { fail TooBig(over: x - 99) }
    x / 2
}
```

## Each part, and who acts on it

| Part | Meaning | Who acts on it |
|---|---|---|
| `-> T` | what it gives. Without an arrow, nothing | the caller |
| `! A \| B` | the errors that it can fail with. `! _` lets the body say them | the caller has to handle or pass on each |
| `using a: A` | what it takes from the scope of the caller | the caller has to have it |
| `never panic, alloc` | effects that no code below it may have. The same as `#[blaze::limit(..)]` | the compiler refuses the function |
| `may alloc` | an exception from the limit of its module. The same as `#[blaze::may(..)]` | the compiler |
| `requires e` | what has to be true on entry. The same as `#[blaze::requires(..)]` | the caller made the mistake |
| `ensures e` | what is true of `result`. The same as `#[blaze::ensures(..)]` | the function made the mistake |

The order is that of the table, with `where` before or after `using`. Another order is an error that names the right one. Write one `never`
and one `may`, and one condition after each `requires` and `ensures`.

## `T ! E`

- It is one type, `Result<T, E>`, wherever a type can stand: a field, a `let`, the answer of a callback. The compiler finds it by the language
  items of its two variants, so a type of your own that is called `Result` changes nothing.
- After `!` stands the whole set: `T ! A | B` is `T ! (A | B)`. A second `!` needs parentheses.
- `fn save(d: Doc) ! Full` gives nothing or fails. `-> ! E` is refused, since it could mean two things: write `-> Never ! E` for a function
  that only fails.
- `T?` is a value that may be missing, `Option<T>`, found by the language items of its variants too. It comes before the errors:
  `T? ! E` is a value that may be missing, or an error. `&T?` is refused, since both readings make sense: write `(&T)?` or `&(T?)`.
- After `fn(A) ->` and `Fn(A) ->` the `?` and the `!` belong to the answer of that function.
- `Never` is the type without values. `!` alone still parses. A type of your own may take the name `Never`.

## Exits

Where the function or closure is **written** with `T ! E`, an exit gives the value. The end of the body, `return x`, a bare `return` and
falling through all succeed. `fail e` returns the error, and the set takes it as it does at `?`. So `Err(e)` at an exit is an error that says
`fail e`, and `f()` of another function that can fail needs its `?`.

A function that is written `-> Result<T, E>`, or with an alias, keeps `Ok(..)` and `Err(..)`. So code moves one function at a time.

The compiler puts the success variant around the value and does not call `Try::from_output`. The type is that enum by its definition, and a
variant also works in a `const fn` and for a type parameter.

`fail` is a name before `(`, `.name`, `::`, an operator or an end. It is the exit when a value follows it. The words of the clauses are names
everywhere else.

## Handling some errors

```rust
let half = half(x) else { Zero() => 0 }?
```

Each arm takes errors and gives a value of the same type, or leaves. The `?` returns the errors that no arm takes, so the set of the function
needs only those. Without the `?` the arms have to take every error. The block of a `let .. else` has statements and no `=>` of its own,
which is how the two differ.

## A range as a type

`x: 0..100` is an integer and a promise: the value travels as `usize`, and as `i32` where the range starts below zero. Another width is
written before the range, as in `x: u8 is 1..=9`. On a parameter the range is a `requires` and on the answer an `ensures`, with the same proof
and the same message. So the value needs no conversion on either side, and a pointer to the function does not know the range. A method that a
trait only declares takes the integer type. [Numbers](/compiler/design/numbers.md#form-proposed-for-blaze-2027) has the rest of the plan.

## Conditions

`result` is the value, without `*`. A parameter with that name in a function with `ensures` is an error. Where the function can fail,
`ensures` speaks of the value only and an error passes. [Contracts](/compiler/design/contracts.md#evidence) says how a condition is proved, tried and
checked.

`before(e)` in an `ensures` is what `e` was on entry, after the requirements were checked. So a function that changes what it was lent can say
how:

```rust
fn add(mut list: List, x: Item)
    ensures list.len() == before(list.len()) + 1
```

Only the value of `e` is kept, never the list. `e` reads the parameters. `result` and the names that the condition binds do not exist yet, and
naming one is an error. Where the condition is proved, `e` does not run. In an `ensures`, `before(` is always this word: a function of your own
with that name is called by its path there.

A limit on one number belongs in its type and not in `requires`, as in `x: 0..100`.

### Question: should a program with an unproved `ensures` run?

[Contracts](/compiler/design/contracts.md#who-checks-what-and-what-may-be-believed) says yes: whatever is not proved is checked before the
parameters are dropped, in every build. The compiler emits that check. But `blaze run` does not start the program, since `blaze check` calls a
condition that was only tried "not checked in full" and ends with 2. That holds for the attribute too, and nothing here changes it.

Recommended: run it. The check is there, so no false answer can leave the function. `blaze check` keeps its exit code 2 for whoever wants proof,
and the message says that the condition is checked while the program runs.

## Open

- A constant range as the type of a field, a `let`, a parameter of a closure or a `using` parameter. There it is still a type apart from its
  integer, which nothing converts to.
- `ensures Missing => e`, a condition on one error.
- A message for `else` arms that take every error and still have a `?`.
- A caller learns nothing from a proved `ensures` of a function that can fail. It has the value only on one side of a `match`.
- `requires` and `ensures` on a method that a trait only declares.
- A new line that ends a statement, `test name { }` and the rest of [the review](/compiler/design/syntax-without-habits.md#decided).
- A rewrite of the attributes, of `Ok(x)` and of `return Err(e)` into these forms.

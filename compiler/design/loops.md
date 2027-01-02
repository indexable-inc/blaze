# Loops

State on 23 December 2026: `yields` and `for` over it are written, see [what there is](#what-there-is).

A `for` loop does not ask for the next value. **The collection runs the loop and the body stands in it.**

```
fn live(self: List<Star>) yields Star {
    for s in self { if s.live { yield s } }
}

for s in sky.live() { draw(s) }
```

compiles to what this does, with no value in between that could say "there is none":

```
for s in sky { if s.live { draw(s) } }
```

## Why

Today a `for` calls `next()` until it says `None`. So each step builds an `Option` and takes it apart, and an iterator over an iterator
does it at each level. What a walk is in the middle of is kept in a record: a tree has to climb up and down through it for each entry. On 23 December `for &b in slice`
took 18 instructions a byte where 5 do, and a step through our ordered map took 187. An optimizer can win much of that back, each time anew and
never surely. Here there is nothing to win back.

| | asks for the next | runs the body |
|---|---|---|
| a filter | a loop inside `next`, inside the loop | an `if` |
| two lists after each other | a tag, tested for each value | two loops |
| a tree | a stack or parent links | calls itself |
| lines of a file | a new string each, or a type of its own | lends its buffer until the body ends |
| cleanup | when the iterator is dropped | when its function ends |

## Rules

- `fn f(..) yields T` is a loop with a hole. `yield v` runs the body with `v`. It has a value only where the body gives one back.
- `break`, `return` and `?` in the body leave `f` too. Its owned values end in the usual order, as for a `return` at that `yield`.
- What is yielded may borrow from `f`. The borrow ends with the body's turn. So a walk may lend the same buffer each time, and may lend `mut` rows one after the other.
- `yields T` is an effect, one kind of [asking the caller](/compiler/design/asking.md), and `for` answers it. So `f` has its own effects, and the loop has those of `f` and of the body.
- `map`, `filter`, `take`, `flatten`, `enumerate` and `chain` are functions of this kind, each a few lines. `sum`, `any`, `position` and `fold` are ordinary loops over one.
- A function that yields in several places, or calls itself, need not repeat a large body. The compiler decides, as for each inline order. The program does not say.

**When two walks go at different speeds**, one must be asked: `let mut left = a.steps()`, then `left.next()`. That makes the walk a value that remembers where it is. It costs what
every loop costs today, so it has a name of its own and is seen. Merging two sorted lists needs it, `zip` does not: whatever has a length and a place for each index gives another such
thing under `zip`, `map`, `rev`, `chunks` and `windows`, and one counter runs them all.

A Rust crate's `Iterator` works in `for` as before, and `steps()` is one, so both sides fit.

## One way to write it

| Written today | Then |
|---|---|
| a type with `impl Iterator` (189 in our packages) | a function that yields |
| `while let Some(x) = it.next()` | `for x in ...` |
| `for i in 0..a.len() { a[i] }` (6,861 loops over a range) | `for x in a`, or `zip` |
| `while at < text.len() && is_blank(text[at]) { at += 1 }` | `let text = text.after(is_blank)` |

The compiler offers each rewrite as a fix and `blaze fix` applies it. An index stays right where the program computes it.

The last row is how all parsers go through a text. `text.after(p)` drops the longest front whose bytes all fit, `text.until(p)` gives that front and the rest, and a `match`
on `[b'"', rest..]` looks at the first bytes. No position is written, so none can be wrong or needs a check. What `p` accepts is a set of bytes that is known when the program is
compiled, so the compiler chooses between a compare, a table and a vector.

## What the optimizer gets

- One block for the body with one way in, and a counter where there is a length. So a check on an index and an overflow of the counter are gone by construction.
- The body of a `filter`ed loop is an `if`, which becomes a mask.
- No state that lives across turns except what the program itself keeps.

## What there is

- `fn f(..) yields T`, `yield`, and `for` over it. The function's body stands in place of the loop and the loop's body at each `yield`. `break`, `return`, `?` and a panic
  end the body's values first and then the walk's, once each.
- An iterator that is a type of its own takes part with `impl Walk for It { fn run(self) yields T { .. } }` beside `next`. Slices, windows, chunks, characters, bytes, lines
  and the adapters `map`, `filter`, `filter_map`, `enumerate`, `take`, `skip`, their `_while` forms, `chain`, `flatten`, `cloned`, `copied` and `inspect` have one.
  Whatever has none is asked with `next`, as before. So are the innermost walks of a chain that would make its loop too large: `limits` in
  [walk.zig](/compiler/src/rust/mono/walk.zig) says how large a loop may become.
- Which to write: a function that yields, unless callers need the length before the walk, the back end, or a copy of where it stands. Only a type has those.

A walk holds no borrow of its own values across a `yield`: that is refused (E0626) with what to do instead. Four things wait for that:

- lending one buffer for each turn, and `mut` rows one after the other,
- a walk under a lock that it took itself, such as that of the shared map, which keeps its `for_each` until then,
- a walk that calls itself,
- `steps()`. A walk is still an `Iterator`, so `next()` works on it.

The programs written by hand in this form, in millions of cycles on one core of an M-series Mac:

| | Blood | asks for the next | runs the body |
|---|---|---|---|
| ordered map walk | 1178 | 3994 | 1871 |
| words | 244 | 330 | 341 |
| lines of a 50 MB file | 107 | 216 | 146 |
| TOML | 142 | 635 | 520 |

These are no limit of the form. The compiler that built them did not yet carry facts from one test to the next, and the map had 15 entries in a node, not 31.
The lines were searched byte by byte, against 32 at once. Words got no faster because each byte waits for the load of the one before it, and the form changes nothing about that.

## Order

1. Before anything is built: four programs of the comparison with Blood written by hand in the form that this would give, to see what it is worth. Ordered map walk, words, lines of a file, TOML.
2. `yields` and `for`, with the walks of slices, ranges, lists, tables and maps on it.
3. The adapters, and `after`, `until` for bytes.
4. The rewrite of our packages, by one program.

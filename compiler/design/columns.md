# Columns instead of rows

Today [`own::Soa`](/packages/own/src/soa.bl) takes tuples. Its example shows
how to split a fixed batch of records in Blaze 2027.

The proposed `Soa<T>` stores rows as columns for any `T` with fields. No macro
names the fields again and no `unsafe impl` lists their offsets. The compiler
knows both.

```rust
type Particle(x: f32, y: f32, alive: bool)

let mut all = Soa::<Particle>::new();
all.push(Particle(x: 1.0, y: 2.0, alive: true));

for p in mut all { p.x += p.y; }

let height = all.y.sum();
```

The loop is the one that a `Vec<Particle>` has. `p` is a row of borrows, one for
each field, so `p.x` is a place in the column `x`. Only the columns that the body
names are read. Changing `Vec` to `Soa` changes the memory and not the program.

There is no index, so no bounds check and no way to pair row 3 of one column with
row 4 of another. `zip` is for two tables that do not belong together. A program
that needs a whole column has it as a slice: `all.y`, or `mut all.x`. Columns are
separate fields, so changing one while reading another needs no special rule. A
misspelled column is the ordinary error for a missing field.

## What the language needs

One primitive: a type with the fields of `T`, each with its type mapped.

```rust
trait Map { type Of<F>; }

type Slices<'a>()
impl<'a> Map for Slices<'a> { type Of<F> = &'a [F]; }

type Columns<'a, T> = Each<T, Slices<'a>>;
```

`Each<T, M>` has the names and order of `T`'s fields. The checker resolves
`each.x` to `M::Of<F>` for the type `F` of `T.x`, also when only `M` is known.
`Each::build(f)` calls `f` once for each field, with the field's type, name,
size and offset, and gives what it returns to that field. If a call fails,
the fields built before it are dropped.

The same primitive gives a patch with every field optional, a row of borrows,
and a batch with one vector register per field. None of them is built in.

## What `Soa` promises

- One allocation. Each column is contiguous and aligned for its field.
- A loop over rows compiles to what one pointer for each used column would, and
  vectorizes like a loop over plain slices.
- All columns have the same length, and the range proof may use that.
- `pop` and `swap_remove` return a whole `T`. Dropping rows drops whole values,
  so a `T` with its own cleanup works.
- A `bool` takes a byte, so that `c.alive` is a slice. Use a bit set for bits.
- A field that is itself a record stays together. Write its parts as fields
  to separate them.

`Soa` is a promise about memory. For a private `Vec<T>` the optimizer may
[choose columns itself](heap-layout.md) and nobody writes anything.

## Order

1. `Each` in the checker, then `packages/soa` on it.
2. Move the six tables in `packages/lir` and delete the macro `soa!`, the
   versions over tuples in `packages/own` and their branded columns.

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

let c = all.columns_mut();
for i in c.x.indices() { c.x[i] += c.y[i]; }
```

`c.x` is an ordinary slice. The columns are separate fields, so writing `c.x`
while reading `c.y` needs no special rule. A misspelled column is the ordinary
error for a missing field.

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

# Tables

Everything that has many of something is a table: the stars of a game, the files of a folder, the functions of a program, the rows of a
database. One type holds them, one way asks about them, and one primitive of the language is enough to write it as a library.

```
type Body(at: Vec2, speed: Vec2)
type Burning(until: Tick)

type World(bodies: Table<Body>, burning: Table<Burning, Key<Body>>)

fn move(mut bodies: Table<Body>) {
    for b in mut bodies { b.at += b.speed }
}

let k = world.bodies.add(Body(at: start, speed: up))
world.burning.set(k, Burning(until: now + 60))

for (b, fire) in world.bodies.with(world.burning) { smoke(b.at) }
world.bodies.where(.at.y < 0).count()
```

## The words of an ECS

Nothing here is an entity component system, and nothing of one is missing.

| There | Here |
|---|---|
| entity | `Key<Body>`. It says what it is the key of |
| component | a field, or a table with the key of another one when few have it |
| tag | such a table with an empty row |
| system | a function. Its parameters say what it reads and changes |
| schedule | the calls, in order. Functions that change different tables may run at once, which their signatures show |
| query | `for`, `where`, `with`, as for every other table |
| relation, parent | a field of type `Key<Node>` |
| prefab | a function that returns a row |
| observer | `table.changes(since)` |
| resource, singleton | a field of `World` |
| reflection, snapshot | [`Each`](#the-one-primitive), as for every other type |

## `Table<T, K = Key<T>>`

- **A key names one row for ever.** It is not used again after the row is gone: `table.get(key)` is then `None`, never another row.
  `Key<Body>` is no `Key<Star>`.
- With the default the table makes the keys and has `add(row) -> Key<T>`. With a key of another kind it has `set(key, row)`.
- **Rows go in the order in which they came**, on every machine and in every run. So a run can be repeated. Removing a row leaves the
  order of the others.
- **Fields are columns.** A loop reads only the fields that its body names. `table.at` is the slice of one column. It compiles to what one pointer
  for each used column would, and vectorizes like loops over plain slices. All columns have one length, and the range proof uses that.
- A `T` with a cleanup of its own works: rows leave as whole values. A field that is a record stays together.
- `remove(mut world, key)` takes the row out of every table of `world` that has this key. It is an ordinary function over `Each`.
- An index is a query that is [kept up to date](queries.md#what-each-answer-can-do): `nodes.per(.parent).keep()`.

There is no index into the rows from outside, so no bounds check and no way to pair row 3 of one table with row 4 of another. `with` pairs by key.

## Who may change a table

| | Changes | In a snapshot of the world |
|---|---|---|
| a table in the state | with each event | yes |
| a table of the release: assets, settings, levels | with a deploy only | no, the state holds the key |

`Asset<T>` is a key into a table of the release. It has a type of its own because it promises more: a release that lacks something which the state still
names is refused, so reading it gives `T` and not `Option<T>`.

```
let hero: Asset<Texture> = asset("hero.png", decode_png)
```

## The one primitive

A type with the fields of `T`, each with its type mapped, and a way to visit them.

```
trait Map { type Of<F> }

type Columns()
impl Map for Columns { type Of<F> = List<F> }

type Stored<T>(columns: Each<T, Columns>, keys: List<Key<T>>)
```

- `Each<T, M>` has the names and order of `T`'s fields. The checker resolves `each.x` to `M::Of<F>` for the type `F` of `T.x`, also when only `M` is known.
- `Each::build(f)` calls `f` once for each field with the field's type, name, declared default, size and offset, and gives what it returns to that field. If a call fails, the
  fields built before it are dropped.
- For a type with variants it has the variants, each with its fields. A `match` on one gives the same.
- All of it is decided when the program is compiled. The loop over the fields is unrolled and leaves no trace of itself.
- A sealed type is visited only where its fields can be seen.

What is written with it, and is today in the compiler, in a macro or written again for each type:

| | with `Of<F>` = |
|---|---|
| columns of a table | a list of `F` |
| a row of a table in a loop | a borrow of `F` |
| a change to a value (`Patch`) | `Option<F>` |
| a batch for the vector unit | one register of `F` |
| save, load, compare, hash, show | nothing, only the visit |
| the shape of a type, and the way from an older shape | name, type and default |

So a user can write a table of another kind, or another format to save in, that is as good as ours.

## What goes

| Today | Lines | Then |
|---|---|---|
| `own::Soa` over tuples, `raw_soa`, `indexed_soa`, the macro `soa!` in `lir` | | `Table` |
| `typed-table` | 1,039 | `Table` |
| `ecs` | 23,006 | `Table` |
| `harness-native-flecs` and its derive | 7,335 | `Table` |
| `frame`, which nothing uses | 3,486 | `where`, `with`, `per` of [questions](queries.md) |

`columns` stays: it holds tables whose fields are known only when the program runs, for Parquet and Arrow.

## Order

1. `Each` in the checker, with a test type of its own and a test on the emitted code.
2. `packages/table`, and the example game on it.
3. The tables in `lir`, `own::Soa` and `typed-table`.
4. `ui`, the site and the explorer, then the harness, and `ecs` is gone. One user at a time, each with its tests.

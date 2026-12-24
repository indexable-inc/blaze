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
| relation, parent, child | what the rows of a table [belong to](#relations), or a field of type `Key<Node>` |
| prefab, template | a function that returns [a scene](#scenes) |
| observer | `table.changes(since)` |
| resource, singleton | a field of `World` |
| reflection, snapshot | [`Each`](#the-one-primitive), as for every other type |

## `Table<T, K = Key<T>>`

- **A key names one row for ever.** It is not used again after the row is gone: `table.get(key)` is then `None`, never another row.
  `Key<Body>` is no `Key<Star>`.
- With the default the table makes the keys and has `add(row) -> Key<T>`. The other kinds of `K` say what a row [belongs to](#relations).
- **Rows go in the order in which they came**, on every machine and in every run. So a run can be repeated. Removing a row leaves the
  order of the others.
- **Fields are columns.** A loop reads only the fields that its body names. `table.at` is the slice of one column. It compiles to what one pointer
  for each used column would, and vectorizes like loops over plain slices. All columns have one length, and the range proof uses that.
- A `T` with a cleanup of its own works: rows leave as whole values. A field that is a record stays together.
- `remove(mut world, key)` takes out the row and every row that belongs to it, in all tables of `world`. It is an ordinary function
  over the fields of the world.
- An index is a query that is [kept up to date](queries.md#what-each-answer-can-do): `nodes.per(.parent).keep()`.

There is no index into the rows from outside, so no bounds check and no way to pair row 3 of one table with row 4 of another. `with` pairs by key.

## Relations

**The second parameter of a table says what its rows belong to, and they go with it.** A key in an ordinary field only mentions a row.
There is no list of kinds of relation and no setting for one.

```
type World(
    ships: Table<Ship>,                                             // rows of their own
    burning: Table<Burning, Key<Ship>>,                             // at most one for each ship
    masts: Table<Mast, Owner<Ship>>,                                // any number for each ship, with keys of their own
    likes: Table<Likes, (from: Key<Sailor>, to: Key<Sailor>)>,      // one for each pair, with data
    friends: Table<(), Both<Sailor>>,                               // one for each pair, in no order
    nodes: Table<Node, Owner<Node, Option<Key<Node>>>>,             // a tree: a root has no owner
)

world.masts.add(ship, Mast(x: 2, height: 12))
world.masts.of(ship)                              // down
world.masts.with(world.ships)                     // up: each mast and its ship
world.friends.set(both(anne, bo), ())
world.friends.of(bo)                              // from either end
world.likes.where(.to == anne)
```

- `of(key)` gives the rows that belong to `key`. `remove` takes out exactly these. Both look them up in one index for each part of
  `K`, so removing a ship does not read the other ships' masts.
- **An owner stands before what it owns**, in a tree too. So a plain loop meets parents first. `move(key, to: owner)` puts the row and all
  below it at the end, and refuses an owner that is below the row. So a tree has no circle, and nobody asks for that.
- A row in a loop has the fields of `T`, its `key`, and the parts of `K` by name: `owner`, or `from` and `to`. A `T` that has such a
  field itself is an error at the table.
- `Owner` and `Both` are types of the package. A kind of your own implements the same trait: which keys it holds, and in which order.

What follows a chain is a function that uses itself ([questions](queries.md)). It names the tables that it reads with `using`.

```
type Places = Table<Place, Owner<Place, Option<Key<Place>>>>

fn inside(place: Key<Place>, of: Key<Place>) -> bool using places: &Places {
    places.get(place) is Some(p) && p.owner is Some(up) && (up == of || inside(up, of:))
}
fn color(place: Key<Place>) -> Option<Color> using places: &Places {
    let p = places.get(place)?
    p.color ?? color(p.owner?)
}
```

`inside(kitchen, of: house)` asks once, and `rows(inside).where(.of == house)` gives all. The same holds for a function with a value:
`rows(color)` has the column `value`, and leaves out a place without one. With `keep()` a change of one color reaches the places
below it and no others. **A function is a table of its answers**: this one idea stands for the settings of flecs that follow a chain.

| flecs | here |
|---|---|
| `ChildOf`, `Parent`, `OnDeleteTarget: Delete` | `Owner<Ship>` |
| `Exclusive`, `Union` | a table with `Key<Ship>`, or a field. A state is a field with a type of variants |
| `(Likes, Alice)`, a pair with data, many targets | a table for each pair, the data is its row |
| a pair with a value, `TargetKind` | `K` holds any value: `(Key<Unit>, u8)` |
| `Symmetric` | `Both<Sailor>`: one row, so its two sides cannot differ |
| `Transitive`, `Reflexive` | a function that uses itself, `a == b \|\|` in front |
| `Traversable`, `up`, `self\|up`, events along the chain | the same with a value, as `color` |
| `cascade`, `desc`, `ParentDepth` | the order of the table, or `.reversed()` |
| `Acyclic` | `move` refuses, for a tree. For others a law |
| `(Likes, *)`, `(*, Alice)`, `(Likes, _)` | `where(.from == k)`, `where(.to == k)`, `some` |
| `(*, *)`: whatever names this row | `mentions(world, key)`, a function over the fields of the world, for an inspector |
| variables that join | the same name twice in a function |
| `OnDeleteTarget: Remove` | the default for every `K`. A key in a field stays, and `get` gives `None` |
| `OnDeleteTarget: Panic` | ask `of(key).is_empty()` first |
| `IsA`, `Inherit`, `Override` | a kind is a row: `ship.speed ?? kinds.get(ship.kind)?.speed`. A copy is a value |
| `IsA` as a question: every vehicle | a type of variants, or `inside` over the kinds |
| `OneOf` | a type of variants, or `Key<Food>` |
| `With` | both in one row. For relations `likes(a, to: b) \|\| loves(a, to: b)` |
| `Relationship`, `Target`, `Trait`, `PairIsTag`, `Final` | the types say it |
| `OrderedChildren` | rows have an order |
| `DependsOn` | the order of the calls |
| `SlotOf` | a label in the scene |
| `Sparse`, `DontFragment` | nothing to say: a new fact about a row never moves the row |

### What must hold

A condition over several rows is a law with a key: it is asked for every row. This covers what is left of the settings: no circle among
tasks, one ship at a berth, a captain who is in the crew.

```
#[blaze::law]
fn no_circle(task: Key<Task>) -> bool using needs: &Needs { !before(task, task) }
```

`broken(world)` gives the rows for which a law does not hold, each with `why`. Nothing is taken back in silence. On a circle a
question still ends, because `rows` finds the smallest set. flecs does not promise to find a circle.

## Scenes

**A scene is a value: the fields of a row, and below the names of tables what belongs to it.** `Scene<Ship>` is made from the type of the
world. It has the fields of `Ship` and one for each table whose rows belong to a ship: `Option<Burning>`, `List<Scene<Mast>>`. Left out,
they are empty.

```
fn sloop(speed: f32 = 8, guns: u32 = 4) -> Scene<Ship> {
    (
        speed:,
        masts: [2, 8].map(|x| (x:, height: 12, sails: [(area: 40), (area: 25)])),
        cannons: (0..guns).map(|i| (x: i / 2, port: i % 2 == 0)),
        crew: [
            (label: "bo", name: "Bo"),
            (name: "Anne", friends: ["bo"]),
            (name: "Cy", friends: ["bo"]),
        ],
    )
}

world.add(sloop())
world.add<Ship>((burning: (until: 60), ..sloop(speed: 11, guns: 8)))
```

- `add` puts each part into its table, below the key that the row above just got, and gives the key of the ship. The parts need no
  `Mast` or `Sail` in front, since the place gives the type. A mast in a sail, a wrong field or a table that the world does not have
  is an error at that word when the program is compiled.
- A **label** names a row inside its scene. Below a row stand its relations, each with the other end, which is a label or a `Key`, and
  with the data if there is some: `likes: [(to: "bo", since: 3)]`. An unknown label is an error of `add` that lists the labels.
- A **prefab** is a function, its parameters are the parameters. A **variant** is an update of the value. A part that a caller chooses, such
  as a facade of a building, is a parameter `fn(height: f32) -> Scene<Wall>`.
- Constants, loops, conditions and functions are those of the language.

**A template is the difference of two scenes.** `change(mut world, key, from: a, to: b)` does to the rows below `key` what turns `a` into `b`:
it writes the fields that differ, adds what is new and takes out what is gone. All else stays, such as the place to which the ship has
sailed or a fire that another package lit. A row is the same in both if its label is the same, or without a label its place in the list.

```
for (key, was, now) in world.yards.changes(since).collect() {
    world.change(key, from: sloop(guns: was.guns), to: sloop(guns: now.guns))
}
```

So the step says when a template runs and what it depends on. flecs script finds both out at run time, and needs a call to `modified` when
a system wrote the value directly.

The same scene in four forms, in tokens as [counted before](syntax-without-habits.md#how-to-read-the-numbers), without the declarations of
the components. None was run.

| | Tokens | Lines | A wrong name is found |
|---|---:|---:|---|
| flecs script | 157 | 22 | when the script is read |
| the value above | 172 | 14 | when the program is compiled |
| a function that calls `add` on each table | 235 | 18 | when the program is compiled |
| `SceneBuilder` of `packages/ecs` | 452 | 36 | when the program is compiled, a name of an entity when it runs |

flecs script wins by the type of the result and by `.map(|x| ..)` against `for`. It can also be loaded while the program runs. A scene
without loops can be a [file of literals](records.md#reading-a-file-planned) for that.

<details><summary>The same ships in flecs script</summary>

```
template Sloop {
  prop speed: f32 = 8
  prop guns: i32 = 4

  Ship: {speed: speed}
  for x in [2, 8] {
    {
      Mast: {x: x, height: 12}
      { Sail: {area: 40} }
      { Sail: {area: 25} }
    }
  }
  for i in 0..guns {
    { Cannon: {x: i / 2, port: i % 2 == 0} }
  }
  bo { Sailor: {name: "Bo"} }
  anne { Sailor: {name: "Anne"}; (Friend, bo) }
  cy { Sailor: {name: "Cy"}; (Friend, bo) }
}

Sloop swift()
Sloop fury(speed: 11, guns: 8) {
  Burning: {until: 60}
}
```

</details>

## Packages

A package brings types and functions over the tables that it is handed. It never sees the world. The program writes the world, so its type is
the list of what is in the game.

```
// package fire, which knows no ship
type Burning(until: Tick)
fn step<T>(mut burning: Table<Burning, Key<T>>, now: Tick) { burning.remove_where(.until < now) }

// the program
type World(
    ships: Table<Ship>, masts: Table<Mast, Owner<Ship>>, sails: Table<Sail, Owner<Mast>>,
    burning: Table<fire::Burning, Key<Ship>>, waves: Table<sea::Wave>,
)

fn step(mut world: World, now: Tick) {
    sea::step(mut world.waves, now)
    wind::step(mut world.ships.speed, world.sails)
    fire::step(mut world.burning, now)
}
```

- **To add data to rows of another package**: a table that belongs to `Key<T>`, with `T` left open. The owner is not changed and does not
  know. The row goes when the owner's row goes.
- **Ask for the column, not the table.** `mut world.ships.speed` says that the speed is changed and nothing else, and the package need not
  know `Ship`. A column knows the keys of its table, so `with` works on it.
- **At once**: `together(|| sea::step(..), || fire::step(..))`. The borrows and the effects of the two calls are the proof. If they clash, the
  error names the column. There is no schedule to declare and no system that can lie about what it touches. The answer is that of the written order.
- **To take one out**: delete its fields in `World`. Each place that still uses them is an error, and nothing is registered elsewhere. An
  old saved state names the table that has no place now, and the program says whether to drop it.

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

## Open

What this page asks of the language beyond `Each`. Each has a recommendation, and none blocks `Each` or the package without scenes.

1. **The fields of a mapped type as own fields**: `type Table<T, K>(..Each<T, Columns>, keys: K::Store)`. Without it `world.ships.speed` and
   `world.ships.at` go through one borrow of the table, and two packages cannot have one each. It is the open row of
   [records](records.md#identity) in a declaration. Recommended. It serves `Scene` and a type that wraps another as well.
2. **`Scene<T>` is a type computed from the type of the world**: [`const { scene::<World, T>() }`](type-of.md) with a name around it, which
   lets a tree contain itself. Recommended over a choice by type inside `Map`, since that would be a second way to compute a type.
   Until it runs, a scene is the function with `add`, which needs nothing new. A package that does not know the world cannot name `Scene`:
   it returns rows of its own.
3. **`rows(f)` for a function with a value**, and tables read through `using`. Recommended: `bool` is the case with no value.
4. **When a law over keys is asked.** Recommended: after each step in a test, when a state is loaded, and where the program calls
   `broken(world)`. Not after each change in a release, which would hide a cost.
5. **Which row came from which part of a scene.** `change` has to know it after some of the rows were removed. Recommended: a table
   `parts` of the world that `add` fills. A world without it has no `change`, and the error says which field to add. So it is in the
   snapshot, and who has no templates pays nothing.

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
2. `packages/table` with what rows belong to, and the example game on it. Scenes as functions with `add`.
   Then the fields of a mapped type as own fields, `Scene` and `change`.
3. The tables in `lir`, `own::Soa` and `typed-table`.
4. `ui`, the site and the explorer, then the harness, and `ecs` is gone. One user at a time, each with its tests.

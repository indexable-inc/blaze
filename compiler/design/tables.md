# The world and its tables

A program with many things of many kinds is a world: a game, a drawing, the state of a server. Packages bring the kinds and what happens to
them, and none has to know the others. What lies underneath are tables, and a program that has one kind of thing uses a table alone.

```
let mut world = World(ocean, physics, npc, Wind(18))
let ship = world.spawn(cad::frigate())
world.spawn(Sailor(), Aboard(ship), count: 24)
world.run()
```

```
// package npc
type Sailor(strength: f32 = 1)
type Aboard(ship: Entity<Ship>)
type Does(job: Entity): Many

step haul(Does(mut ?sail: Sail)) using dt: Time { sail.set += 0.1 * dt }
step row(?s: Sailor, Aboard(mut ?v: Velocity)) using dt: Time { v.x += s.strength * dt }

for (Sailor, Does(?job), (?mate, Does(?job))) in world { .. }
```

- An **entity** has any components, one of each type unless the type says [`Many`](#relations). A **component** is a value of an ordinary type. Any package may add one of
  its own to an entity that another package made.
- A **relation** is a component that holds an entity.
- A **system** is a function whose parameters are a question. The world runs it for every answer.
- A **module** is a package. Its types and systems are there because it stands in `World(..)`, and gone when it does not.

## Patterns

A question about entities is a pattern. **A name with `?` is new, and every other name means what it means everywhere else.**

| Written | Meaning |
|---|---|
| `?job` | a hole with a name: any answer, and the body has it as `job` |
| the same hole twice | the same thing. That is the join |
| `?` | a hole whose answer nobody needs |
| `Sailor` | a kind: the entity has one |
| `?s: Sailor`, `mut ?s: Sailor` | and lends it, to read or to change |
| `?fire: Burning?` | the component or `None`, so this one never fails |
| `?me` | the entity itself |
| `Does(Risky)` | the relation leads to an entity of this kind |
| `Does(?sail: Sail)`, `Does(mut ?sail: Sail)` | and lends its component |
| `Aboard(ship)` | leads to exactly this one, a value in scope |
| `Likes(?who, since: ?day)`, `Sail(area: 40)` | a field, by its name |
| `!Burning`, `!Does(Risky)` | nothing fits |
| `(Sailor, ..), (Ship, ..)` | **brackets hold one entity.** A comma means the same entity, brackets beside brackets another one, never the same |
| `In+(Harbor)`, `In*(Harbor)` | the relation one or more times, or also not at all |

```
for (?me, Sailor, Aboard(?ship), Friend(?other), (?other, Aboard(?ship))) in world { cheer(me, other) }
for (?ship, Ship, !(Aboard(?ship))) in world { drift(ship) }
world[Sailor, Aboard(ship)].count()
world[Sailor, Does(?job)].sort(.job)
```

- **A row is one answer for the entity and its named holes.** So `Does(?)` gives a sailor with three jobs once, and `Does(?job)` three times.
- `world[..]` is a question as a value, and goes on as every [question](queries.md). `for` does something with each answer.
- `Does(risky)` is an error, "there is no `risky`", which offers `Risky` and `?risky`. It never matches everything.
- A named hole only inside `!` has no answer: write `?`. In `!(Aboard(?ship))` the hole is named outside as well. Brackets beside brackets that
  share no hole are an error, unless `cross` says that it is meant.

**Three operations on a relation, and no more.** *Follow* it: write a pattern in its place. *Turn it around*: `(?who, Does(?job))` with `job` known. As a
relation always stands with a name at both ends, it reads the same from both, and an operator for it would only be a second way. *Repeat* it: `+`
and `*`. With comma, `!` and `|` this is what flecs, Datalog and graph query languages offer in one pattern. A path that repeats over **several**
relations at once is [a function that uses itself](queries.md).

### Why the new name has the mark

- flecs marks variables as well, `$x`, and has `*` for each and `_` for any. Here the name decides between these two.
- The [Verse calculus](https://doi.org/10.1145/3607845) writes `∃x` before a logical variable is used. `?x` says the same where it is used, with one token.
- [Datafun](https://www.rntz.net/files/datafun.pdf) marks the other side: `(!b, c)` is equal to the `b` that I have, and a bare name is new. Then a
  misspelled name is a new one, and matches all. With the mark on the new name, a misspelled one is an error, and a bare name means the same as
  in all other code.

### What `?` meets in the grammar

At the start of an operand or pattern `?` is a hole, and after an operand it is `e?`, `T?` or `a ?? b`. One token decides. Three cases are left:

1. **An arm that ends in a block needs no comma**, and a `?` goes on with the block: `None => { a } ?x => b` reads as `{ a }?`. An arm therefore ends at a
   block that a new line follows. `{ a }?` on one line stays. This matters only if `match` has holes.
2. **In `world[..]` stand expressions.** `Does+(Harbor)` is there an addition, and `Burning?` an `e?`. The tree is read again as a pattern when the type of
   `world` takes one, as an assignment to `(a, b)` is today. A parameter list and a `for` read a pattern from the start.
3. `??x` is refused: a hole has one `?`.

## Systems

`step haul(..)` is a function of the kind `step`, as `test name { }` is one of the kind `test`. A plain `fn` is a helper and is never run by
the world. Without a mark, a helper that changes a sail would run by itself, and nobody would see it. A system can still be called, with values.

- **Entity or world.** Parameters are asked of entities. What there is once, such as time, wind or a log, stands behind `using`, where
  the language already keeps what a function takes from its surroundings. The world supplies it, from its own values or from what the
  program handed to `run`. A system that uses `Net` runs only in a world that was given one.
- **Conditions**: `requires hull.strength <= 0` chooses the entities. In a plain call it is what the caller has to make true.
- **Spawn, add, remove**: `using later: Later` collects them, and they happen in order when the system has ended.
- **What is new**: `Added(Burning)`, `Changed(..)`, `Gone(..)` hold for what happened since this system last ran. So an observer is a
  system. Lending with `mut` counts as a change. `world.changes(since)` gives the same as rows, to save or to send. In flecs the order of two observers of one event is undefined.
- **An event** is an entity: `world.send(Hit(ship, 10))` spawns one that is gone when each system had its turn.

### Two sailors on one sail

A system runs once for each answer, **one after the other**: in the order in which the entities were made, and for one entity in the
order of its relations. Each turn borrows the sail anew, so `mut` is never lent twice at a time. The loan ends with the turn and cannot
be kept or collected.

- Turns that have no changed entity in common may run at once, all others run in order. So the result has the same bits on any number of cores,
  also for sums of floats.
- Within one turn, a component that is asked for twice, once with `mut`, has to belong to two entities. Brackets beside brackets are
  two entities, and so are both ends of a `Tree`. An entity that another relation leads to may be the same one: then it is an error that
  names both places.
- Through its own `mut` a turn sees what the turns before it left, as `+=` needs. **A turn that reads by another way what other turns of the
  system write** would depend on the order without saying so. Along a `Tree` it is
  allowed and runs parents first, so one line places everything below the roots. Elsewhere it is an error that offers `Before<Velocity>`, the value
  from before the system.

```
step place(?local: Local, PartOf(?above: Place), mut ?place: Place) { place = above * local }
```

### The order

**The systems run one after another: in the order of the modules in `World(..)`, and of the text inside a module.** Nothing else decides what a
world means, so a change to one signature never moves a system. Two run at once only where nobody can tell the difference, which their
signatures show.

- `World(..)` takes a package or a part of one: `World(physics::move, game, physics::settle)` puts a game between two halves of another
  package. So no system needs a word about its place. A part that is listed twice is an error.
- Each kind has its own occasion and its own list: `start` once, `step` for each turn, `draw` for each picture, or one of a package.
- `world.plan()` gives the order as rows, and what runs at once. Where a system reads what a later one writes, it says so:
  `npc::row reads Velocity, which physics::move writes later: it sees the turn before`. It does not reorder.
- `world.step()` is one turn, for a test.

## Relations

`type Aboard(ship: Entity<Ship>)` is all. As an entity has one component of each type, it is aboard one ship, and `set` moves it. What is
different from that is a fact at the type, an ordinary trait of the package with nothing to write:

| Fact | Meaning | What it gives |
|---|---|---|
| `Many` | several, one for each target | |
| `Mutual` | holds from both ends, stored once | the ends cannot differ |
| `Tree` | never leads back. `set` refuses it, with the way that it would close | parents first, two known entities |
| `Owned` | the entity goes with its target | |
| `From<Kind>`, on any component | an entity without one has that of its `Kind`, any number of steps up | shared data, one copy |

`PartOf(parent)` is `Tree` and `Owned`, and nothing in it is special.

**An `Entity<Ship>` in a component is a ship that is there.** When it goes or stops being a ship, the world takes the component away.
`Option` becomes `None`, a list loses the element. So following a relation never fails and needs no check. In a variable it may be old, and
`world[ship]` gives an `Option`. `Entity` without a type may be anything.

Both ends are kept in an index, so `Aboard(ship)` is as fast from the ship as from the sailor.

| flecs | here |
|---|---|
| `(Likes, Alice)`, with data | `Likes(alice, since: 3)` |
| `Exclusive`, `Union` | the normal case |
| `Symmetric`, `Acyclic` | `Mutual`, `Tree` |
| `Transitive`, `Reflexive` | `In+(..)`, `In*(..)` in the question. `In(..)` stays the direct one |
| `Traversable`, `up`, `self\|up` | the same, or `From` for the nearest |
| `cascade`, `ParentDepth` | a system that reads above what it writes below |
| `$x`, `(Likes, *)`, `(Likes, _)` | `?x`, `Likes(?who)`, `Likes(?)` |
| `(*, Alice)` | `world.mentions(alice)` |
| `OnDeleteTarget`: remove, delete, panic | the normal case, `Owned`, ask first |
| `IsA`, `Inherit`, `Override` | `Kind(brig)` with `From<Kind>`. An own component wins |
| `OneOf`, `Target`, `Relationship`, `TargetKind` | the type of the field: `Entity<Food>` |
| `With` | a scene, or one component. For relations `Likes(x) \| Loves(x)` |
| `Singleton` | `using` |
| `Sparse`, `DontFragment`, `CanToggle` | nothing to say, see [underneath](#underneath) |
| `DependsOn` | the order in `World(..)` |

What is left are conditions of a program: one ship at a berth, a captain from the crew. They are laws over an entity. `world.broken()` gives the
entities for which one does not hold. It is asked after each step in a test, when a state is loaded, and where the program says so.

A question that no pattern can say, such as the shortest way, is a function that uses itself and `rows(f)` ([questions](queries.md)).

## Scenes

**An entity is written as it is matched**: a record, whose elements without a name are components. An element with a name is a part of it,
an entity of its own. This is the scope of flecs script with the records that the language has.

```
fn frigate(speed: f32 = 8, guns: u32 = 4) -> Scene<Ship> {
    (
        Ship(speed:),
        masts: [2, 8].map(|x| (Mast(x:, height: 12), sails: [Sail(area: 40), Sail(area: 25)])),
        cannons: (0..guns).map(|i| Cannon(x: i / 2, port: i % 2 == 0)),
        bo: (Sailor(name: "Bo"), Aboard(.Up)),
        anne: (Sailor(name: "Anne"), Aboard(.Up), Friend("bo")),
        cy: (Sailor(name: "Cy"), Aboard(.Up), Friend("bo")),
    )
}

world.add(
    swift: frigate(),
    fury: (Burning(until: 60), ..frigate(speed: 11, guns: 8)),
)
```

- `Scene<Ship>` is any such record that has a `Ship`. It is a value: it can be kept, compared, changed and spawned many times.
- A named element is `PartOf` what is around it. Another relation is written: `Aboard(.Up)`, where `.Up` is the entity around.
- In the place of an entity a text names a part, looked for from the inside out: `Friend("bo")`, `Friend("fury.bo")`. `add` finds the entity for each
  name and for `.Up`, and checks its type. In a scene, and only there, an `Entity` may be a name that is still to be found.
- **`..base` stands last**, as in every [record](records.md#identity), and what is written wins: a component by its type, a part by its name.
- **Beside `..base` a name means a part that the base has.** A new one is marked: `(new flag: Flag(), ..frigate())`. So `mast:` for `masts:`, and
  `guns:` for `cannons:`, is an error that lists the parts and offers `new`. So is `new` for a part that is there.
- `world.add` takes the same record for the world itself, so `Wind(18)` among its elements replaces the wind.
- **A template is the difference of two scenes.** `world.change(ship, from: frigate(guns: 4), to: frigate(guns: 6))` writes what differs, adds
  what is new and takes out what is gone. All else stays, such as the place to which the ship has sailed. A part is known by its name, in a
  list by its place. A system over `Changed` calls it, so its place in the order says when.

| flecs script | here |
|---|---|
| `Position: {10, 20}`, tag, pair, kind | an element: `Position(10, 20)`, `Docked()`, `Friend(bo)`, `Ship()` |
| `Position = {y: 30}` | `Patch<Position>(y: 30)`, over what the base has |
| `prefab`, `: SpaceShip`, variants | a function, `..frigate()` for a copy, `Kind(..)` for shared data |
| children, slots, paths | names: `world.at("fury.bo")` |
| `template`, `prop` with a default | a function and its parameters |
| `prop facade: value(Facade)` | a parameter `fn(height: f32) -> Scene<Facade>` |
| `mut` of a template | a component |
| `const`, functions, `match`, `with` | the language |
| `if lit { Emissive: {1} }` | an element `Emissive?`, present or not |
| `for` | a list |
| `this`, `parent` | `.Up` |
| `$`, singletons | an element of `world.add` |
| reactive to all that it reads | to its parameters |
| `async`, `await` | not here |
| loaded while the program runs | a [file of literals](records.md#reading-a-file-planned), without loops and calls |

The same two ships, in tokens as [counted elsewhere](syntax-without-habits.md#how-to-read-the-numbers), without declarations. None was compiled or run.

| | Tokens | A wrong component or field | A wrong name of a part |
|---|---:|---|---|
| flecs script | 175 | when it is read | when it is read |
| the record | 200 | when compiled | in `world.add`, with the names there are |
| calls: `let bo = s.spawn(..)` | 220 | when compiled | when compiled |
| `SceneBuilder` in `packages/ecs`, without `Aboard` | 452 | when compiled | when it runs |

**The record is the one form.** It is shorter than the calls, it can be varied with `..`, its names give the slots and what `change` needs. It
falls short of flecs script in three things: 25 tokens, loading a scene with loops while the
program runs, and following by itself what it read. It falls short of the calls in one: a misspelled part is found by `add` and not by the checker,
unless the scene is a constant.

Questions both ways, against the query language of flecs, which is text:

| | here | tokens | flecs | tokens |
|---|---|---:|---|---:|
| up: a sailor pulls the ship | `?s: Sailor, Aboard(mut ?v: Velocity)` | 13 | `[in] Sailor, (Aboard, $ship), [inout] Velocity($ship)` | 20 |
| down: who is aboard | `Sailor, Aboard(?ship)` | 7 | `Sailor, (Aboard, $ship)` | 8 |
| friends on one ship | `?me, Sailor, Aboard(?ship), Friend(?other), (?other, Aboard(?ship))` | 27 | `Sailor, (Aboard, $ship), (Friend, $other), Aboard($other, $ship)` | 24 |
| nobody aboard | `?ship, Ship, !(Aboard(?ship))` | 13 | `Ship, !Aboard($sailor, $this)` | 11 |

## What the checker knows

`World(ocean, physics, npc)` has the modules in its type. **Closed is which code runs. Open is what an entity has.**

| Mistake | Found |
|---|---|
| a question about a component of a package that is not in the world | compiled: `npc::row asks for physics::Velocity. Add physics to World(..)` |
| a resource that nothing supplies | compiled, names the systems that use it |
| `Aboard(bo)` where `bo` is a sailor | compiled: `Aboard` holds an `Entity<Ship>`. By name in a scene: in `add` |
| the same component lent twice, one with `mut` | compiled |
| a relation that leads back | `set` fails |
| a question that no entity ever fits | `world.plan()` shows the count of answers |

A function that takes `world: World<_>` needs not list what it asks for. The set is inferred, as the errors of `T ! _`, and checked at the call.
The components belong to the package that declares them, and the program's own package is always there.

**A module that arrives while the program runs** is another call: `world.load(module)?` makes the same checks and gives the same words as an
error. `world.unload` takes its systems and components away, or says who still asks for them.

A state holds components by the name of their type, so a snapshot, a reload of code and another version of a package meet in one place:
[`Each`](#the-one-primitive) reads the old shape into the new one. A component of a module that is gone is reported, never dropped in silence.

## Underneath

The entities that were spawned with the same components share a table with a column for each. This is what flecs and Bevy do. EnTT keeps
one packed list for each component. Two choices differ from flecs, and nobody has to write a word about storage:

1. **A relation does not split a table.** The target is a column with an index. flecs makes a table for each parent, and offers `Parent` and
   `DontFragment` against it.
2. **An entity never moves.** A component that is added later is kept beside the table. When an eighth of a table's rows have it, it becomes a
   column with a bit for each row. Removing clears the bit. So adding `Burning` costs the same for a large entity as for a small one.

| Add one pair of `f32` to another, 200,000 entities | ns an entity |
|---|---:|
| one table | 0.41 to 0.45 |
| one table with a bit for each row, all set | 0.42 to 0.46 |
| a table for each target: 1,000, 100, 8, 1 rows | 0.45, 0.56, 0.66, 2.2 at best |
| two packed lists in the same order | 0.75 |
| two packed lists after many adds and removes | 1.8 to 2.2 |
| a rare component beside, one entity in 100, for each that has it | 1.8 to 2.0 |
| follow a relation, targets at random | 0.70 |
| follow a relation, 24 in a row to the same target | 4.0 to 4.9 |

🔅 one core of an M5 Max, best of 300, two runs, on a machine under heavy load. A model of the layouts in Zig, neither our code nor flecs, Bevy or EnTT. Real queries over a real world are still to be measured, and may change the choice. The columns fit in the
cache, so larger worlds favour columns more. The last row is a surprise. Probably each addition waits for the one before it to reach memory. So the
turns on one target are run as a group that borrows it once and keeps the field in a register. That is to be measured. The limit of an
eighth is a guess from these rows.

### `Table<T, K = Key<T>>`

What a program with one kind of thing uses, and what the world is made of.

```
type Body(at: Vec2, speed: Vec2)
fn move(mut bodies: Table<Body>) {
    for b in mut bodies { b.at += b.speed }
}
bodies.where(.at.y < 0).count()
```

- **A key names one row for ever.** It is not used again after the row is gone: `table.get(key)` is then `None`, never another row.
  `Key<Body>` is no `Key<Star>`. An `Entity` is such a key.
- With the default the table makes the keys and has `add(row) -> Key<T>`. With a key of another kind it has `set(key, row)`. `Owner<Ship>` as
  `K` allows many rows for one ship, with an index, and is what a relation is kept in.
- **Rows go in the order in which they came**, on every machine and in every run. So a run can be repeated. Removing a row leaves the
  order of the others.
- **Fields are columns.** A loop reads only the fields that its body names. `table.at` is the slice of one column. It compiles to what one pointer
  for each used column would, and vectorizes like loops over plain slices. All columns have one length, and the range proof uses that.
- A `T` with a cleanup of its own works: rows leave as whole values. A field that is a record stays together.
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

## What it asks of the language

The compiler learns no word of this page. Each point is a general form with other users. All but the last are decided. `Each` and `Table` need only the
seventh.

1. **Patterns ask by type.** A trait `Has<T>` says that a value can be asked for its part `T`. Also for an error with its causes, a request with its
   headers, a syntax node with its facts. With it `!P`, `R+(P)` and the same name twice.
2. **A library reads a pattern**, as it reads [the code of a closure](/compiler/src/rust/flow/quoted-code.md), so that `for P in world` and
   `for P in ls("src")` choose a plan. A `for` over such a thing takes what fits. Over a list a pattern that can fail stays an error.
3. **A module is a value** whose types and functions can be listed and called, and **a function has a kind**: `test`, `step`, `draw`, `route`, declared by
   a package. It replaces the runners of tests, entries and commands as well ([open there](without-macros.md)). Until then
   `#[step] fn haul(..)`.
4. **`type Does(job: Entity): Many`** states a trait that needs nothing written. Also for `Copy`.
5. **A record becomes a `Scene<Ship>`** where one is expected, through a trait of the library. `new` marks an element that the base lacks, in
   any record: `(new z: 0, ..point)` is a wider one.
6. **`Entity<(Ship, Hull)>` is accepted where `Entity<Ship>` is expected**: `spawn` knows all that it put in. It is the rule for unions, read the other way.
7. **The fields of a mapped type as own fields**: `type Table<T, K>(..Each<T, Columns>, keys: K::Store)`. Without it two systems cannot borrow two
   columns of one table.
8. **Holes in `match` too**, open. The rule would be one for the language: *where a pattern can fail, a bare name is looked up, and `?x` is new. Where it cannot
   fail, each name is new*, since there is nothing to compare: `let (a, b) = pair`, parameters, `|x|`, `for x in list`. So `Some(?x) => x`, `v is Some(?x)`, and
   `let Some(?x) = v else { .. }`. **Recommended.** A new value: `Some(limit) => ..` compares, where a guard is needed today. No mistake stays silent: 1,039 arms in
   our packages are a bare name that takes all, and a reader cannot tell which of them was meant to be a constant. The price is one token for each such name, about
   88,000, or 0.6 % of our code. The counts are from a rough scan of the text. The old spelling becomes an error that rewrites itself, unless
   the name is in scope: then both readings make sense, and it asks. Do it after the signature work, in `blaze-2027` alone.

## What goes

| Today | Lines | Then |
|---|---|---|
| `own::Soa` over tuples, `raw_soa`, `indexed_soa`, the macro `soa!` in `lir` | | `Table` |
| `typed-table` | 1,039 | `Table` |
| `ecs` | 23,006 | `World` |
| `harness-native-flecs` and its derive | 7,335 | `World` |
| `frame`, which nothing uses | 3,486 | `where`, `with`, `per` of [questions](queries.md) |

`columns` stays: it holds tables whose fields are known only when the program runs, for Parquet and Arrow.

## Order

1. `Each` in the checker, with a test type of its own and a test on the emitted code.
2. `packages/table`.
3. The world over it: spawn, relations with their facts, scenes, and the questions as calls. Then patterns, kinds and modules as they arrive in
   the checker, with the storm as the example: ocean, physics and npc.
4. The tables in `lir`, `own::Soa` and `typed-table`.
5. `ui`, the site and the explorer, then the harness, and `ecs` is gone. One user at a time, each with its tests.

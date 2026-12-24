# A value ends with the provider that made it

A slab can release a slot, a device can close a queue and an allocator can
free a buffer. The type of the provider alone cannot say *which* device or
slab owns a value. The [flow graph](teardown.zig) records the provider as a
place. This adds no field to the value and no runtime lookup.

```rust
#[blaze::drop_with]
trait With<C> {
    #[blaze::consumes]
    fn end(self, context: C);
}

struct Slab(i32);
#[blaze::linear] struct Slot(i32);
impl With<&mut Slab> for Slot {
    fn end(self, slab: &mut Slab) {
        let Slot(n) = self;
        slab.0 += n;
    }
}
fn reserve(slab: &mut Slab) -> Slot { Slot(1) }
```

## Which provider?

A reference copy, a shared reborrow, a move and `with local = original`
preserve the provider. A copy by value into a new binding has a name of its
own, so it counts as another origin, though it can be the same storage. Two fields of the same object can be different
providers.

A maker with one argument of the result's end context ties the result to
that argument. A `using` parameter counts just like a written argument.
An inner `with` selects the argument to a new call. It cannot change the
origin of a value already made.

```rust
let mut outer = Slab(0);
let mut inner = Slab(0);
with current = &mut inner {
    let slot = reserve(&mut outer);
    // slot ends with outer, even if this scope unwinds.
}
```

Several matching inputs are no error. A caller where more than one of them
could end the result has to know which, so name one by sharing its lifetime with the
result, as in `fn open<'a>(a: &'a Device, b: &Device) -> Queue<'a>`.
The declaration has to distinguish the inputs before substitution. Giving
both arguments the same lifetime does not select one. `blaze sig` shows the
provider for a direct contextual result. A value parameter can carry the
same brand, as in `fn close<'a>(q: Queue<'a>, a: &'a Device, b: &Device)`.

## What reaches an end?

Moves and aggregate construction carry origins. The analysis uses the
[obligation paths](linear.zig) for fields and follows call results through
containers and the success path of `?`. A call's unwind edge receives no
result. The work queue revisits loops before selecting the end calls.
Initialization removes ends that no owed value reaches. Each remaining end
goes through the usual move and loan checks, including on unwind.

- With one eligible provider there is nothing to choose, whatever made the
  value. With several, the origin decides. If it is unknown or none of them,
  name it in the signature or end the value explicitly.
- A provider that a call gets together with `&mut value` makes the value too:
  `list.push(x)` can allocate the first block or a larger one. This holds from
  that call on, and also if it panics. Two of them are two origins.
- A value that no call had a provider for has no storage yet, as an empty list.
  Any provider is right for it. It ends with the one that a call would take for
  its `using` parameter where the value was bound: the innermost `with` that
  has an eligible provider, then the `using` clause. A plain `let` never
  counts here. A value that came in as an argument is not of this kind.
- With no eligible provider, a value that goes out of scope is refused. If only
  a panic loses it, it leaks: `fn new() -> Self { Self { list: Vec::new(), n: count() } }`
  has nothing that could end the list when `count` panics.
- In an instance of generic code, `x: T` can hold a lifetime that nobody there
  can write to be the one of `alloc: Alloc<'_>`. Where that cannot be proved,
  `alloc` is no provider for `x`, and the rule above holds: refused where the
  scope ends `x`, a leak where only a panic does. Code that names the type can
  name the lifetime, so there it is refused in both.
- Two names do not prove two providers. `arena.alloc()` called twice gives
  two handles to one arena, and so does a copy or a shared borrow. Only two
  `&mut` borrows of different storage prove it, and only then is a program
  refused: `slot.end(&mut inner)` after `reserve(&mut outer)`, or a call that
  gets `&mut slot` with `&mut inner` (9009), or `outer` gone while the slot is
  still owed (9010).
- When different origins reach one end, finish the values on their
  separate paths before joining. Flow never inserts a runtime selector.

## What generic code does not end

A body is checked once for all its instances, and it does not know that a
type parameter owes an end. So a `T` that such a body drops is dropped, and
its `End` never runs, with a context or without one:

```rust
fn forget<T>(move x: T) {}   // forget(ticket) neither ends nor abandons it
impl<T> End for Vec<T> { .. { let item = unsafe(contract) { take(self.0) }; } .. }
```

Nothing refuses this. Until a bound can say it, a container ends its items
only where their type is written, and by hand: the body of an `end` or an
`abandon` is refused (`GapTeardownPart`) if a value with a context of its own
is still owed where it goes out of scope. The receiver is discharged there
already, and one flag cannot tell the two apart after a join.

## What is not proved

These programs are accepted, and nothing shows that the provider at the end
is the one that made the value. For a provider that is borrowed as `&mut`
only 3, 5, 7 and 8 are left. For a handle that can be copied, as
`Alloc<'_>` is, all of them are.

**This is a hole for the containers in `own::cap`.** They free their block
through the handle that they get, `drop_with` is a safe function, and neither
the container nor the type `Alloc<'_>` says which allocator it was. So each
program below can free a block with an allocator that never gave it out, and
the second leaves a list whose memory is gone. None of them contains `unsafe`.
`BrandedAlloc::scope` closes it: there the allocator and its containers share
a lifetime that no other allocator has. A handle type with such a brand of
its own would close it for `Alloc` too.

```rust
fn make() -> Vec<u64> using alloc: Alloc<'_> { Vec::with_capacity(8) }

// 1. By hand.
fn by_hand(a: Alloc<'_>, b: Alloc<'_>) {
    let v = with alloc = a { make() };
    v.drop_with(b);
}

// 2. The provider is gone, and the value goes to a caller who has another.
fn outlives(memory: Alloc<'_>) -> Vec<u64> {
    let own = Erased::new(memory);
    with alloc = own.handle() { make() }
}

// 3. The signature does not say which. The caller sees two makers.
fn either(scratch: Alloc<'_>) -> Vec<u64> using alloc: Alloc<'_> {
    with alloc = scratch { make() }
}

// 4. The only one that is left at the brace.
fn at_the_brace(own: &Erased<Alloc<'_>>) using alloc: Alloc<'_> {
    let v = with alloc = own.handle() { make() };
}

// 5. Made by one of two, ended by a third.
fn joined(own: &Erased<Alloc<'_>>, other: &Erased<Alloc<'_>>, c: bool) using alloc: Alloc<'_> {
    let v = if c { with alloc = own.handle() { make() } } else { with alloc = other.handle() { make() } };
}

// 6. A larger block from another one.
fn grown(a: Alloc<'_>, b: Alloc<'_>) {
    let mut v = with alloc = a { make() };
    with alloc = b { for i in 0..9 { v.push(i); } }
    v.drop_with(a);
}

// 7. An argument. Only the caller knows.
fn handed_in(move v: Vec<u64>) using alloc: Alloc<'_> {}

// 8. Out of a place that hides it. `put` takes no provider and `&self`, so
//    nothing ties what comes out to what went in. The same holds for a map
//    that grows through `&self`. Such a value looks like one that no
//    call had a provider for, so a `with` can be chosen for it among several.
fn hidden(shelf: &Shelf) using alloc: Alloc<'_> {
    let v = shelf.take();
}
```

A list that ends with a `Bump` or an `Arena` frees nothing. If its block came
from a heap, it leaks. That is no unsoundness.

Tracking origins does not add new forms of implicit drop glue. See the
[limits on composite teardown](/compiler/src/rust/extensions.md#limits-of-linearity-and-teardown)
and the [End design](/compiler/design/end-of-a-value.md).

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
preserve the provider. Copying a provider by value into a new binding
creates another provider. Two fields of the same object can be different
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

With several matching inputs, name one by sharing its lifetime with the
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

- A known origin must still be available. An unrelated provider cannot
  take its place. Keep the provider alive or end the value earlier.
- For an unbranded parameter or a value made without a provider, exactly
  one distinct eligible provider suffices. With several, name the origin
  in the signature or end the value explicitly.
- An explicit `slot.end(&mut inner)` after `reserve(&mut outer)` is a
  wrong-provider error (9009).
- When different origins reach one end, finish the values on their
  separate paths before joining. Flow never inserts a runtime selector.

Tracking origins does not add new forms of implicit drop glue. See the
[limits on composite teardown](/compiler/src/rust/extensions.md#limits-of-linearity-and-teardown)
and the [End design](/compiler/design/end-of-a-value.md).

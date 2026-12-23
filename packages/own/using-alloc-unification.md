# One container per operation

## Today

A growing list exists four times: `alloc::vec::Vec`, `own::Vec<T, A>`, which stores
its allocator, `own::cap::Vec<T>`, which stores none and must be ended by hand, and
`OwnedVec`, which wraps that one to end by itself. String, map, box, `Rc` and `Arc`
repeat the pattern.

## The one that stays

`Vec<T>`: pointer, length, capacity. It stores no allocator. What grows takes the
allocator in scope. What ends takes it too, through `With` of
[`End`](/compiler/design/end-of-a-value.md), so nobody frees by hand and nobody
wraps. A function whose value needs an allocator to end, and has none in scope,
does not compile.

The other three go, with `cap::` in the names and every `Owned...` type. The same
holds for the other containers. Rust code keeps `alloc::vec::Vec`.

Order: `With` in the compiler, then `Vec` and `String`, then the rest, one type per
change over all packages at once.

## What must survive the move

- Keep scratch and returned storage in distinct regions. Require a unique provider
  at growth and teardown, including through trait methods, closures and nested fields.
  Reject use after a region ends. Equal lifetimes alone cannot prove allocator identity.
- Replace pointers retained across growth with checked indices or provide stable storage.
  Preserve maximum lengths and failure behavior. Hash and serialize the logical contents
  independently of capacity, address and counter width.
- Check every exit for leaks. Teardown of arena elements with no destructor should emit
  no instructions. Heap storage must be freed exactly once.
- Move callers together and remove each allocator-specific type after its last use.
  Reject new containers that store an allocator.

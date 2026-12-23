# Redundant bounds

## Today

[Header bounds](bounds.zig) and
[anonymous parameters](generics.zig)
await [verification](/compiler/src/rust/tests/solve.zig).

The proposed `blaze::implied_bound_written` lint should offer to remove a
bound only when the header as written supplies it. An alias can hide a
type that implies the bound. A shorthand such as `A::Out` can itself
need the bound before the header can be lowered. Recheck the edit and
keep the bound if resolution would change or become cyclic.

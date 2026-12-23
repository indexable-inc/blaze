---
status: current
summary: "Why sealing protects a type's invariants even when its fields can be read."
date: 2026-12-23
---
# Why seal a type?

An unsafe read might trust that a buffer's length fits its storage. Anyone can
use the length. Only code that keeps the two in step should set it. Sealing the
type gives the defining module that responsibility without requiring an
accessor for every field.

A shared borrow of a cell, mutex or atomic can change the value. That is why
the [field check](../../../compiler/src/rust/body/sealed.zig) also asks whether
a field can change through a shared reference. A pattern that copies the length
does no harm. Moving out the storage would break the same invariant as assigning
the length.

The [examples across editions](../../../compiler/src/rust/tests/sealed.zig)
cover both directions of the Rust boundary.

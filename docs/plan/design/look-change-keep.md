---
status: current
summary: "Why ownership is visible at calls in blaze-2027 and inferred details must remain inspectable."
date: 2026-12-23
---
# Look, change or keep

## 1. Parameters

In `add(mut cart, move item)`, the caller can see what might change and what
might be gone. Repeating the read-only case would spend tokens on the case
where the caller loses nothing. The [mode](../../../compiler/src/rust/names/modes.zig)
of a parameter must be knowable from its spelling and name resolution.
Using a trait like `Copy` to decide would let a distant impl change the signature.

## 2. Calls

The caller's edition decides how to mark the call. Otherwise a reader would
have to open the callee's manifest to understand an argument.

## 3. Patterns

Keep the same distinction when taking a value apart. Reading a field through
a pattern should cost no more ownership than reading it directly.

## 4. Lifetimes

A result may borrow from a field longer than the receiver itself is borrowed.
That is why a caller needs to distinguish `from self.text` from `from self`.

## 5. Shorter forms

A literal can use the expected type because the caller can inspect that type.
A conversion applied to arbitrary variables would hide work at every use.

## 6. Effects

A written row makes a promise that survives an edit. Inference lets a caller
ask what the body actually does without repeating that list at each level.

## 7. `blaze sig`

Leaving out a lifetime or a bound is worthwhile only if the reader can still
[inspect the full signature](../../../compiler/src/cli/sig_print.zig).
The Rust form also lets a caller in a frozen edition see the same interface.

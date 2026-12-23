---
status: plan
summary: "Which traits follow from fields in Blaze 2027, how to withhold one and what blaze sig reports."
date: 2026-12-23
phase: partial
built: [compiler/src/rust/names/attrs.zig, compiler/src/cli/sig_facts.zig]
---
# Traits given by fields

Rust asks the author to promise a trait to downstream crates. In
[Blaze 2027](edition.md) we can change a type and its users together. A field
edit can remove a trait. The compiler should then point out every use that
depended on it.

## Today

Automatic impls are pending. Keep written impls and derives. The native
[attribute reader](../../../compiler/src/rust/names/attrs.zig) records
`#[blaze::no(Debug)]` on a struct or enum. Repeat the attribute for a second
trait. A misspelling, duplicate or unsupported trait is an error.

[Signature inspection](../../../compiler/src/cli/sig_facts.zig) asks the solver
about the five traits under the declaration's own bounds. For a type with a
written Clone impl and a Debug opt-out, the expected extra line of
`blaze sig Secret` is

    traits Clone, no(Debug)

The JSON field `traits` holds the text after the label, or null when the line
is absent. A question mark means the proof was inconclusive or still owes a
lifetime check. An omitted trait can still hold for a particular instantiation.
A written Debug impl and `no(Debug)` can appear together. The mark only
withholds the automatic impl. It cannot redact an existing formatter.
These changes have syntax checks only.

## Rule

Ask only when a use needs Clone, Debug, PartialEq with itself, Eq or Hash.
Use the edition of the type's crate. For a struct, check every field. For an
enum, check the fields of every variant. Use the same methods and marker impls
as the built-in derive. Eq also needs PartialEq. Leave Copy to the author
because it changes moves. Leave Ord, PartialOrd and Default to the author
because field order and an empty value are choices.

Never give any of the five to a union, a type with its own Drop impl, a
linear or must_handle type, or one with a raw pointer, function pointer or
UnsafeCell field. Check resolved types after substitution. An explicit impl
or derive still works under its ordinary rules.

Prove the field obligation at each use. A pair storing two values of T needs
T to clone, while one storing two Rc<T> values needs only Rc<T> to clone.
Likewise PhantomData<T> must not introduce a bound on T. Check recursive
Box edges coinductively. Repeating the same instantiated goal can close a
structural cycle only if all other fields pass. A growing type or exhausted
search is inconclusive.

## Selection and code generation

First search written impls, including derives and applicable blankets. A
blanket for another trait can itself require a given Debug impl. If a written
candidate might apply after inference, defer the choice. Generating a competing
impl could change which method runs. Never use the structural cycle rule to
prove a written impl from itself.

[Derive expansion](../../../compiler/src/rust/names/builtin/derive.zig) runs
during name collection, before the solver knows the field types.
[Method selection](../../../compiler/src/rust/types/select.zig) needs an
implementing item even after a bound succeeds. The missing step is to let
both operations request the same generated impl after field checking.
Reuse the derive bodies with field obligations in place of parameter bounds.
Emit only requested methods. An unused type should incur no field walk.

## Acceptance cases still pending

- Compare a given type with its derived counterpart for clone, debug text,
  equality and the bytes sent to a hasher. Include a data variant and a map
  lookup by an equal key. Check a custom formatter and a blanket that wins.
- Change a field from a cloneable value to File. Recheck the enclosing type
  and start the error at the field. Show each step, for example
  `Queue` → `job: Job` → `file: File`, with the message
  “`Job` cannot be cloned: its field `file: File` cannot”.
- A field of type f64 permits PartialEq. Point to that field for both Eq and
  Hash failures. Exercise every exclusion, a Rust 2021 dependency, the generic
  and recursive cases above, and a bad sibling after a recursive field.

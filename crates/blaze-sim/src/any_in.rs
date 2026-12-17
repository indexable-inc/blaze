//! A draw IN AN ALLOCATOR the caller hands (D109's drawn parameters): [`AnyIn<A>`].
//!
//! [`Any`] draws a type by its own rule with no allocator, so its lists and texts are the
//! global heap's (`Vec<T>`, `String`). A value a program of the blaze edition takes is made
//! in an allocator it was handed (`Vec<u32, &Frame>`, bstd's `String<&Frame>`): `AnyIn<A>`
//! draws it there, `alloc` passed in by the caller, nothing ambient (rule 75). bstd's
//! `#[bstd::test]` draws each drawn parameter with it, in the start's frame.
//!
//! Every draw here is built from the tape's public draws and `Any`'s, so a value drawn with
//! `AnyIn` and the same type drawn with `Any` take the SAME choices: a list's length and spans
//! are `Tape::vec`'s (its own list holds `()`, which allocates nothing, and the elements are
//! pushed into the caller's list as they are drawn, as `Tape::text` does), so it shrinks and
//! replays as `Any`'s does, with `edge-first`'s list shapes too.
//!
//! Not a blanket over `Any`: `Vec<T, Global>` is `Any` (draw.rs), so `impl<T: Any, A> AnyIn<A>
//! for T` would overlap `impl AnyIn<A> for Vec<T, A>` at `A = Global`. The leaf types are
//! listed explicitly. Allocator-free types can delegate to `<Self as crate::Any>::any(tape, label)`.

use core::alloc::Allocator;

use crate::tape::Tape;

/// The most elements of a list, and characters of a text, drawn here: `Any`'s bound
/// (draw.rs `ANY_LONGEST`), so both draw the same lengths.
pub const LONGEST: usize = 16;

/// A type drawn in the allocator `A`, which the caller hands: calm is its simplest value.
#[diagnostic::on_unimplemented(
    message = "`{Self}` cannot be drawn in the allocator `{A}`: it is not `blaze_sim::AnyIn<{A}>`",
    note = "implement `AnyIn<A>` using `<Self as blaze_sim::Any>::any(tape, label)` for allocator-free types or draw each field with `AnyIn::any_in(tape, label, alloc.clone())`"
)]
pub trait AnyIn<A: Allocator>: Sized {
    fn any_in(tape: &Tape, label: &'static str, alloc: A) -> Self;
}

impl<A: Allocator> AnyIn<A> for bool {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

impl<A: Allocator> AnyIn<A> for char {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

impl<A: Allocator> AnyIn<A> for u8 {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

impl<A: Allocator> AnyIn<A> for u16 {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

impl<A: Allocator> AnyIn<A> for u32 {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

impl<A: Allocator> AnyIn<A> for u64 {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

impl<A: Allocator> AnyIn<A> for usize {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

impl<A: Allocator> AnyIn<A> for u128 {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

impl<A: Allocator> AnyIn<A> for i8 {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

impl<A: Allocator> AnyIn<A> for i16 {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

impl<A: Allocator> AnyIn<A> for i32 {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

impl<A: Allocator> AnyIn<A> for i64 {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

impl<A: Allocator> AnyIn<A> for isize {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

impl<A: Allocator> AnyIn<A> for i128 {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

impl<A: Allocator> AnyIn<A> for f32 {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

impl<A: Allocator> AnyIn<A> for f64 {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

impl<A: Allocator> AnyIn<A> for () {
    fn any_in(tape: &Tape, label: &'static str, _alloc: A) -> Self {
        <Self as crate::Any>::any(tape, label)
    }
}

/// Tuples: each element in order, each handed its own copy of the allocator.
impl<Al: Allocator + Clone, A: AnyIn<Al>> AnyIn<Al> for (A,) {
    fn any_in(tape: &Tape, label: &'static str, alloc: Al) -> Self {
        (
            A::any_in(tape, label, alloc.clone()),
        )
    }
}

impl<Al: Allocator + Clone, A: AnyIn<Al>, B: AnyIn<Al>> AnyIn<Al> for (A, B) {
    fn any_in(tape: &Tape, label: &'static str, alloc: Al) -> Self {
        (
            A::any_in(tape, label, alloc.clone()),
            B::any_in(tape, label, alloc.clone()),
        )
    }
}

impl<Al: Allocator + Clone, A: AnyIn<Al>, B: AnyIn<Al>, C: AnyIn<Al>> AnyIn<Al> for (A, B, C) {
    fn any_in(tape: &Tape, label: &'static str, alloc: Al) -> Self {
        (
            A::any_in(tape, label, alloc.clone()),
            B::any_in(tape, label, alloc.clone()),
            C::any_in(tape, label, alloc.clone()),
        )
    }
}

impl<Al: Allocator + Clone, A: AnyIn<Al>, B: AnyIn<Al>, C: AnyIn<Al>, D: AnyIn<Al>> AnyIn<Al> for (A, B, C, D) {
    fn any_in(tape: &Tape, label: &'static str, alloc: Al) -> Self {
        (
            A::any_in(tape, label, alloc.clone()),
            B::any_in(tape, label, alloc.clone()),
            C::any_in(tape, label, alloc.clone()),
            D::any_in(tape, label, alloc.clone()),
        )
    }
}

impl<Al: Allocator + Clone, A: AnyIn<Al>, B: AnyIn<Al>, C: AnyIn<Al>, D: AnyIn<Al>, E: AnyIn<Al>> AnyIn<Al> for (A, B, C, D, E) {
    fn any_in(tape: &Tape, label: &'static str, alloc: Al) -> Self {
        (
            A::any_in(tape, label, alloc.clone()),
            B::any_in(tape, label, alloc.clone()),
            C::any_in(tape, label, alloc.clone()),
            D::any_in(tape, label, alloc.clone()),
            E::any_in(tape, label, alloc.clone()),
        )
    }
}

impl<Al: Allocator + Clone, A: AnyIn<Al>, B: AnyIn<Al>, C: AnyIn<Al>, D: AnyIn<Al>, E: AnyIn<Al>, F: AnyIn<Al>> AnyIn<Al> for (A, B, C, D, E, F) {
    fn any_in(tape: &Tape, label: &'static str, alloc: Al) -> Self {
        (
            A::any_in(tape, label, alloc.clone()),
            B::any_in(tape, label, alloc.clone()),
            C::any_in(tape, label, alloc.clone()),
            D::any_in(tape, label, alloc.clone()),
            E::any_in(tape, label, alloc.clone()),
            F::any_in(tape, label, alloc.clone()),
        )
    }
}

impl<A: Allocator + Clone, T: AnyIn<A>, const N: usize> AnyIn<A> for [T; N] {
    fn any_in(tape: &Tape, label: &'static str, alloc: A) -> [T; N] {
        tape.array(label, |tape| T::any_in(tape, label, alloc.clone()))
    }
}

impl<A: Allocator + Clone, T: AnyIn<A>> AnyIn<A> for Option<T> {
    fn any_in(tape: &Tape, label: &'static str, alloc: A) -> Option<T> {
        tape.option(label, |tape| T::any_in(tape, label, alloc))
    }
}

/// Up to [`LONGEST`] elements, the list `Tape::vec` decides.
impl<A: Allocator + Clone, T: AnyIn<A>> AnyIn<A> for Vec<T, A> {
    fn any_in(tape: &Tape, label: &'static str, alloc: A) -> Vec<T, A> {
        let mut out = Vec::new_in(alloc.clone());
        // `Tape::vec`'s own list holds `()`: it decides the length and the spans, and
        // allocates nothing.
        let _shape: Vec<()> = tape.vec(0..=LONGEST, label, |tape| out.push(T::any_in(tape, label, alloc.clone())));
        out
    }
}

/// Up to [`LONGEST`] elements, as the list above.
impl<A: Allocator + Clone, T: AnyIn<A>> AnyIn<A> for blaze_own::Vec<T, A> {
    fn any_in(tape: &Tape, label: &'static str, alloc: A) -> blaze_own::Vec<T, A> {
        let mut out = blaze_own::Vec::with_capacity_in(0, alloc.clone());
        let _shape: Vec<()> = tape.vec(0..=LONGEST, label, |tape| out.push(T::any_in(tape, label, alloc.clone())));
        out
    }
}

/// Up to [`LONGEST`] characters, with the same shapes and spans as `Tape::text`.
impl<A: Allocator> AnyIn<A> for blaze_own::String<A> {
    fn any_in(tape: &Tape, label: &'static str, alloc: A) -> blaze_own::String<A> {
        let mut out = blaze_own::String::new_in(alloc);
        tape.text_into(0..=LONGEST, label, &mut out);
        out
    }
}

impl<A: Allocator + Clone, T: AnyIn<A>> AnyIn<A> for Box<T, A> {
    fn any_in(tape: &Tape, label: &'static str, alloc: A) -> Box<T, A> {
        Box::new_in(T::any_in(tape, label, alloc.clone()), alloc)
    }
}

#[cfg(test)]
mod tests;

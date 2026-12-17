//! The soft-float routines a tier's code may call (port27/tempo-run/INTRINSICS.md 3.5, P5b), as
//! part of the seam's input: where each one is among the caller's function references. Moved
//! whole from crates/blaze-emit/src/routines.rs, which re-exports it (rule 30: one home), so
//! that every tier is handed the routines the same way, through [`crate::Names::routines`]
//! (D197 root 6, piece (a)).
//!
//! WHICH routines a function calls is an output of emitting it: only blaze-lir's legalize maps
//! an `f128` (or `f16`) operation to its compiler_builtins routine, and a tier runs legalize. So
//! the caller hands ONE table covering every routine its program's compiler_builtins exports
//! (blaze-ladder front2/builtins_shim.rs); a tier adds a reference row for each bound routine to
//! its copy of the function and legalizes; a routine the function calls is then a function
//! target of the record like any callee. A caller with no table answers
//! [`RoutinePlaces::NONE`]: an `f128` operation is then refused by name.

use blaze_lir::legalize::SoftFloat;

/// How many routines there are: [`SoftFloat::ALL`]'s length.
const COUNT: usize = SoftFloat::ALL.len();

/// No place: the routine is not bound.
const UNBOUND: u32 = u32::MAX;

/// The routine's index in [`SoftFloat::ALL`].
const fn routine_index(r: SoftFloat) -> usize {
    match r {
        SoftFloat::AddTf3 => 0,
        SoftFloat::SubTf3 => 1,
        SoftFloat::MulTf3 => 2,
        SoftFloat::DivTf3 => 3,
        SoftFloat::ExtendHfTf2 => 4,
        SoftFloat::TruncTfHf2 => 5,
        SoftFloat::ExtendSfTf2 => 6,
        SoftFloat::ExtendDfTf2 => 7,
        SoftFloat::TruncTfSf2 => 8,
        SoftFloat::TruncTfDf2 => 9,
        SoftFloat::FixTfDi => 10,
        SoftFloat::FixTfTi => 11,
        SoftFloat::FixUnsTfDi => 12,
        SoftFloat::FixUnsTfTi => 13,
        SoftFloat::FloatDiTf => 14,
        SoftFloat::FloatTiTf => 15,
        SoftFloat::FloatUnDiTf => 16,
        SoftFloat::FloatUnTiTf => 17,
        SoftFloat::EqTf2 => 18,
        SoftFloat::LtTf2 => 19,
        SoftFloat::LeTf2 => 20,
        SoftFloat::GtTf2 => 21,
        SoftFloat::GeTf2 => 22,
        SoftFloat::UnordTf2 => 23,
        SoftFloat::FmodF128 => 24,
    }
}

// Verify both the order and bounds of the indices used by bind and place at compile time.
const _: () = {
    assert!(COUNT == 25);
    let mut remaining: &[SoftFloat] = &SoftFloat::ALL;
    while let [routine, tail @ ..] = remaining {
        assert!(routine_index(*routine) == COUNT - remaining.len());
        remaining = tail;
    }
};

/// Where each [`SoftFloat`] routine is among the caller's function references (the place an
/// `Outside::Func(place)` names through the caller's [`crate::Names`]); an unbound routine has
/// none. Indexed in the order of [`SoftFloat::ALL`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RoutinePlaces {
    places: [u32; COUNT],
}

impl RoutinePlaces {
    /// No routine bound: every `f128` operation is refused by name.
    pub const NONE: RoutinePlaces = RoutinePlaces { places: [UNBOUND; COUNT] };

    /// Routine `r` is function reference `place` of the caller's names. `place` is not
    /// `u32::MAX` (no names table has that many references).
    pub fn bind(&mut self, r: SoftFloat, place: u32) {
        self.places[routine_index(r)] = place;
    }

    /// Where routine `r` is, if bound.
    pub fn place(&self, r: SoftFloat) -> Option<u32> {
        match self.places[routine_index(r)] {
            UNBOUND => None,
            place => Some(place),
        }
    }
}

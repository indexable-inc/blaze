//! Zero-dependency planted-bug seam (D165, rule 78).
//!
//! Shipped code instantiates the seam with [`NoPlant`] so every `has(...)` check compiles away to
//! `false`. Negative controls pass a [`Plants`] enum value directly (or wrapped in [`Plant`]).

/// Marker trait for a component's planted-bug enum.
pub trait Plants: Copy + Eq + 'static {}

/// Seam through which shipped code queries whether a specific planted bug is active.
pub trait Planted<P: Copy + Eq>: Copy {
    /// Returns `true` when `plant` is active.
    fn has(self, plant: P) -> bool;
}

impl<P: Plants> Planted<P> for P {
    #[inline]
    fn has(self, plant: P) -> bool {
        self == plant
    }
}

/// Shipped instantiation of a [`Planted`] seam: every [`Planted::has`] query is `false`.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct NoPlant;

impl<P: Copy + Eq> Planted<P> for NoPlant {
    #[inline]
    fn has(self, _plant: P) -> bool {
        false
    }
}

/// Explicit wrapper activating a single planted bug `P` in tests.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Plant<P>(pub P);

impl<P: Copy + Eq> Planted<P> for Plant<P> {
    #[inline]
    fn has(self, plant: P) -> bool {
        self.0 == plant
    }
}

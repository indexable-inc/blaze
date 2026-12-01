//! The plant seam (D165, rule 78: a strategy is a type parameter at one seam): how shipped code
//! takes a planted bug as a parameter, so a control can plant it and the shipped build compiles
//! every plant check to `false`. Never a thread-local switch, never `#[cfg(test)]` in the body.
//!
//! Shipped code instantiates the seam with [`NoPlant`] so every [`Planted::has`] check compiles
//! away to `false`. Negative controls pass a [`Plants`] enum value directly (or wrapped in
//! [`Plant`]).

/// An enum of a component's planted bugs: its values are the plants a control passes through a
/// [`Planted`] seam, `None` among them for the code as it is.
pub trait Plants: Copy + Eq + 'static {}

/// The seam a component's code takes its plant through: `has(plant)` is whether the bug `plant`
/// is planted. Implemented for every [`Plants`] enum (a value plants itself), [`NoPlant`], and
/// [`Plant<P>`].
pub trait Planted<P: Copy + Eq>: Copy {
    /// Whether the bug `plant` is planted.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn has(self, plant: P) -> bool;
}

impl<P: Plants> Planted<P> for P {
    #[inline]
    #[blaze::pure(trusted = "Plants impls are plain Copy + Eq unit enums")]
    #[blaze::nopanic(trusted = "Plants impls are plain Copy + Eq unit enums")]
    #[blaze::noalloc(trusted = "Plants impls are plain Copy + Eq unit enums")]
    #[blaze::nonblocking(trusted = "Plants impls are plain Copy + Eq unit enums")]
    fn has(self, plant: P) -> bool {
        self == plant
    }
}

/// No plant: the shipped instantiation of a [`Planted`] seam. Every `has` is `false`. It is not
/// a [`Plants`] enum (and no other crate may make it one), so the two impls never overlap.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct NoPlant;

impl<P: Copy + Eq> Planted<P> for NoPlant {
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn has(self, _plant: P) -> bool {
        false
    }
}

/// Explicit wrapper activating a single planted bug `P` in tests.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Plant<P>(pub P);

impl<P: Copy + Eq> Planted<P> for Plant<P> {
    #[inline]
    #[blaze::pure(trusted = "Plant wraps a plain Copy + Eq unit enum")]
    #[blaze::nopanic(trusted = "Plant wraps a plain Copy + Eq unit enum")]
    #[blaze::noalloc(trusted = "Plant wraps a plain Copy + Eq unit enum")]
    #[blaze::nonblocking(trusted = "Plant wraps a plain Copy + Eq unit enum")]
    fn has(self, plant: P) -> bool {
        self.0 == plant
    }
}

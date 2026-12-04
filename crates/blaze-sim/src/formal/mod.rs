//! Formal concurrency, linearizability, liveness, and quorum/FLP verification engines.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` verification cores with
//! **zero stored allocators** (`UnmanagedVec` + `BrandedAlloc` + `DropWith`), **zero `core::fmt`**,
//! **zero integer `as` casts**, and **zero recursion** (all explorers run on explicit bounded
//! iterative stacks):
//!
//! - [`dpor`]: Optimal Source-DPOR dynamic partial-order reduction explorer over concurrent
//!   transitions tagged with `(ThreadId, Access)` (Abdulla et al., POPL 2014).
//! - [`linearizability`]: Bounded-backtrack Wing-Gong linearizability oracle over concurrent
//!   `Invoke`/`Return` histories against any [`linearizability::SequentialSpec`], returning either
//!   a [`linearizability::LinearizableProof`] or a minimal
//!   [`linearizability::NonLinearizableWitness`].
//! - [`buchi`]: Generalized and standard Büchi liveness automata with iterative
//!   Courcoubetis-Vardi-Wolper nested-DFS lasso cycle detection (`prefix + repeating_cycle`).
//! - [`quorum`]: Strict & Byzantine `f`-fault quorum intersection proofs plus typed FLP
//!   safety/liveness partitioning (zero timing assumptions for safety; explicit partial-synchrony
//!   GST or randomization escape for liveness).

#![blaze::sans_io]

pub mod buchi;
pub mod dpor;
pub mod linearizability;
pub mod quorum;

#[cfg(test)]
mod tests;

/// Deterministic thread/actor identifier shared across formal concurrency verifiers.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct ThreadId(pub u16);

impl ThreadId {
    /// Zero-based index of this thread as `usize`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub fn index(self) -> usize {
        usize::from(self.0)
    }
}

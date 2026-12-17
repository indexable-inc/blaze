//! The result of resolving a module.

use blaze_surface::ScopeBuilder;

use crate::guarded::Guarded;

/// A module's finished scope.
#[derive(Debug)]
pub struct Resolved<'a, N> {
    pub scope: Guarded<'a, ScopeBuilder<'a, N>>,
}

impl<N: PartialEq> PartialEq for Resolved<'_, N> {
    fn eq(&self, other: &Self) -> bool {
        self.scope.0 == other.scope.0
    }
}

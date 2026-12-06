//! The result of resolving a module.

use blaze_surface::ScopeBuilder;

/// A module's finished scope.
#[derive(Clone, Debug)]
pub struct Resolved<'a, N> {
    pub scope: ScopeBuilder<'a, N>,
}

impl<N: PartialEq> PartialEq for Resolved<'_, N> {
    fn eq(&self, other: &Self) -> bool {
        self.scope == other.scope
    }
}

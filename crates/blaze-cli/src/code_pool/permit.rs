//! Sealed capability wrapper gating [`blaze_ladder::run::make_one::Maker`] construction to
//! `crate::code_pool` alone (Rules 30, 73, 74).
//!
//! Only code inside `crate::code_pool` can construct a [`PoolGrant<G>`] via [`PoolGrant::wrap`].
//! Once direct `impl Grant for Runnable` and `impl Grant for SelfCompileGrant` are removed in
//! Batch 2, constructing `Maker::of_start` or `Maker::of_roots` anywhere outside
//! `crate::code_pool` becomes a hard compile error.

use blaze_ladder::body_ids::Grant;

/// Sealed [`Grant`] witness constructed exclusively inside `crate::code_pool`.
///
/// Wraps a caller-supplied gate proof `G` (such as [`crate::run_ids::Runnable`] or a
/// self-compilation grant) without forging or inspecting it, ensuring every production
/// [`blaze_ladder::run::make_one::Maker`] goes through the one canonical `code_pool` home.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct PoolGrant<G>(G);

impl<G> PoolGrant<G> {
    /// Seals a caller-supplied gate proof `proof` for use inside `crate::code_pool`.
    #[inline]
    pub(in crate::code_pool) const fn wrap(proof: G) -> Self {
        Self(proof)
    }

    /// Test-only helper for unit tests constructing mock `Make` implementations directly.
    #[cfg(test)]
    #[inline]
    pub(crate) const fn for_tests(proof: G) -> Self {
        Self(proof)
    }

    /// Borrows the underlying gate proof inside `crate::code_pool`.
    #[inline]
    #[allow(dead_code, reason = "accessor available to code_pool internals and diagnostics")]
    pub(in crate::code_pool) const fn inner(&self) -> &G {
        &self.0
    }

    /// Unwraps the underlying gate proof inside `crate::code_pool`.
    #[inline]
    #[allow(dead_code, reason = "unwrapper available to code_pool internals")]
    pub(in crate::code_pool) fn into_inner(self) -> G {
        self.0
    }
}

impl<G> Grant for PoolGrant<G> {}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct DummyProof(u32);

    fn assert_grant<T: Grant>(_: &T) {}
    fn assert_send_sync<T: Send + Sync>() {}

    #[test]
    fn pool_grant_wraps_and_implements_grant() {
        assert_send_sync::<PoolGrant<DummyProof>>();
        let wrapped = PoolGrant::wrap(DummyProof(42));
        assert_grant(&wrapped);
        assert_eq!(*wrapped.inner(), DummyProof(42));
        assert_eq!(wrapped.into_inner(), DummyProof(42));
    }
}

//! Explicit capability bundles with type-directed access and no thread-local state.

#![forbid(unsafe_code)]

/// Compile-time slot witness: context capability lives in [`CxBundle::first`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Slot0;

/// Compile-time slot witness: context capability lives in [`CxBundle::second`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Slot1;

/// Compile-time slot witness: context capability lives in [`CxBundle::third`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Slot2;

/// Compile-time slot witness: context capability lives in [`CxBundle::fourth`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Slot3;

/// Zero-sized marker for an unused second slot in [`CxBundle`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Empty1;

/// Zero-sized marker for an unused third slot in [`CxBundle`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Empty2;

/// Zero-sized marker for an unused fourth slot in [`CxBundle`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Empty3;

/// Zero-TLS lexical context capability projection: extracts `&T` from an explicit context bundle.
///
/// The defaulted slot witness `S = Slot0` allows concrete single-capability callers to write
/// `C: HasContext<T>` while multi-capability [`CxBundle`] callers infer `S` automatically in any
/// order — and fail at compile time with an ambiguity error if the same type appears twice.
pub trait HasContext<T: ?Sized, S = Slot0> {
    /// Borrows context capability `T` from this explicit bundle.
    fn get_context(&self) -> &T;
}

/// Exclusive mutable lexical context projection: extracts `&mut T` from an explicit context bundle.
pub trait HasContextMut<T: ?Sized, S = Slot0>: HasContext<T, S> {
    /// Mutably borrows context capability `T` from this explicit bundle.
    fn get_context_mut(&mut self) -> &mut T;
}

impl<C: HasContext<T, S> + ?Sized, T: ?Sized, S> HasContext<T, S> for &C {
    #[inline(always)]
    fn get_context(&self) -> &T {
        (**self).get_context()
    }
}

impl<C: HasContext<T, S> + ?Sized, T: ?Sized, S> HasContext<T, S> for &mut C {
    #[inline(always)]
    fn get_context(&self) -> &T {
        (**self).get_context()
    }
}

impl<C: HasContextMut<T, S> + ?Sized, T: ?Sized, S> HasContextMut<T, S> for &mut C {
    #[inline(always)]
    fn get_context_mut(&mut self) -> &mut T {
        (**self).get_context_mut()
    }
}

/// Stack-allocated bundle of 1 to 4 explicit lexical context capabilities passed as a single
/// `&CxBundle<...>` register parameter (zero TLS, zero heap allocation).
///
/// Unused trailing slots are distinct zero-sized markers ([`Empty1`], [`Empty2`], [`Empty3`])
/// contributing zero bytes to size and zero risk of slot ambiguity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CxBundle<A, B = Empty1, C = Empty2, D = Empty3> {
    pub first: A,
    pub second: B,
    pub third: C,
    pub fourth: D,
}

impl<A> CxBundle<A, Empty1, Empty2, Empty3> {
    /// Bundles one context capability.
    #[inline(always)]
    pub const fn new(first: A) -> Self {
        Self { first, second: Empty1, third: Empty2, fourth: Empty3 }
    }
}

impl<A, B> CxBundle<A, B, Empty2, Empty3> {
    /// Bundles two context capabilities.
    #[inline(always)]
    pub const fn pair(first: A, second: B) -> Self {
        Self { first, second, third: Empty2, fourth: Empty3 }
    }
}

impl<A, B, C> CxBundle<A, B, C, Empty3> {
    /// Bundles three context capabilities (e.g., `CxBundle::triple(&cx, alloc, &clock)`).
    #[inline(always)]
    pub const fn triple(first: A, second: B, third: C) -> Self {
        Self { first, second, third, fourth: Empty3 }
    }
}

impl<A, B, C, D> CxBundle<A, B, C, D> {
    /// Type-directed read of capability `T` in any slot order.
    #[inline(always)]
    pub fn get<T: ?Sized, S>(&self) -> &T
    where
        Self: HasContext<T, S>,
    {
        self.get_context()
    }

    /// Type-directed exclusive mutable borrow of capability `T` in any slot order.
    #[inline(always)]
    pub fn get_mut<T: ?Sized, S>(&mut self) -> &mut T
    where
        Self: HasContextMut<T, S>,
    {
        self.get_context_mut()
    }

    /// Simultaneously borrows all four slots disjointly as mutable references.
    #[inline(always)]
    pub fn split_mut(&mut self) -> (&mut A, &mut B, &mut C, &mut D) {
        (&mut self.first, &mut self.second, &mut self.third, &mut self.fourth)
    }
}

macro_rules! bundle_slot {
    ($slot:ident, $ty:ident, $field:ident) => {
        impl<A, B, C, D> HasContext<$ty, $slot> for CxBundle<A, B, C, D> {
            #[inline(always)]
            fn get_context(&self) -> &$ty {
                &self.$field
            }
        }

        impl<A, B, C, D> HasContextMut<$ty, $slot> for CxBundle<A, B, C, D> {
            #[inline(always)]
            fn get_context_mut(&mut self) -> &mut $ty {
                &mut self.$field
            }
        }
    };
}

bundle_slot!(Slot0, A, first);
bundle_slot!(Slot1, B, second);
bundle_slot!(Slot2, C, third);
bundle_slot!(Slot3, D, fourth);

#[cfg(test)]
mod tests {
    use super::{CxBundle, HasContext, HasContextMut};

    #[derive(Debug, PartialEq, Eq)]
    struct TaskCx {
        request_id: u32,
    }

    #[derive(Debug, PartialEq, Eq)]
    struct Metrics {
        calls: u32,
    }

    #[test]
    fn mutable_context_projection() {
        let cx = TaskCx { request_id: 3 };
        // Mutable context projection through `HasContextMut` & `CxBundle::split_mut`.
        let mut bundle = CxBundle::pair(&cx, Metrics { calls: 0 });
        assert_eq!(bundle.get::<&TaskCx, _>().request_id, 3);
        bundle.get_mut::<Metrics, _>().calls += 1;
        let (c_ref, m_ref, _, _) = bundle.split_mut();
        assert_eq!(c_ref.request_id, 3);
        m_ref.calls += 4;
        assert_eq!(HasContext::<Metrics, _>::get_context(&bundle).calls, 5);
        HasContextMut::<Metrics, _>::get_context_mut(&mut bundle).calls += 2;
        assert_eq!(bundle.second.calls, 7);
    }
}

//! Zero-cost SPMD uniformity wrappers ([`Uniform`], [`SubgroupUniform`], [`Varying`]) matching
//! `blaze-typeck::rules::uniformity`'s 3-level join-semilattice (`Uniform < SubgroupUniform <
//! Varying`) and lang items (`blaze_gpu_uniform`, `blaze_gpu_subgroup_uniform`,
//! `blaze_gpu_varying`).
//!
//! - All three wrappers are `#[repr(transparent)]` with zero runtime size or ABI overhead.
//! - Implicit/explicit conversions are strictly **one-way widening** (`Uniform -> SubgroupUniform
//!   -> Varying`); unchecked narrowing is impossible by construction.
//! - Re-uniformization from [`Varying`] to [`SubgroupUniform`] goes exclusively through explicit
//!   subgroup collectives ([`Varying::subgroup_broadcast_first`], [`Varying::subgroup_reduce`]).
//!
//! Strictly `#![no_std]`, zero heap allocations, and zero `unsafe`.

#![forbid(unsafe_code)]

use crate::worklist::Monoid;

/// Value guaranteed identical across every invocation in the workgroup (`Uniform` bottom of the
/// SPMD uniformity lattice).
#[repr(transparent)]
#[cfg_attr(blaze, lang = "blaze_gpu_uniform")]
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Uniform<T>(T);

/// Value guaranteed identical across every active lane in a subgroup / warp / SIMD-group
/// (`SubgroupUniform` middle level of the SPMD uniformity lattice).
#[repr(transparent)]
#[cfg_attr(blaze, lang = "blaze_gpu_subgroup_uniform")]
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SubgroupUniform<T>(T);

/// Per-invocation / per-lane value that may differ across threads (`Varying` top of the SPMD
/// uniformity lattice).
#[repr(transparent)]
#[cfg_attr(blaze, lang = "blaze_gpu_varying")]
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Varying<T>(T);

impl<T> Uniform<T> {
    /// Lifts a workgroup-uniform constant or dispatch-uniform value into [`Uniform<T>`].
    #[inline]
    pub const fn new(value: T) -> Self {
        Self(value)
    }

    /// Crate-internal constructor for kernel ABI built-ins (`Thread::workgroup_id_uniform`).
    #[inline]
    pub(crate) const fn from_raw(value: T) -> Self {
        Self(value)
    }

    /// Borrows the inner value.
    #[inline]
    pub const fn get(&self) -> &T {
        &self.0
    }

    /// Unwraps the inner value.
    #[inline]
    pub fn into_inner(self) -> T {
        self.0
    }

    /// Soundly widens `Uniform<T>` to [`SubgroupUniform<T>`].
    #[inline]
    pub fn widen_subgroup(self) -> SubgroupUniform<T> {
        SubgroupUniform(self.0)
    }

    /// Soundly widens `Uniform<T>` to [`Varying<T>`].
    #[inline]
    pub fn widen_varying(self) -> Varying<T> {
        Varying(self.0)
    }

    /// Applies a pure transform preserving workgroup uniformity.
    #[inline]
    pub fn map<U, F>(self, f: F) -> Uniform<U>
    where
        F: FnOnce(T) -> U,
    {
        Uniform(f(self.0))
    }

    /// Combines two workgroup-uniform values into a uniform pair.
    #[inline]
    pub fn zip<U>(self, other: Uniform<U>) -> Uniform<(T, U)> {
        Uniform((self.0, other.0))
    }
}

impl Uniform<()> {
    /// Executes a workgroup-convergent memory and execution barrier (`threadgroup_barrier` /
    /// `workgroupBarrier`), requiring workgroup-uniform control flow.
    #[inline]
    pub fn workgroup_barrier() {
        crate::compute::workgroup_barrier();
    }
}

impl<T> SubgroupUniform<T> {
    /// Crate-internal constructor for kernel ABI built-ins (`Thread::subgroup_id_uniform`).
    #[inline]
    pub(crate) const fn from_raw(value: T) -> Self {
        Self(value)
    }

    /// Borrows the inner value.
    #[inline]
    pub const fn get(&self) -> &T {
        &self.0
    }

    /// Unwraps the inner value.
    #[inline]
    pub fn into_inner(self) -> T {
        self.0
    }

    /// Soundly widens `SubgroupUniform<T>` to [`Varying<T>`].
    #[inline]
    pub fn widen_varying(self) -> Varying<T> {
        Varying(self.0)
    }

    /// Applies a pure transform preserving subgroup uniformity.
    #[inline]
    pub fn map<U, F>(self, f: F) -> SubgroupUniform<U>
    where
        F: FnOnce(T) -> U,
    {
        SubgroupUniform(f(self.0))
    }

    /// Combines two subgroup-uniform values into a subgroup-uniform pair.
    #[inline]
    pub fn zip<U>(self, other: SubgroupUniform<U>) -> SubgroupUniform<(T, U)> {
        SubgroupUniform((self.0, other.0))
    }
}

impl<T> Varying<T> {
    /// Wraps any per-lane value as [`Varying<T>`] (always sound: top of the uniformity lattice).
    #[inline]
    pub const fn new(value: T) -> Self {
        Self(value)
    }

    /// Crate-internal constructor for kernel ABI built-ins (`Thread::global_varying`,
    /// `Thread::local_varying`).
    #[inline]
    pub(crate) const fn from_raw(value: T) -> Self {
        Self(value)
    }

    /// Borrows the inner value.
    #[inline]
    pub const fn get(&self) -> &T {
        &self.0
    }

    /// Unwraps the inner value.
    #[inline]
    pub fn into_inner(self) -> T {
        self.0
    }

    /// Applies a per-lane transform preserving [`Varying`] classification.
    #[inline]
    pub fn map<U, F>(self, f: F) -> Varying<U>
    where
        F: FnOnce(T) -> U,
    {
        Varying(f(self.0))
    }

    /// Combines two per-lane values into a varying pair.
    #[inline]
    pub fn zip<U>(self, other: Varying<U>) -> Varying<(T, U)> {
        Varying((self.0, other.0))
    }

    /// Subgroup collective broadcast from the lowest active lane (`simd_broadcast_first` /
    /// `subgroupBroadcastFirst`), soundly re-uniformizing a [`Varying<T>`] into a
    /// [`SubgroupUniform<T>`].
    ///
    /// On the single-lane CPU oracle this returns the lane's own value wrapped as
    /// [`SubgroupUniform<T>`].
    #[inline]
    pub fn subgroup_broadcast_first(self) -> SubgroupUniform<T> {
        SubgroupUniform(self.0)
    }

    /// Subgroup collective associative reduction (`simd_sum` / `subgroupAdd` / tree shuffle) over
    /// `T: Monoid`, soundly re-uniformizing a [`Varying<T>`] into a [`SubgroupUniform<T>`].
    ///
    /// On the single-lane CPU oracle this folds `T::combine(T::identity(), self.0)`.
    #[inline]
    pub fn subgroup_reduce(self) -> SubgroupUniform<T>
    where
        T: Monoid,
    {
        SubgroupUniform(T::combine(T::identity(), self.0))
    }

    /// Deterministic CPU multi-lane subgroup tree reduction over a slice of per-lane [`Varying<T>`]
    /// values using the exact pairwise binary-tree schedule of [`crate::worklist::reduce_tree`].
    pub fn subgroup_reduce_lanes(lanes: &[Self]) -> SubgroupUniform<T>
    where
        T: Monoid + Copy,
    {
        if lanes.is_empty() {
            return SubgroupUniform(T::identity());
        }
        let mut stack = [T::identity(); 64];
        let mut mask: u64 = 0;

        for lane in lanes {
            let mut acc = lane.0;
            let mut level: u32 = 0;
            while level < 63 && (mask & (1u64 << level)) != 0 {
                acc = T::combine(stack[level as usize], acc);
                mask &= !(1u64 << level);
                level += 1;
            }
            stack[level as usize] = acc;
            mask |= 1u64 << level;
        }

        let first = mask.trailing_zeros();
        let mut acc = stack[first as usize];
        mask &= !(1u64 << first);
        while mask != 0 {
            let bit = mask.trailing_zeros();
            acc = T::combine(stack[bit as usize], acc);
            mask &= !(1u64 << bit);
        }
        SubgroupUniform(acc)
    }
}

impl<T> From<Uniform<T>> for SubgroupUniform<T> {
    #[inline]
    fn from(value: Uniform<T>) -> Self {
        value.widen_subgroup()
    }
}

impl<T> From<SubgroupUniform<T>> for Varying<T> {
    #[inline]
    fn from(value: SubgroupUniform<T>) -> Self {
        value.widen_varying()
    }
}

impl<T> From<Uniform<T>> for Varying<T> {
    #[inline]
    fn from(value: Uniform<T>) -> Self {
        value.widen_varying()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::entry::Thread;
    use crate::vec::uvec3;
    use crate::worklist::{AddF32, AddU32, MaxF32, MinF32, reduce_tree};

    #[test]
    fn wrappers_are_zero_cost_transparent() {
        assert_eq!(core::mem::size_of::<Uniform<u32>>(), core::mem::size_of::<u32>());
        assert_eq!(core::mem::align_of::<Uniform<u32>>(), core::mem::align_of::<u32>());
        assert_eq!(core::mem::size_of::<SubgroupUniform<[f32; 4]>>(), core::mem::size_of::<[f32; 4]>());
        assert_eq!(core::mem::align_of::<SubgroupUniform<[f32; 4]>>(), core::mem::align_of::<[f32; 4]>());
        assert_eq!(core::mem::size_of::<Varying<u64>>(), core::mem::size_of::<u64>());
        assert_eq!(core::mem::align_of::<Varying<u64>>(), core::mem::align_of::<u64>());
    }

    #[test]
    fn one_way_widening_map_and_zip_preserve_values() {
        let u = Uniform::new(7u32);
        assert_eq!(*u.get(), 7);
        let u2 = u.map(|x| x * 3);
        assert_eq!(u2.into_inner(), 21);

        let sg: SubgroupUniform<u32> = u.into();
        assert_eq!(sg.map(|x| x + 1).into_inner(), 8);

        let v_from_u: Varying<u32> = u.into();
        let v_from_sg: Varying<u32> = sg.into();
        assert_eq!(v_from_u, v_from_sg);
        assert_eq!(u.widen_subgroup().widen_varying(), u.widen_varying());

        let zipped = Uniform::new(2u32).zip(Uniform::new(5u32)).map(|(a, b)| a + b);
        assert_eq!(zipped.into_inner(), 7);

        let sg_zip = Uniform::new(3u32)
            .widen_subgroup()
            .zip(Uniform::new(4u32).widen_subgroup())
            .map(|(a, b)| a * b);
        assert_eq!(sg_zip.into_inner(), 12);

        let v_zip = Varying::new(10u32).zip(Varying::new(20u32)).map(|(a, b)| b - a);
        assert_eq!(v_zip.into_inner(), 10);
    }

    #[test]
    fn collective_reuniformization_and_barrier() {
        let lane_val = Varying::new(42u32);
        let bcast: SubgroupUniform<u32> = lane_val.subgroup_broadcast_first();
        assert_eq!(bcast.into_inner(), 42);

        let reduced_u = Varying::new(AddU32(99)).subgroup_reduce();
        assert_eq!(reduced_u.into_inner(), AddU32(99));

        let reduced_f = Varying::new(AddF32(3.5)).subgroup_reduce();
        assert_eq!(reduced_f.into_inner(), AddF32(3.5));

        let reduced_min = Varying::new(MinF32(-2.0)).subgroup_reduce();
        assert_eq!(reduced_min.into_inner(), MinF32(-2.0));

        let reduced_max = Varying::new(MaxF32(8.0)).subgroup_reduce();
        assert_eq!(reduced_max.into_inner(), MaxF32(8.0));

        let raw_lanes = [AddU32(1), AddU32(2), AddU32(3), AddU32(4), AddU32(5)];
        let varying_lanes = [
            Varying::new(AddU32(1)),
            Varying::new(AddU32(2)),
            Varying::new(AddU32(3)),
            Varying::new(AddU32(4)),
            Varying::new(AddU32(5)),
        ];
        assert_eq!(
            Varying::subgroup_reduce_lanes(&varying_lanes).into_inner(),
            reduce_tree(&raw_lanes)
        );
        assert_eq!(Varying::<AddU32>::subgroup_reduce_lanes(&[]).into_inner(), AddU32(0));

        Uniform::<()>::workgroup_barrier();
    }

    #[test]
    fn thread_typed_spmd_accessors() {
        let t = Thread::new_for_tests(uvec3(135, 4, 1), uvec3(71, 4, 1), uvec3(2, 0, 0));
        assert_eq!(t.workgroup_id_uniform().into_inner(), uvec3(2, 0, 0));
        assert_eq!(t.subgroup_id_uniform().into_inner(), 71 / 32);
        assert_eq!(t.global_varying().into_inner(), uvec3(135, 4, 1));
        assert_eq!(t.local_varying().into_inner(), uvec3(71, 4, 1));
    }
}

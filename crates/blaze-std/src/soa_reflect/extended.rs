//! Compiler-backed `inline for` field reflection hooks for [`super::Soa<T>`] (`cfg(blaze)` only).
//!
//! Works over **any plain `struct T`** without requiring `#[repr(soa)]` on `T` itself.

use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, AllocFailure};

use super::{SoaColumnPlan, plan_soa_columns};
use crate::reflect::{FieldDesc, fields_of};

/// Visits every declared field of plain `struct T` at compile time via `inline for` with zero
/// heap allocation and zero proc macros.
#[inline]
pub fn for_each_reflected_field<T>(mut visit: impl FnMut(FieldDesc)) {
    inline for f in fields_of::<T>() {
        visit(FieldDesc::from_raw(
            f.name,
            f.index,
            f.offset,
            f.size,
            f.align,
            f.ty_name,
            f.type_tag,
        ));
    }
}

/// Collects deterministic [`FieldDesc`] metadata for any plain `struct T` into a zero-stored-allocator
/// [`CapVec<FieldDesc>`] via `using alloc: Alloc<'_>` and `inline for` (no `#[repr(soa)]` needed).
pub fn reflect_fields<T>() -> Result<CapVec<FieldDesc>, AllocFailure> using alloc: Alloc<'_> {
    let mut count = 0usize;
    inline for _ in fields_of::<T>() {
        count += 1;
    }
    let mut out = CapVec::try_with_capacity(count)?;
    inline for f in fields_of::<T>() {
        if let Err(refused) = out.try_push(FieldDesc::from_raw(
            f.name,
            f.index,
            f.offset,
            f.size,
            f.align,
            f.ty_name,
            f.type_tag,
        )) {
            out.free();
            return Err(refused.why);
        }
    }
    Ok(out)
}

/// Computes the alignment-sorted single-slab [`SoaColumnPlan`] for **any plain `struct T`**
/// directly from comptime `fields_of::<T>()` reflection — no `#[repr(soa)]` required on `T`.
pub fn soa_column_plan<T>() -> Result<SoaColumnPlan, AllocFailure> using alloc: Alloc<'_> {
    let fields = reflect_fields::<T>()?;
    let plan = plan_soa_columns(fields.as_slice());
    fields.free();
    plan
}

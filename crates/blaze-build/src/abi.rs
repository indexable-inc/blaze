//! How a value crosses a call. One plan describes the caller's arguments and results and
//! the callee's parameters and return (lib.rs, "Rust ABI" and "The C ABI").

use blaze_lir::Ty;
use blaze_lir::builder::{Facts, Param};
use blaze_lir::func::{Ext, ParamKind};

/// Reserve AIR index space for an ABI rewrite, including the exclusive range end.
pub(crate) fn air_column_start(len: usize, extra: usize) -> Result<u32, crate::BuildError> {
    let full = || crate::BuildError::Malformed { what: "an ABI rewrite exceeds the AIR column index range" };
    let start = u32::try_from(len).map_err(|_| full())?;
    let count = u32::try_from(extra).map_err(|_| full())?;
    start.checked_add(count).ok_or_else(full)?;
    Ok(start)
}

/// How one value crosses a call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pass {
    /// Nothing: a value-less type, or a C zero-sized one.
    Ignore,
    /// One register of `ty`, widened by `ext`. `agg`: the walk holds it as a one-scalar
    /// aggregate, read and written at offset 0.
    Scalar { ty: Ty, ext: Ext, agg: bool },
    /// A wide pointer: the data pointer followed by its length or vtable pointer.
    Wide { metadata: Ty },
    /// Rust: an aggregate by the address of the caller's copy; a result by a hidden pointer
    /// first.
    Ref,
    /// C: a composite past 16 bytes by the address of a copy (`byval`), a result through
    /// `sret`.
    Memory { size: u32, align: u8 },
    /// C: a composite of `size` (1 to 16) bytes in one or two `i64` registers, the
    /// last read at a width inside the size.
    Words { size: u32 },
    /// C (AAPCS64 5.9.5.1 / 6.8 C.2 / 6.9): a homogeneous floating-point aggregate of
    /// `count` (1 to 4) contiguous, naturally aligned floats of scalar type `ty` (`f16`, `f32`,
    /// `f64`, or `f128`), passed in `v[NSRN..NSRN+count]` and returned in `v0..v[count-1]`.
    Hfa { ty: Ty, count: u8 },
}

impl Pass {
    pub(crate) fn word_count(size: u32) -> u32 {
        size / 8 + u32::from(size % 8 != 0)
    }

    /// Maps an AAPCS64 HFA float member byte size (`2`, `4`, `8`, `16`) to its LIR scalar type.
    #[inline]
    pub const fn hfa_ty(size: u8) -> Option<Ty> {
        match size {
            2 => Some(Ty::F16),
            4 => Some(Ty::F32),
            8 => Some(Ty::F64),
            16 => Some(Ty::F128),
            _ => None,
        }
    }

    /// Byte size of one element of a [`Pass::Hfa`] of scalar float type `ty`.
    #[inline]
    pub const fn hfa_elem_bytes(ty: Ty) -> u32 {
        match ty {
            Ty::F16 => 2,
            Ty::F32 => 4,
            Ty::F64 => 8,
            Ty::F128 => 16,
            _ => 8,
        }
    }

    /// Log2 byte alignment of one element of a [`Pass::Hfa`] of scalar float type `ty`.
    #[inline]
    pub const fn hfa_elem_align(ty: Ty) -> u8 {
        match ty {
            Ty::F16 => 1,
            Ty::F32 => 2,
            Ty::F64 => 3,
            Ty::F128 => 4,
            _ => 3,
        }
    }
}

/// Verifies that every [`Pass::Hfa`] argument in `inputs` has an exact scalar-expanded AAPCS64
/// placement: either it fits whole in `v[NSRN..NSRN+count]` (`NSRN + count <= 8`, AAPCS64 C.2),
/// or `v0..v7` are already full (`NSRN == 8`) and its elements are at least 8 bytes wide (`f64`
/// or `f128`, whose stack packing matches scalar float stacking on both Apple arm64 and Linux
/// AAPCS64). Refuses by name an HFA argument that straddles `v7` (AAPCS64 C.3) or stacks
/// sub-8-byte floats past `v7`, rather than silently emitting wrong registers or stack offsets.
pub fn check_c_hfa_args(inputs: &[Pass]) -> Result<(), &'static str> {
    let mut nsrn = 0u8;
    for &p in inputs {
        match p {
            Pass::Scalar { ty, .. } if matches!(ty, Ty::F16 | Ty::F32 | Ty::F64 | Ty::F128) => {
                nsrn = nsrn.saturating_add(1).min(8);
            }
            Pass::Hfa { ty, count } => {
                if !(1..=4).contains(&count) || !matches!(ty, Ty::F16 | Ty::F32 | Ty::F64 | Ty::F128) {
                    return Err("a homogeneous float aggregate without one to four floating-point members");
                }
                if nsrn + count <= 8 {
                    nsrn += count;
                } else if nsrn == 8 && Pass::hfa_elem_bytes(ty) >= 8 {
                    // `v0..v7` already full and element size >= 8: scalar stacking matches HFA.
                } else {
                    return Err("a homogeneous float aggregate argument straddling `v7` or packed on the stack past `v7` (AAPCS64 C.3)");
                }
            }
            Pass::Ignore | Pass::Scalar { .. } | Pass::Wide { .. } | Pass::Ref
            | Pass::Memory { .. } | Pass::Words { .. } => {}
        }
    }
    Ok(())
}

/// Builds the lowered signature of passes `inputs` (with optional [`blaze_lir::func::ParamFactsRec`]
/// bitmasks `ptr_facts`, indexed by `inputs`) and `ret`: a result pointer first (Rust's plain
/// pointer, C's `sret`), then each input's registers.
pub(crate) fn sig_scratch<'a>(
    inputs: &[Pass],
    ptr_facts: &[u8],
    ret: Pass,
    alloc: blaze_own::Alloc<'a>,
) -> (
    crate::guarded::Guarded<'a, blaze_own::cap::Vec<Param>>,
    crate::guarded::Guarded<'a, blaze_own::cap::Vec<Param>>,
) {
    with alloc = alloc {
        let mut params = crate::guarded::guard(blaze_own::cap::Vec::with_capacity(inputs.len() + 1), alloc);
        let mut rets = crate::guarded::guard(blaze_own::cap::Vec::with_capacity(4), alloc);
        let memory = |kind, size, align| Param { kind, facts: Facts { size, align, ..Param::of(Ty::PTR).facts }, ..Param::of(Ty::PTR) };
        let ptr_with_facts = |ext, bits| Param { ext, facts: Facts { bits, ..Param::of(Ty::PTR).facts }, ..Param::of(Ty::PTR) };
        match ret {
            Pass::Ignore => {}
            Pass::Ref => params.0.push(Param::of(Ty::PTR)),
            Pass::Memory { size, align } => params.0.push(memory(ParamKind::Sret, size, align)),
            Pass::Scalar { ty, ext, .. } => rets.0.push(Param { ext, ..Param::of(ty) }),
            Pass::Wide { metadata } => {
                rets.0.push(Param::of(Ty::PTR));
                rets.0.push(Param::of(metadata));
            }
            Pass::Words { size } => {
                for _ in 0..Pass::word_count(size) {
                    rets.0.push(Param::of(Ty::I64));
                }
            }
            Pass::Hfa { ty, count } => {
                for _ in 0..count {
                    rets.0.push(Param::of(ty));
                }
            }
        }
        for (i, &p) in inputs.iter().enumerate() {
            let bits = ptr_facts.get(i).copied().unwrap_or(0);
            match p {
                Pass::Ignore => {}
                Pass::Ref => {
                    if bits != 0 {
                        params.0.push(ptr_with_facts(Ext::None, bits));
                    } else {
                        params.0.push(Param::of(Ty::PTR));
                    }
                }
                Pass::Memory { size, align } => params.0.push(memory(ParamKind::Byval, size, align)),
                Pass::Scalar { ty, ext, .. } => {
                    if ty == Ty::PTR && bits != 0 {
                        params.0.push(ptr_with_facts(ext, bits));
                    } else {
                        params.0.push(Param { ext, ..Param::of(ty) });
                    }
                }
                Pass::Wide { metadata } => {
                    if bits != 0 {
                        params.0.push(ptr_with_facts(Ext::None, bits));
                    } else {
                        params.0.push(Param::of(Ty::PTR));
                    }
                    params.0.push(Param::of(metadata));
                }
                Pass::Words { size } => {
                    for _ in 0..Pass::word_count(size) {
                        params.0.push(Param::of(Ty::I64));
                    }
                }
                Pass::Hfa { ty, count } => {
                    for _ in 0..count {
                        params.0.push(Param::of(ty));
                    }
                }
            }
        }
        (params, rets)
    }
}

#[cfg(test)]
mod tests {
    use blaze_lir::Ty;
    use blaze_lir::builder::{Facts, Param};
    use blaze_lir::func::{Ext, ParamFactsRec};

    use super::{Pass, sig_scratch};

    #[test]
    fn ptr_facts_attach_to_wide_data_and_scalar_ptrs_only() {
        let alloc = blaze_own::testing::heap().alloc();
        let ro_slice = ParamFactsRec::NOALIAS | ParamFactsRec::NONNULL | ParamFactsRec::READONLY;
        let mut_ref = ParamFactsRec::NOALIAS | ParamFactsRec::NONNULL;
        let inputs = [
            Pass::Scalar { ty: Ty::F32, ext: Ext::None, agg: false },
            Pass::Wide { metadata: Ty::I64 },
            Pass::Wide { metadata: Ty::I64 },
            Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false },
            Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false },
        ];
        // Deliberately pass non-zero bits for the f32 scalar (must be ignored) and omit the
        // trailing entry (must default to 0).
        let facts = [mut_ref, ro_slice, mut_ref, mut_ref];
        let (params, rets) = sig_scratch(&inputs, &facts, Pass::Ignore, alloc);
        let ptr_facts = |bits| Param { facts: Facts { bits, ..Param::of(Ty::PTR).facts }, ..Param::of(Ty::PTR) };
        assert_eq!(
            params.0.as_slice(),
            &[
                Param::of(Ty::F32),
                ptr_facts(ro_slice),
                Param::of(Ty::I64),
                ptr_facts(mut_ref),
                Param::of(Ty::I64),
                ptr_facts(mut_ref),
                Param::of(Ty::PTR),
            ],
        );
        assert!(rets.0.is_empty());

        // An aggregate `Pass::Ref` return inserts a plain hidden result pointer at index 0 while
        // keeping input pointer facts aligned with their shifted positions.
        let (sret_params, sret_rets) = sig_scratch(
            &[Pass::Wide { metadata: Ty::I64 }],
            &[mut_ref],
            Pass::Ref,
            alloc,
        );
        assert_eq!(
            sret_params.0.as_slice(),
            &[Param::of(Ty::PTR), ptr_facts(mut_ref), Param::of(Ty::I64)],
        );
        assert!(sret_rets.0.is_empty());

        // Omitted facts leave even the data pointer unannotated.
        let (plain_params, _) = sig_scratch(&inputs, &[], Pass::Ignore, alloc);
        assert_eq!(plain_params.0.get(1), Some(&Param::of(Ty::PTR)));
    }

    #[test]
    fn hfa_sig_expands_lanes_and_guards_v7_straddle() {
        let alloc = blaze_own::testing::heap().alloc();
        let rect = Pass::Hfa { ty: Ty::F64, count: 4 };
        let v3 = Pass::Hfa { ty: Ty::F32, count: 3 };
        let d = Pass::Scalar { ty: Ty::F64, ext: Ext::None, agg: false };
        let ptr = Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false };

        let (params, rets) = sig_scratch(&[ptr, ptr, rect], &[], rect, alloc);
        assert_eq!(
            params.0.as_slice(),
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::F64), Param::of(Ty::F64), Param::of(Ty::F64), Param::of(Ty::F64)],
        );
        assert_eq!(rets.0.as_slice(), &[Param::of(Ty::F64); 4]);

        // Two CGRects fit in v0..v7; a third CGRect starts at NSRN == 8 with 8-byte lanes (exact).
        assert!(super::check_c_hfa_args(&[rect, rect]).is_ok());
        assert!(super::check_c_hfa_args(&[rect, rect, rect]).is_ok());
        for bad in [
            Pass::Hfa { ty: Ty::I64, count: 2 },
            Pass::Hfa { ty: Ty::F32, count: 0 },
            Pass::Hfa { ty: Ty::F64, count: 5 },
            Pass::Hfa { ty: Ty::F64, count: u8::MAX },
        ] {
            assert!(super::check_c_hfa_args(&[bad]).is_err());
            assert!(super::check_c_hfa_args(&[rect, rect, bad]).is_err());
        }
        // 6 f64s + CGRect straddles v7 (NSRN=6, 6+4>8): refused by name (AAPCS64 C.3).
        assert!(super::check_c_hfa_args(&[d, d, d, d, d, d, rect]).is_err());
        // 8 f64s + 3-f32 HFA stacked: refused by name (Linux stacks f32 HFA contiguously, not 8B/lane).
        assert!(super::check_c_hfa_args(&[d, d, d, d, d, d, d, d, v3]).is_err());
    }
}

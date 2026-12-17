//! AArch64 argument placement shared by both instruction selectors.

use blaze_lir::{Ty, func::{ParamFactsRec, ParamKind, ParamRec}, ty::Form};
use blaze_tier::Os;

use super::abi::{INTERNAL_FAST_FP_ARGS, INTERNAL_FAST_GPR_ARGS, take_arg_gpr};
use super::soft_fp_abi::{FpAbiTarget, natural};

/// Twice the exclusive limit for each argument or byval copy area.
pub const FRAME_LIMIT: u32 = 1 << 24;

#[inline]
pub const fn align_up_u32(val: u32, align: u32) -> Option<u32> {
    if !align.is_power_of_two() {
        return None;
    }
    let mask = align - 1;
    match val.checked_add(mask) {
        Some(v) => Some(v & !mask),
        None => None,
    }
}

#[cfg(test)]
#[test]
fn alignment_rejects_invalid_masks_and_unrepresentable_ends() {
    assert_eq!(align_up_u32(1, 0), None);
    assert_eq!(align_up_u32(4, 3), None);
    assert_eq!(align_up_u32(u32::MAX - 14, 16), None);
    assert_eq!(align_up_u32(u32::MAX - 15, 16), Some(u32::MAX - 15));
    assert_eq!(align_up_u32(17, 16), Some(32));
}

#[inline]
pub const fn is_scalar_int_or_ptr(ty: Ty) -> bool {
    int_bits(ty) != 0
}

#[inline]
pub const fn is_scalar_fp(ty: Ty) -> bool {
    matches!(ty, Ty::F32 | Ty::F64)
}

#[inline]
pub const fn is_vec128(ty: Ty) -> bool {
    matches!(ty.form(), Form::Vector) && ty.bits(64) == 128
}

#[inline]
pub const fn int_bits(ty: Ty) -> u32 {
    if matches!(ty, Ty::I1) {
        1
    } else if matches!(ty, Ty::I8) {
        8
    } else if matches!(ty, Ty::I16) {
        16
    } else if matches!(ty, Ty::I32) {
        32
    } else if matches!(ty, Ty::I64 | Ty::PTR) {
        64
    } else {
        0
    }
}

/// AAPCS64 stacked-argument cursor (`Os::MacOs` uses natural size/align; `Os::Linux` uses 8B slots).
#[derive(Clone, Copy)]
pub struct StackArgCursor {
    next: u32,
}

const _: () = assert!(core::mem::size_of::<StackArgCursor>() == 4);

impl StackArgCursor {
    // The access type carries the register bank and width independently of
    // slot padding. Both selectors map it to a machine memory operand.
    fn place(&mut self, ty: Ty, os: Os) -> Option<(u32, Ty)> {
        let apple = os == Os::MacOs;
        let slot = FpAbiTarget::Aapcs64 { apple }.stack_slot(natural(ty)?);
        let off = align_up_u32(self.next, slot)?;
        self.next = off.checked_add(slot)?;
        let access = if ty == Ty::PTR || (!apple && is_scalar_int_or_ptr(ty)) {
            Ty::I64
        } else {
            ty
        };
        Some((off, access))
    }

    #[inline]
    pub const fn aligned16(&self) -> Option<u32> {
        align_up_u32(self.next, 16)
    }

    #[inline]
    pub const fn raw_end(&self) -> u32 {
        self.next
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbiLoc {
    Gpr(u8),
    GprPair(u8, u8),
    Fp(u8),
    Stack { off: u32, access: Ty },
    Stack128 { off: u32 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ByvalSpec {
    pub size: u32,
    /// Alignment in bytes, decoded once from the LIR exponent.
    pub align: u32,
}

/// Copy offsets are relative to the 16-byte aligned area after stacked arguments.
/// Only the caller makes the copy. Both sides pass its address like any pointer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArgumentPlan {
    Value(AbiLoc),
    Sret,
    Byval { loc: AbiLoc, spec: ByvalSpec, offset: u32 },
}

impl ArgumentPlan {
    /// Hidden result pointers belong in the parameter list, never in return slots.
    pub fn check_returns(rets: &[ParamRec]) -> Result<(), ArgumentReject> {
        for ret in rets {
            match ParamKind::from_byte(ret.kind) {
                Some(ParamKind::Value) => {}
                Some(ParamKind::Byval | ParamKind::Sret) | None => return Err(ArgumentReject::InvalidReturn),
            }
        }
        Ok(())
    }

    pub fn loc(self) -> AbiLoc {
        match self {
            Self::Value(loc) | Self::Byval { loc, .. } => loc,
            Self::Sret => AbiLoc::Gpr(8),
        }
    }

    pub fn tail_loc(self) -> Result<AbiLoc, ArgumentReject> {
        if matches!(self, Self::Byval { .. }) {
            return Err(ArgumentReject::TailByval);
        }
        match self.loc() {
            loc @ (AbiLoc::Gpr(_) | AbiLoc::GprPair(..) | AbiLoc::Fp(_)) => Ok(loc),
            AbiLoc::Stack { .. } | AbiLoc::Stack128 { .. } => Err(ArgumentReject::TailStack),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArgumentReject {
    InvalidKind,
    InvalidReturn,
    InvalidSret,
    FastByval,
    NonPointerByval,
    MissingFacts,
    FactsIndexOverflow { index: u32, cause: core::num::TryFromIntError },
    Overaligned,
    CopyOverflow,
    AreaTooLarge,
    Placement,
    TailByval,
    TailStack,
}

impl ArgumentReject {
    pub fn why(self) -> &'static str {
        match self {
            Self::InvalidReturn => "non-value return kind",
            Self::InvalidKind => "unsupported parameter kind",
            Self::InvalidSret => "invalid sret parameter",
            Self::FastByval => "InternalFast with byval parameter",
            Self::NonPointerByval => "non-ptr byval parameter",
            Self::MissingFacts => "byval without size/align",
            Self::FactsIndexOverflow { .. } => "byval facts index exceeds host address width",
            Self::Overaligned => "byval align > 16",
            Self::AreaTooLarge => "stacked call argument area",
            Self::CopyOverflow => "outgoing byval area overflow",
            Self::Placement => "unsupported parameter type or stack argument overflow",
            Self::TailByval => "byval tail call argument",
            Self::TailStack => "stacked tail call argument",
        }
    }
}

/// Signature order determines register assignment, stack slots and caller copies.
#[derive(Clone, Copy)]
pub struct AbiWalk {
    pub stack: StackArgCursor,
    // Some(0) still needs a pointer for a zero-length byval copy.
    pub byval_bytes: Option<u32>,
    os: Os,
    next_gpr: u8,
    next_fp: u8,
    flags: u8,
}

#[cfg(not(mblaze))]
const _: () = assert!(core::mem::size_of::<AbiWalk>() == 16);

impl AbiWalk {
    const INTERNAL_FAST: u8 = 1;
    const HAS_SRET: u8 = 2;

    pub const fn new(os: Os, internal_fast: bool) -> Self {
        Self {
            os,
            flags: if internal_fast { Self::INTERNAL_FAST } else { 0 },
            next_gpr: 0,
            next_fp: 0,
            stack: StackArgCursor { next: 0 },
            byval_bytes: None,
        }
    }

    /// Both selectors reserve independent, 16-byte aligned argument and copy areas.
    pub fn check_areas(&self) -> Result<(), ArgumentReject> {
        let limit = FRAME_LIMIT / 2;
        if self.stack.aligned16().map_or(true, |size| size >= limit)
            || align_up_u32(self.byval_bytes.unwrap_or(0), 16).map_or(true, |size| size >= limit)
        {
            return Err(ArgumentReject::AreaTooLarge);
        }
        Ok(())
    }

    pub fn next_param(
        &mut self, p: &ParamRec, facts: &[ParamFactsRec],
    ) -> Result<ArgumentPlan, ArgumentReject> {
        let ty = Ty(p.ty);
        match ParamKind::from_byte(p.kind).ok_or(ArgumentReject::InvalidKind)? {
            ParamKind::Sret => {
                if self.flags & Self::HAS_SRET != 0 || ty != Ty::PTR {
                    return Err(ArgumentReject::InvalidSret);
                }
                self.flags |= Self::HAS_SRET;
                Ok(ArgumentPlan::Sret)
            }
            ParamKind::Byval => {
                if self.flags & Self::INTERNAL_FAST != 0 {
                    return Err(ArgumentReject::FastByval);
                }
                if ty != Ty::PTR {
                    return Err(ArgumentReject::NonPointerByval);
                }
                let index = p.facts.checked_sub(1).ok_or(ArgumentReject::MissingFacts)?;
                let index = usize::try_from(index)
                    .map_err(|cause| ArgumentReject::FactsIndexOverflow { index, cause })?;
                let row = facts.get(index).ok_or(ArgumentReject::MissingFacts)?;
                if row.align > 4 {
                    return Err(ArgumentReject::Overaligned);
                }
                let spec = ByvalSpec { size: row.size, align: 1u32 << row.align };
                let offset = align_up_u32(self.byval_bytes.unwrap_or(0), spec.align).ok_or(ArgumentReject::CopyOverflow)?;
                let end = offset.checked_add(spec.size).ok_or(ArgumentReject::CopyOverflow)?;
                let loc = self.next_arg(ty).ok_or(ArgumentReject::Placement)?;
                self.byval_bytes = Some(end);
                Ok(ArgumentPlan::Byval { loc, spec, offset })
            }
            ParamKind::Value => {
                let loc = self.next_arg(ty).ok_or(ArgumentReject::Placement)?;
                Ok(ArgumentPlan::Value(loc))
            }
        }
    }

    fn next_arg(&mut self, ty: Ty) -> Option<AbiLoc> {
        let internal_fast = self.flags & Self::INTERNAL_FAST != 0;
        if ty == Ty::I128 || is_scalar_int_or_ptr(ty) {
            let cap = if internal_fast {
                u8::try_from(INTERNAL_FAST_GPR_ARGS.len()).ok()?
            } else {
                8
            };
            let even_pair = !internal_fast && self.os != Os::MacOs;
            let mut next = self.next_gpr;
            let loc = match take_arg_gpr(&mut next, cap, ty, even_pair) {
                Some((lo, Some(hi))) => AbiLoc::GprPair(lo, hi),
                Some((reg, None)) => AbiLoc::Gpr(reg),
                None => {
                    let (off, access) = self.stack.place(ty, self.os)?;
                    if ty == Ty::I128 { AbiLoc::Stack128 { off } } else { AbiLoc::Stack { off, access } }
                }
            };
            self.next_gpr = next;
            Some(loc)
        } else if is_scalar_fp(ty) || (ty.form() == Form::Vector && ty.bits(64) <= 128 && ty.lanes() <= 16) {
            // Direct selection also admits short vectors. They share the FP bank.
            let cap = if internal_fast { INTERNAL_FAST_FP_ARGS.len() } else { 8 };
            let idx = usize::from(self.next_fp);
            if idx < cap {
                self.next_fp += 1;
                return Some(AbiLoc::Fp(*INTERNAL_FAST_FP_ARGS.get(idx)?));
            }
            if is_vec128(ty) || (ty.is_vector() && ty.lane() == Ty::I1) {
                let (off, access) = self.stack.place(Ty::I128, self.os)?;
                return Some(AbiLoc::Stack { off, access });
            }
            let (off, access) = self.stack.place(if ty.is_vector() { Ty::F64 } else { ty }, self.os)?;
            Some(AbiLoc::Stack { off, access })
        } else {
            None
        }
    }
}


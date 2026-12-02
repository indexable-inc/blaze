//! Shared typed error and zero-stored-allocator text formatting helpers for `blaze-gpu-emit`.

use core::alloc::Allocator;
use core::fmt;

use blaze_lir::{Op, Ty, func::Conv};
use blaze_own::{BrandedAlloc, UnmanagedString};

use crate::{safe_kernel::GpuSafetyError, structurize::StructurizeError};

/// Typed emission error returned by the Metal 4 / MSL 4.1, SPIR-V 1.6, and WGSL backends (Rule 3: never
/// silently fall back or ignore an unsupported construct).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EmitError {
    /// CFG structurization failed (e.g. irreducible loop).
    Structurize(StructurizeError),
    /// Safe GPU verification failed (uniformity, bounds/Pod, or loop-fuel violation).
    Safety(GpuSafetyError),
    /// Calling convention is not a GPU shader/kernel/device convention.
    UnsupportedConv(Conv),
    /// LIR type has no representation in this GPU shading target (e.g. `i128`, `f128`, scalable).
    UnsupportedType { ty: Ty, target: &'static str },
    /// LIR operation is not supported by this GPU backend.
    UnsupportedOp { inst: u32, op: Op, target: &'static str },
    /// Operand shape or immediate value is invalid for this target.
    InvalidOperand { inst: u32, what: &'static str },
    /// Output exceeded target limits (e.g. SPIR-V word/ID bound).
    LimitExceeded { what: &'static str },
}

impl From<StructurizeError> for EmitError {
    #[inline]
    fn from(err: StructurizeError) -> Self {
        Self::Structurize(err)
    }
}

impl From<GpuSafetyError> for EmitError {
    #[inline]
    fn from(err: GpuSafetyError) -> Self {
        Self::Safety(err)
    }
}

impl fmt::Display for EmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Structurize(e) => write!(f, "{e}"),
            Self::Safety(e) => write!(f, "{e}"),
            Self::UnsupportedConv(c) => write!(f, "non-GPU calling convention `{}` refused by GPU emitter", c.name()),
            Self::UnsupportedType { ty, target } => write!(f, "LIR type {ty:?} unsupported on {target}"),
            Self::UnsupportedOp { inst, op, target } => {
                write!(f, "instruction v{inst} (`{}`) unsupported on {target}", op.name())
            }
            Self::InvalidOperand { inst, what } => write!(f, "instruction v{inst}: invalid operand ({what})"),
            Self::LimitExceeded { what } => write!(f, "GPU emitter limit exceeded: {what}"),
        }
    }
}

/// Appends `depth * 2` ASCII spaces to `out`.
#[inline]
pub(crate) fn push_indent<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    depth: u32,
) {
    for _ in 0..depth {
        out.push_str(alloc, "  ");
    }
}

/// Appends decimal `u64` to `out` with zero formatting overhead.
pub(crate) fn push_u64<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    mut v: u64,
) {
    if v == 0 {
        out.push(alloc, '0');
        return;
    }
    let mut buf = [0u8; 20];
    let mut i = buf.len();
    while v > 0 {
        i -= 1;
        buf[i] = b'0' + (v % 10) as u8;
        v /= 10;
    }
    if let Ok(digits) = core::str::from_utf8(&buf[i..]) {
        out.push_str(alloc, digits);
    }
}

#[inline]
pub(crate) fn push_u32<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    v: u32,
) {
    push_u64(out, alloc, u64::from(v));
}

pub(crate) fn push_i64<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    v: i64,
) {
    if v < 0 {
        out.push(alloc, '-');
        push_u64(out, alloc, v.unsigned_abs());
    } else {
        push_u64(out, alloc, v as u64);
    }
}

pub(crate) fn push_hex_u32<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    v: u32,
) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut buf = [0u8; 10];
    buf[0] = b'0';
    buf[1] = b'x';
    for i in 0..8 {
        let nib = ((v >> (28 - i * 4)) & 0xf) as usize;
        buf[2 + i] = HEX[nib];
    }
    if let Ok(s) = core::str::from_utf8(&buf) {
        out.push_str(alloc, s);
    }
}

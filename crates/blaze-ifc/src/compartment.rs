//! Typed RLBox-style Native SFI Compartment Boundary over Blaze's Lean-4-verified AArch64 SFI
//! (`x26` base-relative slice, zero WASM overhead).
//!
//! # Security Invariants
//!
//! 1. **Lean-4 SFI code proof required:** An [`SfiCompartment`] can only be constructed from a
//!    [`blaze_sfi_verify::VerifiedAarch64Blob`] proof token (zero `SVC`, pinned `x26` base slice,
//!    verified `x23` hostcalls, `x27` fuel-metered loops). Unverified machine code is refused
//!    loudly.
//! 2. **Copy-in by value (`CompartmentPod`) — zero host pointers or secrets leaked IN:**
//!    Values crossing into the compartment must implement the sealed [`CompartmentPod`] trait,
//!    which is implemented ONLY for fixed-layout, pointer-free value types (`u8`/`u16`/`u32`/`u64`,
//!    `i8`/`i16`/`i32`/`i64`, `bool`, and fixed byte/word arrays). Raw pointers (`*const T`,
//!    `*mut T`), references (`&T`, `&mut T`), host-width `usize`/`isize`, `blaze_pqc::ct::Secret`,
//!    and capability proofs (`AuthProof`, `FreshNonce`, `TenantToken`) do NOT implement
//!    [`CompartmentPod`] and are refused at compile time.
//! 3. **Tainted copy-out (`Untrusted<T>`) — zero unvalidated values trusted OUT:**
//!    Every value crossing out of the compartment arrives wrapped in [`Untrusted<T>`] tagged with
//!    [`TaintSource::SfiCompartment`] and cannot be used as a slice length, SQL parameter, path,
//!    HTML node, or shell argument without passing an explicit validation gate in [`crate::taint`].

use core::fmt;
use core::marker::PhantomData;

use blaze_pqc::ct::zeroize_bytes;
use blaze_sfi_verify::{
    SfiVerifyError, SfiVerifyPolicy, VerifiedAarch64Blob, verify_aarch64_blob,
};

use crate::taint::{TaintSource, Untrusted};

/// Typed errors raised at the native SFI compartment boundary.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CompartmentError {
    /// Raw AArch64 guest code failed Lean-4-mirrored `blaze-sfi-verify` checks.
    SfiVerificationFailed(SfiVerifyError),
    /// Compartment was configured with zero slice memory or zero fuel.
    InvalidConfiguration { reason: &'static str },
    /// Attempted to copy or read outside the compartment's `x26` linear slice `[0, slice_len)`.
    SliceOutOfBounds { offset: u32, len: usize, slice_len: usize },
    /// Byte representation read from the compartment was invalid for target `Pod` type (e.g.
    /// non-`0`/`1` `bool` byte).
    InvalidPodEncoding { type_name: &'static str, detail: &'static str },
    /// Compartment exhausted its `x27` execution fuel budget.
    FuelExhausted { requested: u64, remaining: u64 },
    /// Explicit runtime boundary guard rejected a non-`Pod` / host-pointer / secret payload.
    ForbiddenCrossing { kind: &'static str },
}

impl fmt::Debug for CompartmentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            CompartmentError::SfiVerificationFailed(_) => {
                f.write_str("CompartmentError::SfiVerificationFailed(..)")
            }
            CompartmentError::InvalidConfiguration { reason } => {
                write!(f, "CompartmentError::InvalidConfiguration({reason:?})")
            }
            CompartmentError::SliceOutOfBounds { offset, len, slice_len } => write!(
                f,
                "CompartmentError::SliceOutOfBounds {{ offset: {offset}, len: {len}, slice_len: {slice_len} }}"
            ),
            CompartmentError::InvalidPodEncoding { type_name, detail } => write!(
                f,
                "CompartmentError::InvalidPodEncoding {{ type_name: {type_name:?}, detail: {detail:?} }}"
            ),
            CompartmentError::FuelExhausted { requested, remaining } => write!(
                f,
                "CompartmentError::FuelExhausted {{ requested: {requested}, remaining: {remaining} }}"
            ),
            CompartmentError::ForbiddenCrossing { kind } => {
                write!(f, "CompartmentError::ForbiddenCrossing {{ kind: {kind:?} }}")
            }
        }
    }
}

impl fmt::Display for CompartmentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            CompartmentError::SfiVerificationFailed(_) => {
                f.write_str("blaze-ifc::compartment: AArch64 blob failed Lean-4 SFI verification")
            }
            CompartmentError::InvalidConfiguration { reason } => {
                write!(f, "blaze-ifc::compartment: invalid configuration: {reason}")
            }
            CompartmentError::SliceOutOfBounds { offset, len, slice_len } => write!(
                f,
                "blaze-ifc::compartment: x26 slice out of bounds (offset {offset}, len {len}, slice_len {slice_len})"
            ),
            CompartmentError::InvalidPodEncoding { type_name, detail } => write!(
                f,
                "blaze-ifc::compartment: invalid Pod encoding for `{type_name}` ({detail})"
            ),
            CompartmentError::FuelExhausted { requested, remaining } => write!(
                f,
                "blaze-ifc::compartment: x27 fuel exhausted (requested {requested}, remaining {remaining})"
            ),
            CompartmentError::ForbiddenCrossing { kind } => {
                write!(f, "blaze-ifc::compartment: forbidden crossing rejected ({kind})")
            }
        }
    }
}

impl core::error::Error for CompartmentError {}

/// Base-relative 32-bit offset into a compartment's `x26` isolated slice (never a host pointer).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct CompartmentOffset {
    offset: u32,
    generation: u64,
    empty: bool,
}

impl CompartmentOffset {
    /// Raw 32-bit offset relative to `x26`.
    #[inline]
    #[must_use]
    pub const fn as_u32(self) -> u32 {
        self.offset
    }

    /// Convert to `usize` without loss on 32/64-bit targets.
    #[inline]
    #[must_use]
    pub fn as_usize(self) -> usize {
        usize::try_from(self.offset).unwrap_or(usize::MAX)
    }
}

/// Typed `x26`-relative handle to a [`CompartmentPod`] value copied into compartment memory.
///
/// Holds ONLY a 32-bit `x26`-relative offset — never a host memory address.
#[must_use = "CompartmentSlot<T> locates a value inside the isolated x26 slice"]
pub struct CompartmentSlot<T: CompartmentPod> {
    offset: CompartmentOffset,
    generation: u64,
    _ty: PhantomData<T>,
}

impl<T: CompartmentPod> Copy for CompartmentSlot<T> {}
impl<T: CompartmentPod> Clone for CompartmentSlot<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: CompartmentPod> CompartmentSlot<T> {
    /// Base-relative `x26` offset of this slot.
    #[inline]
    #[must_use]
    pub const fn offset(self) -> CompartmentOffset {
        self.offset
    }
}

/// Base-relative byte range inside a compartment's `x26` slice.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[must_use = "CompartmentSlice locates bytes inside the isolated x26 slice"]
pub struct CompartmentSlice {
    offset: CompartmentOffset,
    len: u32,
    generation: u64,
}

impl CompartmentSlice {
    /// Base-relative `x26` offset of the first byte.
    #[inline]
    #[must_use]
    pub const fn offset(self) -> CompartmentOffset {
        self.offset
    }

    /// Byte length inside the compartment slice.
    #[inline]
    #[must_use]
    pub const fn len(self) -> u32 {
        self.len
    }

    /// Whether the slice has length zero.
    #[inline]
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.len == 0
    }
}

mod sealed {
    pub trait Sealed {}
}

/// Sealed trait for plain-old-data (pointer-free, secret-free) values allowed to cross into or
/// out of a native SFI compartment by value.
///
/// Deliberately NOT implemented for `*const T`, `*mut T`, `&T`, `&mut T`, `usize`, `isize`,
/// `blaze_pqc::ct::Secret<T>`, `AuthProof<R>`, `FreshNonce<N>`, or `TenantToken<'t>`.
pub trait CompartmentPod: sealed::Sealed + Copy + Sized {
    /// Exact little-endian wire size inside the compartment's `x26` slice.
    const WIRE_SIZE: usize;

    /// Serialize `self` by value into `dst` (which must have length [`Self::WIRE_SIZE`]).
    fn write_le_bytes(&self, dst: &mut [u8]) -> Result<(), CompartmentError>;

    /// Deserialize `Self` from `src` (which must have length [`Self::WIRE_SIZE`]).
    fn read_le_bytes(src: &[u8]) -> Result<Self, CompartmentError>;
}

fn write_integer<const N: usize>(
    dst: &mut [u8],
    bytes: [u8; N],
    type_name: &'static str,
) -> Result<(), CompartmentError> {
    let dst: &mut [u8; N] = dst.try_into().map_err(|_| CompartmentError::InvalidPodEncoding {
        type_name,
        detail: "destination slice length mismatch",
    })?;
    *dst = bytes;
    Ok(())
}

fn read_integer<const N: usize>(
    src: &[u8],
    type_name: &'static str,
) -> Result<[u8; N], CompartmentError> {
    src.try_into().map_err(|_| CompartmentError::InvalidPodEncoding {
        type_name,
        detail: "source slice length mismatch",
    })
}

impl sealed::Sealed for u8 {}
impl CompartmentPod for u8 {
    const WIRE_SIZE: usize = core::mem::size_of::<Self>();

    fn write_le_bytes(&self, dst: &mut [u8]) -> Result<(), CompartmentError> {
        write_integer(dst, self.to_le_bytes(), "u8")
    }

    fn read_le_bytes(src: &[u8]) -> Result<Self, CompartmentError> {
        read_integer(src, "u8").map(Self::from_le_bytes)
    }
}

impl sealed::Sealed for u16 {}
impl CompartmentPod for u16 {
    const WIRE_SIZE: usize = core::mem::size_of::<Self>();

    fn write_le_bytes(&self, dst: &mut [u8]) -> Result<(), CompartmentError> {
        write_integer(dst, self.to_le_bytes(), "u16")
    }

    fn read_le_bytes(src: &[u8]) -> Result<Self, CompartmentError> {
        read_integer(src, "u16").map(Self::from_le_bytes)
    }
}

impl sealed::Sealed for u32 {}
impl CompartmentPod for u32 {
    const WIRE_SIZE: usize = core::mem::size_of::<Self>();

    fn write_le_bytes(&self, dst: &mut [u8]) -> Result<(), CompartmentError> {
        write_integer(dst, self.to_le_bytes(), "u32")
    }

    fn read_le_bytes(src: &[u8]) -> Result<Self, CompartmentError> {
        read_integer(src, "u32").map(Self::from_le_bytes)
    }
}

impl sealed::Sealed for u64 {}
impl CompartmentPod for u64 {
    const WIRE_SIZE: usize = core::mem::size_of::<Self>();

    fn write_le_bytes(&self, dst: &mut [u8]) -> Result<(), CompartmentError> {
        write_integer(dst, self.to_le_bytes(), "u64")
    }

    fn read_le_bytes(src: &[u8]) -> Result<Self, CompartmentError> {
        read_integer(src, "u64").map(Self::from_le_bytes)
    }
}

impl sealed::Sealed for i8 {}
impl CompartmentPod for i8 {
    const WIRE_SIZE: usize = core::mem::size_of::<Self>();

    fn write_le_bytes(&self, dst: &mut [u8]) -> Result<(), CompartmentError> {
        write_integer(dst, self.to_le_bytes(), "i8")
    }

    fn read_le_bytes(src: &[u8]) -> Result<Self, CompartmentError> {
        read_integer(src, "i8").map(Self::from_le_bytes)
    }
}

impl sealed::Sealed for i16 {}
impl CompartmentPod for i16 {
    const WIRE_SIZE: usize = core::mem::size_of::<Self>();

    fn write_le_bytes(&self, dst: &mut [u8]) -> Result<(), CompartmentError> {
        write_integer(dst, self.to_le_bytes(), "i16")
    }

    fn read_le_bytes(src: &[u8]) -> Result<Self, CompartmentError> {
        read_integer(src, "i16").map(Self::from_le_bytes)
    }
}

impl sealed::Sealed for i32 {}
impl CompartmentPod for i32 {
    const WIRE_SIZE: usize = core::mem::size_of::<Self>();

    fn write_le_bytes(&self, dst: &mut [u8]) -> Result<(), CompartmentError> {
        write_integer(dst, self.to_le_bytes(), "i32")
    }

    fn read_le_bytes(src: &[u8]) -> Result<Self, CompartmentError> {
        read_integer(src, "i32").map(Self::from_le_bytes)
    }
}

impl sealed::Sealed for i64 {}
impl CompartmentPod for i64 {
    const WIRE_SIZE: usize = core::mem::size_of::<Self>();

    fn write_le_bytes(&self, dst: &mut [u8]) -> Result<(), CompartmentError> {
        write_integer(dst, self.to_le_bytes(), "i64")
    }

    fn read_le_bytes(src: &[u8]) -> Result<Self, CompartmentError> {
        read_integer(src, "i64").map(Self::from_le_bytes)
    }
}

impl sealed::Sealed for bool {}
impl CompartmentPod for bool {
    const WIRE_SIZE: usize = 1;

    #[inline]
    fn write_le_bytes(&self, dst: &mut [u8]) -> Result<(), CompartmentError> {
        if dst.len() != 1 {
            return Err(CompartmentError::InvalidPodEncoding {
                type_name: "bool",
                detail: "destination slice length mismatch",
            });
        }
        let Some(first) = dst.first_mut() else {
            return Err(CompartmentError::InvalidPodEncoding {
                type_name: "bool",
                detail: "destination slice empty",
            });
        };
        *first = u8::from(*self);
        Ok(())
    }

    #[inline]
    fn read_le_bytes(src: &[u8]) -> Result<Self, CompartmentError> {
        let Some(&b) = src.first() else {
            return Err(CompartmentError::InvalidPodEncoding {
                type_name: "bool",
                detail: "source slice empty",
            });
        };
        if src.len() != 1 {
            return Err(CompartmentError::InvalidPodEncoding {
                type_name: "bool",
                detail: "source slice length mismatch",
            });
        }
        match b {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(CompartmentError::InvalidPodEncoding {
                type_name: "bool",
                detail: "compartment produced non-boolean byte (must be 0 or 1)",
            }),
        }
    }
}

impl<const N: usize> sealed::Sealed for [u8; N] {}
impl<const N: usize> CompartmentPod for [u8; N] {
    const WIRE_SIZE: usize = N;

    #[inline]
    fn write_le_bytes(&self, dst: &mut [u8]) -> Result<(), CompartmentError> {
        if dst.len() != N {
            return Err(CompartmentError::InvalidPodEncoding {
                type_name: "[u8; N]",
                detail: "destination slice length mismatch",
            });
        }
        dst.copy_from_slice(self);
        Ok(())
    }

    #[inline]
    fn read_le_bytes(src: &[u8]) -> Result<Self, CompartmentError> {
        src.try_into().map_err(|_| CompartmentError::InvalidPodEncoding {
            type_name: "[u8; N]",
            detail: "source slice length mismatch",
        })
    }
}

impl<const N: usize> sealed::Sealed for [u32; N] {}
impl<const N: usize> CompartmentPod for [u32; N] {
    const WIRE_SIZE: usize = N * 4;

    #[inline]
    fn write_le_bytes(&self, dst: &mut [u8]) -> Result<(), CompartmentError> {
        if dst.len() != Self::WIRE_SIZE {
            return Err(CompartmentError::InvalidPodEncoding {
                type_name: "[u32; N]",
                detail: "destination slice length mismatch",
            });
        }
        for (idx, word) in self.iter().enumerate() {
            let start = idx.saturating_mul(4);
            let end = start.saturating_add(4);
            let Some(chunk) = dst.get_mut(start..end) else {
                return Err(CompartmentError::InvalidPodEncoding {
                    type_name: "[u32; N]",
                    detail: "slice bounds mismatch",
                });
            };
            chunk.copy_from_slice(&word.to_le_bytes());
        }
        Ok(())
    }

    #[inline]
    fn read_le_bytes(src: &[u8]) -> Result<Self, CompartmentError> {
        if src.len() != Self::WIRE_SIZE {
            return Err(CompartmentError::InvalidPodEncoding {
                type_name: "[u32; N]",
                detail: "source slice length mismatch",
            });
        }
        let mut out = [0u32; N];
        for (idx, slot) in out.iter_mut().enumerate() {
            let start = idx.saturating_mul(4);
            let end = start.saturating_add(4);
            let Some(chunk) = src.get(start..end) else {
                return Err(CompartmentError::InvalidPodEncoding {
                    type_name: "[u32; N]",
                    detail: "slice bounds mismatch",
                });
            };
            let arr: [u8; 4] =
                chunk.try_into().map_err(|_| CompartmentError::InvalidPodEncoding {
                    type_name: "[u32; N]",
                    detail: "word slice length mismatch",
                })?;
            *slot = u32::from_le_bytes(arr);
        }
        Ok(out)
    }
}

/// Isolated `x26` base-relative flat memory slice owned by an [`SfiCompartment`].
/// Generations invalidate handles on reset within this memory. Handles are relative
/// coordinates, so the trusted adapter must never mix handles from different memories.
pub struct CompartmentMemory<const SLICE_LEN: usize> {
    slab: [u8; SLICE_LEN],
    cursor: u32,
    generation: u64,
    in_guest: bool,
}

impl<const SLICE_LEN: usize> CompartmentMemory<SLICE_LEN> {
    /// Allocate a zero-initialized `x26` linear slice.
    #[must_use]
    pub const fn new() -> Self {
        Self { slab: [0u8; SLICE_LEN], cursor: 0, generation: 1, in_guest: false }
    }

    /// Total byte capacity of this `x26` slice.
    #[inline]
    #[must_use]
    pub const fn slice_len(&self) -> usize {
        SLICE_LEN
    }

    /// Bytes currently allocated inside the slice.
    #[inline]
    #[must_use]
    pub const fn allocated_bytes(&self) -> u32 {
        self.cursor
    }

    /// Reset the slice cursor and wipe every byte to zero so no prior call's data lingers.
    pub fn reset_and_zeroize(&mut self) {
        zeroize_bytes(&mut self.slab);
        self.cursor = 0;
        self.generation = self.generation.saturating_add(1);
    }

    fn alloc_range(&mut self, len: usize) -> Result<CompartmentOffset, CompartmentError> {
        if self.generation == u64::MAX {
            return Err(CompartmentError::InvalidConfiguration {
                reason: "compartment allocation generation counter exhausted",
            });
        }
        let start = usize::try_from(self.cursor).unwrap_or(usize::MAX);
        let Some(end) = start.checked_add(len) else {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: self.cursor,
                len,
                slice_len: SLICE_LEN,
            });
        };
        if end > SLICE_LEN {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: self.cursor,
                len,
                slice_len: SLICE_LEN,
            });
        }
        let Ok(next_cursor) = u32::try_from(end) else {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: self.cursor,
                len,
                slice_len: SLICE_LEN,
            });
        };
        let off = CompartmentOffset {
            offset: self.cursor,
            generation: self.generation,
            empty: len == 0,
        };
        self.cursor = next_cursor;
        Ok(off)
    }

    /// Copy a [`CompartmentPod`] value BY VALUE into the compartment's `x26` slice.
    pub fn copy_in<T: CompartmentPod>(
        &mut self,
        value: T,
    ) -> Result<CompartmentSlot<T>, CompartmentError> {
        let offset = self.alloc_range(T::WIRE_SIZE)?;
        let start = offset.as_usize();
        let end = start.saturating_add(T::WIRE_SIZE);
        let Some(dst) = self.slab.get_mut(start..end) else {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: offset.as_u32(),
                len: T::WIRE_SIZE,
                slice_len: SLICE_LEN,
            });
        };
        value.write_le_bytes(dst)?;
        Ok(CompartmentSlot { offset, generation: self.generation, _ty: PhantomData })
    }

    /// Copy raw bytes by value into the compartment's `x26` slice.
    pub fn copy_in_bytes(&mut self, src: &[u8]) -> Result<CompartmentSlice, CompartmentError> {
        let Ok(len_u32) = u32::try_from(src.len()) else {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: self.cursor,
                len: src.len(),
                slice_len: SLICE_LEN,
            });
        };
        let offset = self.alloc_range(src.len())?;
        let start = offset.as_usize();
        let end = start.saturating_add(src.len());
        let Some(dst) = self.slab.get_mut(start..end) else {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: offset.as_u32(),
                len: src.len(),
                slice_len: SLICE_LEN,
            });
        };
        dst.copy_from_slice(src);
        Ok(CompartmentSlice { offset, len: len_u32, generation: self.generation })
    }

    /// Raw guest-side read during [`SfiCompartment::call_sandboxed`].
    /// Host callers must use [`Self::read_out`].
    pub fn guest_read<T: CompartmentPod>(
        &self,
        slot: CompartmentSlot<T>,
    ) -> Result<T, CompartmentError> {
        if !self.in_guest {
            return Err(CompartmentError::ForbiddenCrossing {
                kind: "raw guest read outside a sandboxed call",
            });
        }
        self.decode_slot(slot)
    }

    fn decode_slot<T: CompartmentPod>(
        &self,
        slot: CompartmentSlot<T>,
    ) -> Result<T, CompartmentError> {
        let allocated = usize::try_from(self.cursor).unwrap_or(usize::MAX);
        if slot.generation != self.generation {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: slot.offset.as_u32(),
                len: T::WIRE_SIZE,
                slice_len: allocated,
            });
        }
        let start = slot.offset.as_usize();
        let Some(end) = start.checked_add(T::WIRE_SIZE) else {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: slot.offset.as_u32(),
                len: T::WIRE_SIZE,
                slice_len: allocated,
            });
        };
        let Some(active) = self.slab.get(..allocated) else {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: slot.offset.as_u32(),
                len: T::WIRE_SIZE,
                slice_len: SLICE_LEN,
            });
        };
        let Some(src) = active.get(start..end) else {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: slot.offset.as_u32(),
                len: T::WIRE_SIZE,
                slice_len: allocated,
            });
        };
        T::read_le_bytes(src)
    }

    /// Guest-side mutation of a byte at a relative `x26` offset (bounds-checked against allocated
    /// slice prefix `[0, allocated_bytes)`).
    pub fn guest_write_byte(
        &mut self,
        offset: CompartmentOffset,
        value: u8,
    ) -> Result<(), CompartmentError> {
        let allocated = usize::try_from(self.cursor).unwrap_or(usize::MAX);
        if offset.empty || offset.generation != self.generation {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: offset.as_u32(),
                len: 1,
                slice_len: allocated,
            });
        }
        let idx = offset.as_usize();
        let Some(active) = self.slab.get_mut(..allocated) else {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: offset.as_u32(),
                len: 1,
                slice_len: SLICE_LEN,
            });
        };
        let Some(slot) = active.get_mut(idx) else {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: offset.as_u32(),
                len: 1,
                slice_len: allocated,
            });
        };
        *slot = value;
        Ok(())
    }

    /// Host-side read of a [`CompartmentPod`] crossing OUT of the compartment: ALWAYS arrives
    /// wrapped in [`Untrusted<T>`] tagged with [`TaintSource::SfiCompartment`].
    pub fn read_out<T: CompartmentPod>(
        &self,
        slot: CompartmentSlot<T>,
    ) -> Result<Untrusted<T>, CompartmentError> {
        let val = self.decode_slot(slot)?;
        Ok(Untrusted::from_boundary(val, TaintSource::SfiCompartment))
    }

    /// Host-side read of raw bytes crossing OUT of the compartment: ALWAYS arrives wrapped in
    /// [`Untrusted<&[u8]>`] tagged with [`TaintSource::SfiCompartment`].
    pub fn read_out_bytes(
        &self,
        slice: CompartmentSlice,
    ) -> Result<Untrusted<&[u8]>, CompartmentError> {
        let allocated = usize::try_from(self.cursor).unwrap_or(usize::MAX);
        let len = usize::try_from(slice.len).unwrap_or(usize::MAX);
        if slice.generation != self.generation {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: slice.offset.as_u32(),
                len,
                slice_len: allocated,
            });
        }
        let start = slice.offset.as_usize();
        let Some(end) = start.checked_add(len) else {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: slice.offset.as_u32(),
                len,
                slice_len: allocated,
            });
        };
        let Some(active) = self.slab.get(..allocated) else {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: slice.offset.as_u32(),
                len,
                slice_len: SLICE_LEN,
            });
        };
        let Some(bytes) = active.get(start..end) else {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: slice.offset.as_u32(),
                len,
                slice_len: allocated,
            });
        };
        Ok(Untrusted::from_boundary(bytes, TaintSource::SfiCompartment))
    }

    /// Host-side read of UTF-8 text crossing OUT of the compartment: ALWAYS arrives wrapped in
    /// [`Untrusted<&str>`] tagged with [`TaintSource::SfiCompartment`].
    pub fn read_out_utf8(
        &self,
        slice: CompartmentSlice,
    ) -> Result<Untrusted<&str>, CompartmentError> {
        let allocated = usize::try_from(self.cursor).unwrap_or(usize::MAX);
        let len = usize::try_from(slice.len).unwrap_or(usize::MAX);
        if slice.generation != self.generation {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: slice.offset.as_u32(),
                len,
                slice_len: allocated,
            });
        }
        let start = slice.offset.as_usize();
        let Some(end) = start.checked_add(len) else {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: slice.offset.as_u32(),
                len,
                slice_len: allocated,
            });
        };
        let Some(active) = self.slab.get(..allocated) else {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: slice.offset.as_u32(),
                len,
                slice_len: SLICE_LEN,
            });
        };
        let Some(bytes) = active.get(start..end) else {
            return Err(CompartmentError::SliceOutOfBounds {
                offset: slice.offset.as_u32(),
                len,
                slice_len: allocated,
            });
        };
        let text = core::str::from_utf8(bytes).map_err(|_| {
            CompartmentError::InvalidPodEncoding {
                type_name: "&str",
                detail: "compartment bytes were not valid UTF-8",
            }
        })?;
        Ok(Untrusted::from_boundary(text, TaintSource::SfiCompartment))
    }
}

impl<const SLICE_LEN: usize> Drop for CompartmentMemory<SLICE_LEN> {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.slab);
    }
}

impl<const SLICE_LEN: usize> Default for CompartmentMemory<SLICE_LEN> {
    fn default() -> Self {
        Self::new()
    }
}

/// Wipe both normal and exceptional exits, including unwinding through the host adapter.
struct GuestCall<'a, const N: usize>(&'a mut CompartmentMemory<N>);

impl<const N: usize> Drop for GuestCall<'_, N> {
    fn drop(&mut self) {
        self.0.in_guest = false;
        self.0.reset_and_zeroize();
    }
}

/// Typed RLBox-style Native SFI Compartment isolating C/FFI code behind a Lean-4-verified AArch64
/// `x26` base-relative slice.
#[must_use = "SfiCompartment holds a verified SFI sandbox instance"]
pub struct SfiCompartment<'code, const SLICE_LEN: usize> {
    verified_blob: VerifiedAarch64Blob<'code>,
    memory: CompartmentMemory<SLICE_LEN>,
    fuel_remaining: u64,
}

impl<'code, const SLICE_LEN: usize> SfiCompartment<'code, SLICE_LEN> {
    /// Construct a compartment from an already-verified [`VerifiedAarch64Blob`] proof token.
    pub fn new(
        verified_blob: VerifiedAarch64Blob<'code>,
        fuel_budget: u64,
    ) -> Result<Self, CompartmentError> {
        if !SLICE_LEN.is_power_of_two() || u32::try_from(SLICE_LEN).is_err() {
            return Err(CompartmentError::InvalidConfiguration {
                reason: "SLICE_LEN must be a nonzero power of two representable by the u32 cursor",
            });
        }
        if verified_blob.policy() == SfiVerifyPolicy::Uxtw4GiB {
            return Err(CompartmentError::InvalidConfiguration {
                reason: "Uxtw4GiB requires a full 4 GiB address space",
            });
        }
        if fuel_budget == 0 {
            return Err(CompartmentError::InvalidConfiguration {
                reason: "x27 fuel_budget must be non-zero",
            });
        }
        Ok(Self {
            verified_blob,
            memory: CompartmentMemory::new(),
            fuel_remaining: fuel_budget,
        })
    }

    /// Verify raw AArch64 machine words under `policy` via `blaze-sfi-verify` and instantiate the
    /// compartment. Refuses any unverified or unsafe machine code (e.g. `SVC`, unmasked loads).
    pub fn from_raw_aarch64(
        words: &'code [u32],
        policy: SfiVerifyPolicy,
        fuel_budget: u64,
    ) -> Result<Self, CompartmentError> {
        let verified =
            verify_aarch64_blob(words, policy).map_err(CompartmentError::SfiVerificationFailed)?;
        Self::new(verified, fuel_budget)
    }

    /// Access the verified AArch64 proof token backing this compartment.
    #[inline]
    #[must_use]
    pub const fn verified_blob(&self) -> VerifiedAarch64Blob<'code> {
        self.verified_blob
    }

    /// Remaining `x27` execution fuel budget.
    #[inline]
    #[must_use]
    pub const fn fuel_remaining(&self) -> u64 {
        self.fuel_remaining
    }

    /// Borrow the compartment's isolated `x26` slice memory.
    #[inline]
    #[must_use]
    pub const fn memory(&self) -> &CompartmentMemory<SLICE_LEN> {
        &self.memory
    }

    /// Mutably borrow the compartment's isolated `x26` slice memory.
    #[inline]
    pub fn memory_mut(&mut self) -> &mut CompartmentMemory<SLICE_LEN> {
        &mut self.memory
    }

    /// Invoke a trusted host adapter with fresh scratch memory, wiped again on exit.
    /// The adapter must retain the supplied memory in place and enforce execution
    /// metering. The verified blob does not constrain arbitrary Rust closure captures.
    /// - charges a nonzero `fuel_cost` against `x27` fuel,
    /// - copies `input: In` BY VALUE (`CompartmentPod` — zero host pointers or secrets),
    /// - runs `guest_fn` with access ONLY to `&mut CompartmentMemory<SLICE_LEN>` and the relative
    ///   `CompartmentSlot<In>`,
    /// - reads the output back wrapped in [`Untrusted<Out>`] (`TaintSource::SfiCompartment`).
    pub fn call_sandboxed<In, Out, F>(
        &mut self,
        input: In,
        fuel_cost: u64,
        guest_fn: F,
    ) -> Result<Untrusted<Out>, CompartmentError>
    where
        In: CompartmentPod,
        Out: CompartmentPod,
        F: FnOnce(
            &mut CompartmentMemory<SLICE_LEN>,
            CompartmentSlot<In>,
        ) -> Result<CompartmentSlot<Out>, CompartmentError>,
    {
        if fuel_cost == 0 {
            return Err(CompartmentError::InvalidConfiguration {
                reason: "x27 fuel_cost must be non-zero",
            });
        }
        if fuel_cost > self.fuel_remaining {
            return Err(CompartmentError::FuelExhausted {
                requested: fuel_cost,
                remaining: self.fuel_remaining,
            });
        }
        self.fuel_remaining -= fuel_cost;
        self.memory.reset_and_zeroize();
        let call = GuestCall(&mut self.memory);
        let in_slot = call.0.copy_in(input)?;
        call.0.in_guest = true;
        let out_slot = guest_fn(&mut *call.0, in_slot)?;
        call.0.read_out(out_slot)
    }

    /// Explicit runtime rejection helper for dynamic FFI descriptors attempting to pass a host
    /// pointer or secret across the compartment boundary.
    pub fn reject_non_pod_crossing(kind: &'static str) -> CompartmentError {
        CompartmentError::ForbiddenCrossing { kind }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::taint::slice_with_bounded_len;
    use blaze_sfi_verify::constants_gen::{
        AARCH64_BTI_C, AARCH64_MSR_SSBS_0, AARCH64_NOP, AARCH64_SVC_BITS,
    };

    const AARCH64_RET_X30: u32 = 0xD65F_03C0;

    /// Minimal Lean-4-verified AArch64 `Strict` blob: `bti c; msr ssbs, #0; nop; ret`.
    const VALID_STRICT_BLOB: [u32; 4] =
        [AARCH64_BTI_C, AARCH64_MSR_SSBS_0, AARCH64_NOP, AARCH64_RET_X30];

    /// Hostile AArch64 blob attempting a raw kernel `svc #0` syscall.
    const HOSTILE_SVC_BLOB: [u32; 4] =
        [AARCH64_BTI_C, AARCH64_MSR_SSBS_0, AARCH64_SVC_BITS, AARCH64_RET_X30];

    #[test]
    fn unverified_svc_blob_is_refused_loudly() {
        let res = SfiCompartment::<256>::from_raw_aarch64(
            &HOSTILE_SVC_BLOB,
            SfiVerifyPolicy::Strict,
            1000,
        );
        assert!(matches!(res, Err(CompartmentError::SfiVerificationFailed(_))));
    }

    #[test]
    fn compartment_output_arrives_untrusted_and_requires_validation() {
        let mut comp = SfiCompartment::<256>::from_raw_aarch64(
            &VALID_STRICT_BLOB,
            SfiVerifyPolicy::Strict,
            1000,
        )
        .expect("verified SFI blob constructs compartment");

        // Compromise simulation: guest returns an adversarial length 999_999 for a 16-byte host buffer.
        let hostile_len: Untrusted<u32> = comp
            .call_sandboxed(4u32, 10, |mem, _in_slot| mem.copy_in(999_999u32))
            .expect("sandboxed call completes");
        assert_eq!(hostile_len.source(), TaintSource::SfiCompartment);

        let host_buf = [0xAAu8; 16];
        // Validation gate rejects the out-of-bounds length before it can ever index `host_buf`.
        assert!(hostile_len.validate_bounded_len(host_buf.len()).is_err());

        // Legitimate guest call: doubles input `4u32 -> 8u32`, passes bounded validation, slices cleanly.
        let ok_len: Untrusted<u32> = comp
            .call_sandboxed(4u32, 10, |mem, in_slot| {
                let v = mem.guest_read(in_slot)?;
                mem.copy_in(v.saturating_mul(2))
            })
            .expect("sandboxed call completes");
        let sanitized_len = ok_len
            .validate_bounded_len(host_buf.len())
            .expect("8 <= 16 passes validation gate");
        let sliced = slice_with_bounded_len(&host_buf, sanitized_len).expect("safe host slice");
        assert_eq!(sliced.len(), 8);
        assert_eq!(comp.fuel_remaining(), 980);
    }

    #[test]
    fn compartment_rejects_corrupt_bool_out_of_bounds_and_fuel_exhaustion() {
        let mut comp = SfiCompartment::<32>::from_raw_aarch64(
            &VALID_STRICT_BLOB,
            SfiVerifyPolicy::Strict,
            25,
        )
        .expect("verified compartment");

        // Corrupt bool byte `0x02` written by malicious C code inside the x26 slice is rejected.
        let slot = comp.memory_mut().copy_in(false).expect("copy in bool");
        comp.memory_mut()
            .guest_write_byte(slot.offset(), 2)
            .expect("guest corrupts byte");
        assert!(matches!(
            comp.memory().read_out(slot),
            Err(CompartmentError::InvalidPodEncoding { type_name: "bool", .. })
        ));

        // Copying more bytes than SLICE_LEN fails loudly with SliceOutOfBounds.
        assert!(matches!(
            comp.memory_mut().copy_in([0u8; 64]),
            Err(CompartmentError::SliceOutOfBounds { .. })
        ));

        // Exceeding x27 fuel budget fails loudly with FuelExhausted.
        assert!(matches!(
            comp.call_sandboxed(1u32, 100, |_mem, s| Ok(s)),
            Err(CompartmentError::FuelExhausted { requested: 100, remaining: 25 })
        ));
        assert!(comp.call_sandboxed(1u32, 25, |_mem, s| Ok(s)).is_ok());
        assert_eq!(comp.fuel_remaining(), 0);
        let allocated = comp.memory().allocated_bytes();
        assert!(matches!(
            comp.call_sandboxed(1u32, 0, |_mem, s| Ok(s)),
            Err(CompartmentError::InvalidConfiguration { .. })
        ));
        assert_eq!(comp.memory().allocated_bytes(), allocated);
    }

    #[test]
    fn compartment_utf8_output_cannot_bypass_path_jail() {
        let mut comp = SfiCompartment::<128>::from_raw_aarch64(
            &VALID_STRICT_BLOB,
            SfiVerifyPolicy::Strict,
            500,
        )
        .expect("verified compartment");
        let slice = comp
            .memory_mut()
            .copy_in_bytes(b"../../etc/passwd")
            .expect("copy guest bytes");
        let tainted_path = comp.memory().read_out_utf8(slice).expect("utf8 out");
        assert_eq!(tainted_path.source(), TaintSource::SfiCompartment);
        assert!(tainted_path.validate_rel_path().is_err());

        // Explicit compile-time negative witness: only `CompartmentPod` types satisfy `assert_pod`.
        fn assert_pod<T: CompartmentPod>() {}
        assert_pod::<u8>();
        assert_pod::<u16>();
        assert_pod::<u32>();
        assert_pod::<u64>();
        assert_pod::<i8>();
        assert_pod::<i16>();
        assert_pod::<i32>();
        assert_pod::<i64>();
        assert_pod::<bool>();
        assert_pod::<[u8; 16]>();
        assert_pod::<[u32; 4]>();
        // Note: `*const u8`, `&u8`, `usize`, and `blaze_pqc::ct::Secret<[u8; 32]>` do NOT
        // implement `CompartmentPod` (sealed trait) and are rejected at compile time.

        assert!(matches!(
            SfiCompartment::<128>::reject_non_pod_crossing("host-pointer"),
            CompartmentError::ForbiddenCrossing { kind: "host-pointer" }
        ));
        comp.memory_mut().reset_and_zeroize();
        assert_eq!(comp.memory().allocated_bytes(), 0);
        // Stale handles from before reset_and_zeroize must be rejected loudly,
        // even after the same byte range is reallocated in a new generation.
        assert!(matches!(
            comp.memory().read_out_utf8(slice),
            Err(CompartmentError::SliceOutOfBounds { slice_len: 0, .. })
        ));
        assert!(matches!(
            comp.memory_mut().guest_write_byte(slice.offset(), 0x41),
            Err(CompartmentError::SliceOutOfBounds { slice_len: 0, .. })
        ));
        let fresh_slice = comp
            .memory_mut()
            .copy_in_bytes(b"fresh/clean/file")
            .expect("reallocate same range in new generation");
        assert!(matches!(
            comp.memory().read_out_utf8(slice),
            Err(CompartmentError::SliceOutOfBounds { .. })
        ));
        assert!(matches!(
            comp.memory().read_out_bytes(slice),
            Err(CompartmentError::SliceOutOfBounds { .. })
        ));
        assert!(matches!(
            comp.memory_mut().guest_write_byte(slice.offset(), 0x41),
            Err(CompartmentError::SliceOutOfBounds { .. })
        ));
        let fresh_out = comp.memory().read_out_utf8(fresh_slice).expect("fresh slice valid");
        assert!(fresh_out.validate_rel_path().is_ok());
    }
}

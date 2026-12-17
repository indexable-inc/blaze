//! Deterministic reference execution of verified LIR.
#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::num::NonZeroU8;
use core::ops::Range;

use blaze_ids::b3;
use blaze_own::cap::{BTreeMap, Vec};
use blaze_own::{Alloc, DropWith};

use crate::arith::{self, float, mask as width_mask, sext as sign_extend};
use crate::func::{DataId, MemAttrsRec, RefId, RefKind, SigId};
use crate::guard_vec;
use crate::op::Target;
use crate::ty::{Form, Scalar};
use crate::{Block, Flags, Op, Ty, Value, View};

/// Compound rows belong to the defining body. By-value aggregates require a private copy.
pub(crate) fn same_sig(a: crate::func::Sig<'_>, b: crate::func::Sig<'_>) -> Result<bool, &'static str> {
    if a.conv != b.conv || a.bits != b.bits || a.params.len() != b.params.len() || a.rets.len() != b.rets.len() {
        return Ok(false);
    }
    for (x, y) in a.params.iter().chain(a.rets).zip(b.params.iter().chain(b.rets)) {
        if Ty(x.ty).compound_row().is_some() || Ty(y.ty).compound_row().is_some() {
            return Err("a signature of a compound type compared across bodies");
        }
        if x.ty != y.ty || x.ext != y.ext || x.kind != y.kind {
            return Ok(false);
        }
        if x.kind == crate::func::ParamKind::Byval.to_byte() {
            return Err("a by-value aggregate requiring a separate argument copy");
        }
    }
    Ok(true)
}

/// Resolve a direct call in the caller's local reference table.
pub trait CalleeProvider {
    fn lookup_callee_from(&self, caller: View<'_>, id: RefId) -> Option<View<'_>>;
}

pub struct NoCallees;

impl CalleeProvider for NoCallees {
    fn lookup_callee_from(&self, _caller: View<'_>, _id: RefId) -> Option<View<'_>> {
        None
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AllocId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ByteState {
    Uninit,
    Init,
    Poison,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UbKind {
    DanglingPointer,
    Uninitialized,
    PoisonedByte,
    OutOfBoundsPtrAdd,
    SignedOverflow,
    UnsignedOverflow,
    InexactOp,
    ZeroViolation,
    ShiftOutOfRange,
    FloatToIntOutOfRange,
    DisjointViolation,
    OverlappingMemcpy,
    OverlappingSliceAlias,
    AssumedFalse,
    MisalignedAccess,
    ReadonlyWrite,
    Unreachable,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SimVal {
    Scalar(u128),
    Ptr { alloc: u32, offset: i64 },
    Vec { bytes: [u8; 32], init_mask: u32, ty: Ty },
    Uninit,
    Poison(UbKind),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvalOutcome {
    Returned([u128; 2], usize),
    ReturnedValues([SimVal; 2], usize),
    Trapped(u32),
    ArithTrap,
    UndefinedBehavior(UbKind),
    OutOfBounds,
    OutOfFuel,
    EvalFailed(&'static str),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvalReport {
    pub outcome: EvalOutcome,
    pub memory_digest: [u8; 32],
    /// Number of bytes written, counting repeated writes.
    pub mem_writes: u64,
    pub steps_executed: u64,
    pub vec_ops_executed: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InterpConfig {
    pub max_steps: u64,
    /// Maximum number of suspended callers. Entry has depth zero. Tail calls
    /// replace the current frame and still consume the shared step budget.
    pub max_call_depth: u32,
    /// Trap on ordinary integer overflow in addition to checking explicit promises.
    pub strict_overflow_traps: bool,
    pub check_slice_aliasing: bool,
}

impl Default for InterpConfig {
    fn default() -> Self {
        Self {
            max_steps: 250_000,
            max_call_depth: 16,
            strict_overflow_traps: false,
            check_slice_aliasing: true,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PointerByte {
    offset: i64,
    alloc: u32,
    byte: u8,
    // A stored pointer always has width. Zero encodes absent provenance.
    width: NonZeroU8,
}

#[cfg(not(mblaze))]
const _: () = assert!(core::mem::size_of::<Option<PointerByte>>() == 16);

struct Buffer {
    base: u64,
    bytes: Vec<u8>,
    states: Vec<ByteState>,
    provenance: Vec<Option<PointerByte>>,
    alive: bool,
    readonly: bool,
    is_stack_slot: bool,
    is_static_data: bool,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<Buffer>() <= 88);

struct ExclusiveSlice {
    alloc: AllocId,
    range: Range<usize>,
    active: bool,
}

pub struct SliceAliasTracker {
    slices: Vec<ExclusiveSlice>,
}

fn overlaps(a: &Range<usize>, b: &Range<usize>) -> bool {
    !a.is_empty() && !b.is_empty() && a.start < b.end && b.start < a.end
}

impl SliceAliasTracker {
    fn check_aliases(&self, alloc: Alloc<'_>) -> Result<(), EvalOutcome> {
        // Tokens index the registration order. Sort only a temporary index of live ranges.
        let mut active = guard_vec(Vec::new(), alloc);
        for slice in self.slices.iter() {
            if slice.active && !slice.range.is_empty() {
                let Ok(_) = active.try_push((slice.alloc.0, slice.range.start, slice.range.end)) else {
                    return Err(EvalOutcome::EvalFailed("alias index allocation failed"));
                };
            }
        }
        active.as_mut_slice().sort_unstable();
        if active.as_slice().windows(2).any(|p| matches!(p, [a, b] if a.0 == b.0 && b.1 < a.2)) {
            return Err(ub(UbKind::OverlappingSliceAlias));
        }
        Ok(())
    }
}

/// Simulated allocations. Use the same allocator for allocation, execution and cleanup.
pub struct EvalMem {
    bufs: Vec<Buffer>,
    aliases: SliceAliasTracker,
    writes: u64,
    // External seeding has an infallible API. Retain any failure for frame entry.
    next_base: Result<u64, EvalOutcome>,
}

impl EvalMem {
    pub const fn new() -> Self {
        Self {
            bufs: Vec::new(),
            aliases: SliceAliasTracker { slices: Vec::new() },
            writes: 0,
            next_base: Ok(0x0001_0000),
        }
    }

    fn allocate(
        &mut self, len: usize, state: ByteState, readonly: bool, align: u8, ptr_bits: u32, alloc: Alloc<'_>,
    ) -> Result<AllocId, EvalOutcome> {
        // u32::MAX is reserved for pointers without provenance.
        let Ok(raw_id) = u32::try_from(self.bufs.len()) else {
            return Err(EvalOutcome::EvalFailed("allocation ID space exhausted"));
        };
        if raw_id == u32::MAX {
            return Err(EvalOutcome::EvalFailed("allocation ID space exhausted"));
        }
        let id = AllocId(raw_id);
        let exhausted = EvalOutcome::EvalFailed("synthetic address space exhausted");
        let alignment = 1u64.checked_shl(u32::from(align)).ok_or(exhausted)?;
        let next = self.next_base?;
        let rem = next.checked_rem(alignment).ok_or(exhausted)?;
        let base = if rem == 0 {
            next
        } else {
            next.checked_add(alignment - rem).ok_or(exhausted)?
        };
        let end = base.checked_add(crate::size64(len).max(1)).ok_or(exhausted)?;
        if u128::from(end) > width_mask(ptr_bits) {
            return Err(exhausted);
        }
        with alloc = alloc {
            let Ok(_) = self.bufs.try_reserve(1) else {
                return Err(EvalOutcome::EvalFailed("allocation table exhausted"));
            };
            let Ok(bytes) = Vec::try_from_elem(0, len) else {
                return Err(EvalOutcome::EvalFailed("allocation bytes exhausted"));
            };
            let bytes = guard_vec(bytes, alloc);
            let Ok(states) = Vec::try_from_elem(state, len) else {
                return Err(EvalOutcome::EvalFailed("byte states exhausted"));
            };
            let states = guard_vec(states, alloc);
            let Ok(provenance) = Vec::try_from_elem(None, len) else {
                return Err(EvalOutcome::EvalFailed("pointer provenance exhausted"));
            };
            self.bufs.push(Buffer {
                base,
                alive: true,
                bytes: bytes.into_inner(),
                states: states.into_inner(),
                provenance,
                readonly,
                is_stack_slot: false,
                is_static_data: false,
            });
        }
        self.next_base = Ok(end);
        Ok(id)
    }

    fn check_layout(&self, ptr_bits: u32) -> Result<(), EvalOutcome> {
        if u128::from(self.next_base?) > width_mask(ptr_bits) {
            return Err(EvalOutcome::EvalFailed("synthetic address space exhausted"));
        }
        Ok(())
    }

    fn seed(&mut self, len: usize, state: ByteState, readonly: bool, align: u8, alloc: Alloc<'_>) -> AllocId {
        // The guest pointer width is unknown until frame entry.
        match self.allocate(len, state, readonly, align, 64, alloc) {
            Ok(id) => id,
            Err(error) => {
                self.next_base = Err(error);
                AllocId(u32::MAX)
            }
        }
    }

    /// Allocation failure reserves no buffer and returns u32::MAX. Evaluation reports the cause.
    pub fn alloc_buf(&mut self, len: usize, alloc: Alloc<'_>) -> u32 {
        self.seed(len, ByteState::Init, false, 16, alloc).0
    }

    pub fn alloc_bytes(&mut self, bytes: &[u8], readonly: bool, align: u8, alloc: Alloc<'_>) -> AllocId {
        self.alloc_bytes_with_state(bytes, ByteState::Init, readonly, align, alloc)
    }

    /// Seed external memory. Alignment is a base-two exponent. Failure follows `alloc_buf`.
    pub fn alloc_bytes_with_state(
        &mut self, bytes: &[u8], state: ByteState, readonly: bool, align: u8, alloc: Alloc<'_>,
    ) -> AllocId {
        let id = self.seed(bytes.len(), state, readonly, align, alloc);
        if let Some(buf) = self.bufs.as_mut_slice().get_mut(crate::index(id.0)) {
            buf.bytes.as_mut_slice().copy_from_slice(bytes);
        }
        id
    }

    pub fn bytes(&self, id: AllocId) -> Option<&[u8]> {
        let buf = self.bufs.get(crate::index(id.0))?;
        buf.alive.then_some(buf.bytes.as_slice())
    }

    pub fn register_exclusive_slice(
        &mut self,
        id: AllocId,
        offset: usize,
        len: usize,
        alloc: Alloc<'_>,
    ) -> Result<usize, EvalOutcome> {
        let offset = bounded(i64::try_from(offset))?;
        let range = self.range(id.0, offset, len, 0, true)?;
        let token = self.aliases.slices.len();
        with alloc = alloc {
            let Ok(_) = self.aliases.slices.try_push(ExclusiveSlice { alloc: id, range, active: true }) else {
                return Err(EvalOutcome::EvalFailed("slice registration allocation failed"));
            };
        }
        Ok(token)
    }

    pub fn release_exclusive_slice(&mut self, token: usize) {
        if let Some(slice) = self.aliases.slices.get_mut(token) {
            slice.active = false;
        }
    }

    fn range(
        &self, id: u32, offset: i64, len: usize, align: u8, write: bool,
    ) -> Result<Range<usize>, EvalOutcome> {
        let buf = self.bufs.get(crate::index(id)).filter(|b| b.alive)
            .ok_or(ub(UbKind::DanglingPointer))?;
        let start = bounded(usize::try_from(offset))?;
        let end = start.checked_add(len).filter(|&end| end <= buf.bytes.len())
            .ok_or(EvalOutcome::OutOfBounds)?;
        if self.ptr_addr(id, offset).trailing_zeros() < u32::from(align) {
            return Err(ub(UbKind::MisalignedAccess));
        }
        if write && buf.readonly && len != 0 {
            return Err(ub(UbKind::ReadonlyWrite));
        }
        Ok(start..end)
    }

    fn bulk_range(
        &self, id: u32, offset: i64, len: usize, align: u8, write: bool, ptr_bits: u32,
    ) -> Result<Range<usize>, EvalOutcome> {
        if len != 0 {
            return self.range(id, offset, len, align, write);
        }
        // An empty operation touches no allocation, including for a null pointer.
        // The explicit alignment promise still applies to the address.
        let address = u128::from(self.ptr_addr(id, offset)) & width_mask(ptr_bits);
        if address.trailing_zeros() < u32::from(align) {
            return Err(ub(UbKind::MisalignedAccess));
        }
        Ok(0..0)
    }

    fn digest(&self, volatile_digest: [u8; 32]) -> [u8; 32] {
        let mut hash = b3::Hasher::new();
        for (i, buf) in self.bufs.iter().enumerate().filter(|(_, b)| b.alive && !b.is_static_data) {
            hash.update(&crate::size64(i).to_le_bytes());
            hash.update(&crate::size64(buf.bytes.len()).to_le_bytes());
            buf.hash_bytes(&mut hash, &(0..buf.bytes.len()));
        }
        hash.update(&volatile_digest);
        hash.finalize()
    }
}

impl Default for EvalMem {
    fn default() -> Self {
        Self::new()
    }
}

impl<'a> DropWith<Alloc<'a>> for EvalMem {
    fn drop_with(mut self, alloc: Alloc<'a>) {
        while let Some(buf) = self.bufs.pop() {
            buf.bytes.drop_with(alloc);
            buf.states.drop_with(alloc);
            buf.provenance.drop_with(alloc);
        }
        self.bufs.drop_with(alloc);
        self.aliases.slices.drop_with(alloc);
    }
}

fn ub(kind: UbKind) -> EvalOutcome {
    EvalOutcome::UndefinedBehavior(kind)
}

fn scalar(value: SimVal) -> Result<u128, EvalOutcome> {
    match value {
        SimVal::Scalar(bits) => Ok(bits),
        SimVal::Uninit => Err(ub(UbKind::Uninitialized)),
        SimVal::Poison(kind) => Err(ub(kind)),
        SimVal::Ptr { .. } | SimVal::Vec { .. } => Err(EvalOutcome::EvalFailed("expected scalar")),
    }
}

fn pointer(value: SimVal) -> Result<(u32, i64), EvalOutcome> {
    match value {
        SimVal::Ptr { alloc, offset } => Ok((alloc, offset)),
        SimVal::Uninit => Err(ub(UbKind::Uninitialized)),
        SimVal::Poison(kind) => Err(ub(kind)),
        SimVal::Scalar(_) | SimVal::Vec { .. } => Err(EvalOutcome::EvalFailed("expected pointer")),
    }
}

impl Buffer {
    fn kill(&mut self, alloc: Alloc<'_>) {
        self.alive = false;
        with alloc = alloc {
            self.bytes.clear_and_free();
            self.states.clear_and_free();
            self.provenance.clear_and_free();
        }
    }

    fn hash_bytes(&self, hash: &mut b3::Hasher, range: &Range<usize>) {
        for ((&state, &byte), &tag) in self.states.iter().zip(self.bytes.iter())
            .zip(self.provenance.iter()).skip(range.start).take(range.len())
        {
            match state {
                ByteState::Uninit => {
                    hash.update(&[0]);
                }
                ByteState::Poison => {
                    hash.update(&[2]);
                }
                ByteState::Init => {
                    hash.update(&[1, byte, u8::from(tag.is_some())]);
                    if let Some(p) = tag {
                        hash.update(&p.alloc.to_le_bytes());
                        hash.update(&p.offset.to_le_bytes());
                        hash.update(&[p.byte, p.width.get()]);
                    }
                }
            }
        }
    }
}

fn check_byte_states<const N: usize>(ranges: [&[ByteState]; N]) -> Result<(), EvalOutcome> {
    if ranges.iter().any(|states| states.contains(&ByteState::Poison)) {
        return Err(ub(UbKind::PoisonedByte));
    }
    if ranges.iter().any(|states| states.contains(&ByteState::Uninit)) {
        return Err(ub(UbKind::Uninitialized));
    }
    Ok(())
}

fn byte_mask(len: usize) -> u32 {
    match u32::try_from(len) {
        Ok(n @ 0..=31) => (1u32 << n) - 1,
        Ok(32..) | Err(_) => u32::MAX,
    }
}

fn read_bits(bytes: &[u8], start: usize, width: u32) -> Result<u128, EvalOutcome> {
    if width > 128 {
        return Err(EvalOutcome::OutOfBounds);
    }
    let end = start.checked_add(crate::index(width)).ok_or(EvalOutcome::OutOfBounds)?;
    if start % 8 == 0 && width % 8 == 0 {
        let mut raw = [0; 16];
        let src = bytes.get(start / 8..end / 8).ok_or(EvalOutcome::OutOfBounds)?;
        raw.get_mut(..src.len()).ok_or(EvalOutcome::OutOfBounds)?.copy_from_slice(src);
        return Ok(u128::from_le_bytes(raw));
    }
    let mut acc = 0;
    for i in (start..end).rev() {
        let byte = *bytes.get(i / 8).ok_or(EvalOutcome::OutOfBounds)?;
        acc = (acc << 1) | u128::from((byte >> (i % 8)) & 1);
    }
    Ok(acc)
}

fn write_bits(bytes: &mut [u8], start: usize, width: u32, value: u128) -> Result<(), EvalOutcome> {
    if width > 128 {
        return Err(EvalOutcome::OutOfBounds);
    }
    let end = start.checked_add(crate::index(width)).ok_or(EvalOutcome::OutOfBounds)?;
    if start % 8 == 0 && width % 8 == 0 {
        let dst = bytes.get_mut(start / 8..end / 8).ok_or(EvalOutcome::OutOfBounds)?;
        dst.copy_from_slice(value.to_le_bytes().get(..dst.len()).ok_or(EvalOutcome::OutOfBounds)?);
        return Ok(());
    }
    for (bit, i) in (start..end).enumerate() {
        let mask = 1 << (i % 8);
        let byte = bytes.get_mut(i / 8).ok_or(EvalOutcome::OutOfBounds)?;
        *byte = (*byte & !mask) | (u8::from((value >> bit) & 1 != 0) << (i % 8));
    }
    Ok(())
}

fn lane(value: SimVal, index: usize, width: u32) -> Result<u128, EvalOutcome> {
    if let SimVal::Vec { bytes, init_mask, .. } = value {
        if !(1..=128).contains(&width) || index >= 256 / crate::index(width) {
            return Err(EvalOutcome::EvalFailed("unsupported vector lane"));
        }
        let start = index * crate::index(width);
        let end = start + crate::index(width);
        let mask = byte_mask(crate::arith::ceil_div_usize(end, 8)) & !byte_mask(start / 8);
        if mask & !init_mask != 0 {
            return Err(ub(UbKind::Uninitialized));
        }
        read_bits(&bytes, start, width)
    } else {
        scalar(value)
    }
}

fn vector_shape(ty: Ty, ptr_bits: u32) -> Result<(usize, u32), EvalOutcome> {
    let width = ty.lane().bits(ptr_bits);
    if ty.form() != Form::Vector || ty.is_ptr() || ty.is_handle()
        || ty.bits(ptr_bits) > 256 || !(1..=128).contains(&width)
    {
        return Err(EvalOutcome::EvalFailed("unsupported vector shape"));
    }
    Ok((crate::index(ty.lanes()), width))
}

fn map_lanes(
    ty: Ty, ptr_bits: u32, mut f: impl FnMut(usize) -> Result<u128, EvalOutcome>,
) -> Result<SimVal, EvalOutcome> {
    if !ty.is_vector() {
        return f(0).map(SimVal::Scalar);
    }
    let (lanes, width) = vector_shape(ty, ptr_bits)?;
    let mut bytes = [0; 32];
    for i in 0..lanes {
        write_bits(&mut bytes, i * crate::index(width), width, f(i)?)?;
    }
    let init_mask = byte_mask(crate::arith::ceil_div_usize(lanes * crate::index(width), 8));
    Ok(SimVal::Vec { bytes, init_mask, ty })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IntError {
    Trap(arith::Trap),
    Promise(UbKind),
    StrictOverflow,
    InvalidOperation,
}

impl From<IntError> for EvalOutcome {
    fn from(error: IntError) -> Self {
        match error {
            IntError::Trap(_) | IntError::StrictOverflow => EvalOutcome::ArithTrap,
            IntError::Promise(kind) => ub(kind),
            IntError::InvalidOperation => EvalOutcome::EvalFailed("invalid integer operation or width"),
        }
    }
}

pub(crate) fn int_bin(
    op: Op, flags: Flags, a: u128, b: u128, width: u32, strict: bool,
) -> Result<u128, IntError> {
    if !(1..=128).contains(&width) {
        return Err(IntError::InvalidOperation);
    }
    let mask = width_mask(width);
    let (a, b) = (a & mask, b & mask);
    let binary = |op| arith::binary(op, a, b, width)
        .map_err(|trap| trap.map_or(IntError::InvalidOperation, IntError::Trap));
    // Promises only change which inputs are defined. Keep the actual arithmetic in arith.
    if flags != Flags::NONE || strict {
        let check = |signed, unsigned| {
            let so = (strict || flags.contains(Flags::NSW))
                && arith::overflow(signed, a, b, width).ok_or(IntError::InvalidOperation)?.1;
            let uo = (strict || flags.contains(Flags::NUW))
                && arith::overflow(unsigned, a, b, width).ok_or(IntError::InvalidOperation)?.1;
            if so && flags.contains(Flags::NSW) {
                return Err(IntError::Promise(UbKind::SignedOverflow));
            }
            if uo && flags.contains(Flags::NUW) {
                return Err(IntError::Promise(UbKind::UnsignedOverflow));
            }
            if so || uo {
                return Err(IntError::StrictOverflow);
            }
            Ok(())
        };
        if op == Op::Add {
            check(Op::SaddOverflow, Op::UaddOverflow)?;
        } else if op == Op::Sub {
            check(Op::SsubOverflow, Op::UsubOverflow)?;
        } else if op == Op::Mul {
            check(Op::SmulOverflow, Op::UmulOverflow)?;
        } else if matches!(op, Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem) {
            if b == 0 && flags.contains(Flags::NONZERO) {
                return Err(IntError::Promise(UbKind::ZeroViolation));
            }
            if matches!(op, Op::Sdiv | Op::Srem) && flags.contains(Flags::NSW)
                && a == 1 << (width - 1) && b == mask
            {
                return Err(IntError::Promise(UbKind::SignedOverflow));
            }
            if flags.contains(Flags::EXACT) {
                let rem = if op == Op::Sdiv { Op::Srem } else { Op::Urem };
                if binary(rem)? != 0 {
                    return Err(IntError::Promise(UbKind::InexactOp));
                }
            }
        } else if op == Op::Or && flags.contains(Flags::DISJOINT) && a & b != 0 {
            return Err(IntError::Promise(UbKind::DisjointViolation));
        } else if matches!(op, Op::Shl | Op::Lshr | Op::Ashr) {
            if flags.contains(Flags::IN_RANGE) && b >= u128::from(width) {
                return Err(IntError::Promise(UbKind::ShiftOutOfRange));
            }
            let Ok(n) = u32::try_from(b % u128::from(width)) else {
                return Err(IntError::InvalidOperation);
            };
            if op == Op::Shl {
                if flags.contains(Flags::NUW) && a > mask >> n {
                    return Err(IntError::Promise(UbKind::UnsignedOverflow));
                }
                if flags.contains(Flags::NSW) && sign_extend(a << n, width) >> n != sign_extend(a, width) {
                    return Err(IntError::Promise(UbKind::SignedOverflow));
                }
            } else if flags.contains(Flags::EXACT) && a & width_mask(n) != 0 {
                return Err(IntError::Promise(UbKind::InexactOp));
            }
        }
    }
    binary(op)
}

pub(crate) fn int_unary(op: Op, flags: Flags, a: u128, width: u32, strict: bool) -> Result<u128, IntError> {
    if !(1..=128).contains(&width) {
        return Err(IntError::InvalidOperation);
    }
    let a = a & width_mask(width);
    if op == Op::Neg && a == 1 << (width - 1) {
        if flags.contains(Flags::NSW) {
            return Err(IntError::Promise(UbKind::SignedOverflow));
        }
        if strict {
            return Err(IntError::StrictOverflow);
        }
    }
    if matches!(op, Op::Clz | Op::Ctz) && a == 0 && flags.contains(Flags::NONZERO) {
        return Err(IntError::Promise(UbKind::ZeroViolation));
    }
    arith::unary(op, a, width).ok_or(IntError::InvalidOperation)
}

// The entry view and provider borrow their columns for the duration of this run.
// Use their identities solely as keys, never as simulated addresses or for dereference.
type DataBuffers = BTreeMap<(*const u8, *const crate::func::DataRec), u32>;

fn bounded<T>(result: Result<T, core::num::TryFromIntError>) -> Result<T, EvalOutcome> {
    match result {
        Ok(value) => Ok(value),
        Err(_) => Err(EvalOutcome::OutOfBounds),
    }
}

fn pointer_offset(raw: u128, width: u32) -> Result<i64, EvalOutcome> {
    bounded(i64::try_from(sign_extend(raw, width)))
}

impl EvalMem {
    fn ptr_addr(&self, id: u32, offset: i64) -> u64 {
        let base = self.bufs.get(crate::index(id)).map_or(0, |buf| buf.base);
        base.wrapping_add(u64::from_ne_bytes(offset.to_ne_bytes()))
    }

    fn ptr_offset(
        &self, id: u32, offset: i64, delta: i128, ptr_bits: u32, flags: Flags,
    ) -> Result<i64, EvalOutcome> {
        let start = i128::from(offset);
        if flags.contains(Flags::INBOUNDS) && delta != 0 {
            if sign_extend(u128::from_ne_bytes(delta.to_ne_bytes()), ptr_bits) != delta {
                return Err(ub(UbKind::OutOfBoundsPtrAdd));
            }
            let buf = self.bufs.get(crate::index(id)).filter(|b| b.alive)
                .ok_or(ub(UbKind::DanglingPointer))?;
            let bounds = 0..=i128::from(crate::size64(buf.bytes.len()));
            if !bounds.contains(&start) || !start.checked_add(delta).is_some_and(|end| bounds.contains(&end)) {
                return Err(ub(UbKind::OutOfBoundsPtrAdd));
            }
        }
        pointer_offset(u128::from_ne_bytes(start.wrapping_add(delta).to_ne_bytes()), ptr_bits)
    }

    fn queue_data(
        &mut self, view: View<'_>, reference: RefId, data_bufs: &mut DataBuffers,
        pending: &mut Vec<(DataId, u32)>, alloc: Alloc<'_>,
    ) -> Result<u32, EvalOutcome> {
        let reference = view.reference(reference);
        if RefKind::from_word(reference.kind) != Some(RefKind::Data) {
            return Err(EvalOutcome::EvalFailed("unsupported data relocation target"));
        }
        let data = DataId(reference.place);
        let record = view.datas.get(data.index()).ok_or(EvalOutcome::EvalFailed("missing data record"))?;
        let key: (*const u8, *const crate::func::DataRec) = (view.ops.as_ptr(), record);
        if let Some(&id) = data_bufs.get(&key) {
            return Ok(id);
        }
        if !view.data_positions_of(data).is_empty() {
            return Err(EvalOutcome::EvalFailed("data requires source position placement"));
        }
        let bytes = view.data_bytes_of(data);
        let Ok(align) = u8::try_from(record.align) else {
            return Err(EvalOutcome::EvalFailed("invalid data alignment"));
        };
        let id = self.allocate(bytes.len(), ByteState::Init, true, align, view.head.ptr_bits, alloc)?.0;
        // Publish before visiting edges. Cycles and long chains consume no host stack.
        let buf = self.bufs.as_mut_slice().get_mut(crate::index(id)).ok_or(EvalOutcome::OutOfBounds)?;
        buf.bytes.as_mut_slice().copy_from_slice(bytes);
        buf.is_static_data = true;
        with alloc = alloc {
            let Ok(_) = data_bufs.try_insert(key, id) else {
                return Err(EvalOutcome::EvalFailed("data table allocation failed"));
            };
            let Ok(_) = pending.try_push((data, id)) else {
                return Err(EvalOutcome::EvalFailed("relocation queue allocation failed"));
            };
        }
        Ok(id)
    }

    fn materialize_data(
        &mut self, view: View<'_>, reference: RefId, data_bufs: &mut DataBuffers, alloc: Alloc<'_>,
    ) -> Result<u32, EvalOutcome> {
        let mut pending = guard_vec(Vec::new(), alloc);
        let id = self.queue_data(view, reference, data_bufs, &mut pending, alloc)?;
        let width = view.head.ptr_bits;
        let ptr_len = crate::index(width) / 8;
        let tag_width = NonZeroU8::new(bounded(u8::try_from(width))?).ok_or(EvalOutcome::OutOfBounds)?;
        while let Some((data, owner)) = pending.pop() {
            for reloc in view.data_relocs_of(data) {
                let target = self.queue_data(view, RefId(reloc.target), data_bufs, &mut pending, alloc)?;
                let offset = pointer_offset(u128::from_ne_bytes(i128::from(reloc.addend).to_ne_bytes()), width)?;
                let address = self.ptr_addr(target, offset).to_le_bytes();
                let start = crate::index(reloc.offset);
                let range = start..start.checked_add(ptr_len).ok_or(EvalOutcome::OutOfBounds)?;
                let buf = self.bufs.as_mut_slice().get_mut(crate::index(owner)).ok_or(EvalOutcome::OutOfBounds)?;
                if buf.provenance.as_slice().get(range.clone()).ok_or(EvalOutcome::OutOfBounds)?.iter().any(Option::is_some) {
                    return Err(EvalOutcome::EvalFailed("overlapping pointer relocations"));
                }
                buf.bytes.as_mut_slice().get_mut(range.clone()).ok_or(EvalOutcome::OutOfBounds)?
                    .copy_from_slice(address.get(..ptr_len).ok_or(EvalOutcome::OutOfBounds)?);
                let tags = buf.provenance.as_mut_slice().get_mut(range).ok_or(EvalOutcome::OutOfBounds)?;
                for (byte, tag) in tags.iter_mut().enumerate() {
                    *tag = Some(PointerByte { alloc: target, offset,
                        byte: bounded(u8::try_from(byte))?,
                        width: tag_width,
                    });
                }
            }
        }
        Ok(id)
    }

    fn kill_stack_slots(&mut self, first: usize, count: usize, alloc: Alloc<'_>) {
        // Frame setup can fail after allocating only a prefix of its slots.
        for buf in self.bufs.as_mut_slice().iter_mut().skip(first).take(count) {
            if buf.is_stack_slot {
                buf.kill(alloc);
                buf.is_stack_slot = false;
            }
        }
    }

    fn load(
        &self, id: u32, range: &Range<usize>, ty: Ty, ptr_bits: u32,
    ) -> Result<SimVal, EvalOutcome> {
        let buf = self.bufs.get(crate::index(id)).ok_or(EvalOutcome::OutOfBounds)?;
        let data = buf.bytes.as_slice().get(range.clone()).ok_or(EvalOutcome::OutOfBounds)?;
        let states = buf.states.as_slice().get(range.clone()).ok_or(EvalOutcome::OutOfBounds)?;
        if states.contains(&ByteState::Poison) {
            return Ok(SimVal::Poison(UbKind::PoisonedByte));
        }
        let bits = ty.bits(ptr_bits);
        if ty.is_vector() {
            let mut bytes = [0; 32];
            let mut init_mask = 0;
            for (i, (&byte, &state)) in data.iter().zip(states).enumerate() {
                if state == ByteState::Init {
                    *bytes.get_mut(i).ok_or(EvalOutcome::OutOfBounds)? = byte;
                    init_mask |= 1 << i;
                }
            }
            if bits % 8 != 0 {
                *bytes.get_mut(crate::index(bits / 8)).ok_or(EvalOutcome::OutOfBounds)? &= (1u8 << (bits % 8)) - 1;
            }
            return Ok(SimVal::Vec { bytes, init_mask, ty });
        }
        if states.contains(&ByteState::Uninit) {
            return Ok(SimVal::Uninit);
        }
        let raw = read_bits(data, 0, bits)?;
        if ty.is_ptr() {
            let provenance = buf.provenance.as_slice().get(range.clone()).ok_or(EvalOutcome::OutOfBounds)?;
            if let Some(&Some(first)) = provenance.first() {
                if provenance.iter().enumerate().all(|(byte, p)| {
                    p.is_some_and(|tag| usize::from(tag.byte) == byte && u32::from(tag.width.get()) == bits
                        && tag.alloc == first.alloc && tag.offset == first.offset)
                }) {
                    return Ok(SimVal::Ptr { alloc: first.alloc, offset: first.offset });
                }
            }
            if provenance.iter().any(Option::is_some) {
                return Err(EvalOutcome::EvalFailed("pointer reconstructed from partial provenance"));
            }
            return Ok(SimVal::Ptr { alloc: u32::MAX, offset: pointer_offset(raw, bits)? });
        }
        Ok(SimVal::Scalar(raw))
    }

    fn check_load(
        &self, view: View<'_>, id: u32, ty: Ty, attrs: MemAttrsRec, value: SimVal,
    ) -> Result<(), EvalOutcome> {
        if attrs.bits & MemAttrsRec::INVARIANT != 0 && !self.bufs.get(crate::index(id)).ok_or(EvalOutcome::OutOfBounds)?.readonly {
            return Err(EvalOutcome::EvalFailed("invariance of mutable memory is unchecked"));
        }
        let ptr_bits = view.head.ptr_bits;
        if attrs.range != 0 {
            if !ty.is_scalar() || !ty.is_int() {
                return Err(EvalOutcome::EvalFailed("range on a non-integer load"));
            }
            let rec = view.range(attrs.range).ok_or(EvalOutcome::EvalFailed("missing load range"))?;
            let mask = width_mask(ty.bits(ptr_bits));
            let span = rec.end.wrapping_sub(rec.start) & mask;
            if scalar(value)?.wrapping_sub(rec.start) & mask > span {
                return Err(ub(UbKind::AssumedFalse));
            }
        }
        if attrs.bits & MemAttrsRec::NONNULL != 0 || attrs.pointee_align != 0 {
            let (target, offset) = pointer(value)?;
            let address = u128::from(self.ptr_addr(target, offset)) & width_mask(ptr_bits);
            if attrs.bits & MemAttrsRec::NONNULL != 0 && address == 0 {
                return Err(ub(UbKind::AssumedFalse));
            }
            if address.trailing_zeros() < u32::from(attrs.pointee_align) {
                return Err(ub(UbKind::MisalignedAccess));
            }
        }
        Ok(())
    }

    fn store(
        &mut self, id: u32, range: &Range<usize>, value: SimVal, bits: u32,
    ) -> Result<(), EvalOutcome> {
        let mut bytes = [0; 32];
        let ptr = match value {
            SimVal::Ptr { alloc, offset } if matches!(bits, 32 | 64) => {
                write_bits(&mut bytes, 0, bits, u128::from(self.ptr_addr(alloc, offset)))?;
                let width = NonZeroU8::new(bounded(u8::try_from(bits))?).ok_or(EvalOutcome::OutOfBounds)?;
                (alloc != u32::MAX).then_some((alloc, offset, width))
            }
            SimVal::Vec { bytes: data, init_mask, .. } => {
                if byte_mask(range.len()) & !init_mask != 0 {
                    return Err(ub(UbKind::Uninitialized));
                }
                bytes = data;
                None
            }
            SimVal::Uninit => None,
            SimVal::Scalar(value) if bits <= 128 => {
                write_bits(&mut bytes, 0, bits, value)?;
                None
            }
            SimVal::Poison(kind) => return Err(ub(kind)),
            SimVal::Ptr { .. } | SimVal::Scalar(_) => return Err(EvalOutcome::EvalFailed("invalid scalar store width")),
        };
        self.record_writes(range.len())?;
        let buf = self.bufs.as_mut_slice().get_mut(crate::index(id)).ok_or(EvalOutcome::OutOfBounds)?;
        buf.bytes.as_mut_slice().get_mut(range.clone()).ok_or(EvalOutcome::OutOfBounds)?
            .copy_from_slice(bytes.get(..range.len()).ok_or(EvalOutcome::OutOfBounds)?);
        let state = if value == SimVal::Uninit { ByteState::Uninit } else { ByteState::Init };
        buf.states.as_mut_slice().get_mut(range.clone()).ok_or(EvalOutcome::OutOfBounds)?.fill(state);
        let tags = buf.provenance.as_mut_slice().get_mut(range.clone()).ok_or(EvalOutcome::OutOfBounds)?;
        for (byte, tag) in tags.iter_mut().enumerate() {
            *tag = if let Some((alloc, offset, width)) = ptr {
                Some(PointerByte {
                    alloc, offset,
                    byte: bounded(u8::try_from(byte))?,
                    width,
                })
            } else {
                None
            };
        }
        Ok(())
    }

    fn record_writes(&mut self, bytes: usize) -> Result<(), EvalOutcome> {
        self.writes = self.writes.checked_add(crate::size64(bytes))
            .ok_or(EvalOutcome::EvalFailed("memory write count overflow"))?;
        Ok(())
    }

    fn transfer(
        &mut self, op: Op, dst: u32, to: &Range<usize>, src: u32, from: &Range<usize>,
    ) -> Result<(), EvalOutcome> {
        if to.len() != from.len() { return Err(EvalOutcome::OutOfBounds); }
        let len = to.len();
        let overlap = dst == src && overlaps(to, from);
        if op == Op::Memcpy && overlap {
            return Err(ub(UbKind::OverlappingMemcpy));
        }
        self.record_writes(len)?;
        for i in 0..len {
            let i = if overlap && to.start > from.start { len - i - 1 } else { i };
            let source = self.bufs.get(crate::index(src)).ok_or(EvalOutcome::OutOfBounds)?;
            let j = from.start + i;
            let byte = *source.bytes.get(j).ok_or(EvalOutcome::OutOfBounds)?;
            let state = *source.states.get(j).ok_or(EvalOutcome::OutOfBounds)?;
            let provenance = *source.provenance.get(j).ok_or(EvalOutcome::OutOfBounds)?;
            let dest = self.bufs.as_mut_slice().get_mut(crate::index(dst)).ok_or(EvalOutcome::OutOfBounds)?;
            let j = to.start + i;
            *dest.bytes.as_mut_slice().get_mut(j).ok_or(EvalOutcome::OutOfBounds)? = byte;
            *dest.states.as_mut_slice().get_mut(j).ok_or(EvalOutcome::OutOfBounds)? = state;
            *dest.provenance.as_mut_slice().get_mut(j).ok_or(EvalOutcome::OutOfBounds)? = provenance;
        }
        Ok(())
    }
}

fn initialized(value: SimVal, ptr_bits: u32) -> Result<SimVal, EvalOutcome> {
    match value {
        SimVal::Uninit => Err(ub(UbKind::Uninitialized)),
        SimVal::Poison(kind) => Err(ub(kind)),
        SimVal::Vec { init_mask, ty, .. }
            if byte_mask(crate::index(crate::arith::ceil_div_u32(ty.bits(ptr_bits), 8))) & !init_mask != 0 =>
        {
            Err(ub(UbKind::Uninitialized))
        }
        SimVal::Scalar(_) | SimVal::Ptr { .. } | SimVal::Vec { .. } => Ok(value),
    }
}

fn freeze(value: SimVal, ty: Ty, ptr_bits: u32) -> Result<SimVal, EvalOutcome> {
    match value {
        SimVal::Uninit | SimVal::Poison(_) if ty.is_ptr() => {
            Ok(SimVal::Ptr { alloc: u32::MAX, offset: 0 })
        }
        SimVal::Uninit | SimVal::Poison(_) => map_lanes(ty, ptr_bits, |_| Ok(0)),
        SimVal::Vec { mut bytes, init_mask, ty } => {
            for (i, byte) in bytes.iter_mut().enumerate() {
                if init_mask & (1 << i) == 0 {
                    *byte = 0;
                }
            }
            Ok(SimVal::Vec {
                bytes,
                init_mask: byte_mask(crate::index(crate::arith::ceil_div_u32(ty.bits(ptr_bits), 8))),
                ty,
            })
        }
        SimVal::Scalar(_) | SimVal::Ptr { .. } => Ok(value),
    }
}

fn sim_value(vals: &[SimVal], v: Value) -> Result<SimVal, EvalOutcome> {
    vals.get(v.index()).copied().ok_or(EvalOutcome::EvalFailed("missing SSA value"))
}

fn take_edge(
    view: View<'_>, target: Target<'_>, vals: &mut [SimVal], scratch: &mut crate::GuardedVec<'_, SimVal>,
) -> Result<Block, EvalOutcome> {
    scratch.clear();
    for arg in target.args.iter() {
        let Ok(_) = scratch.try_push(sim_value(vals, arg)?) else {
            return Err(EvalOutcome::EvalFailed("block argument allocation failed"));
        };
    }
    for (param, &value) in view.params(target.block).zip(scratch.as_slice()) {
        *vals.get_mut(param).ok_or(EvalOutcome::OutOfBounds)? = value;
    }
    Ok(target.block)
}

type Returns = ([SimVal; 2], usize);

// CalleeProvider returns a borrowed View, without a module-wide BodyId. Key
// proofs by the entire immutable backing storage and header. Even a provider
// sharing opcodes across distinct functions cannot alias their proofs.
type BodyKey = (u32, u32, u32, [(*const u8, usize); crate::func::COLUMNS]);

fn body_key(view: View<'_>) -> BodyKey {
    fn column<T>(values: &[T]) -> (*const u8, usize) {
        (values.as_ptr().cast::<u8>(), values.len())
    }

    (view.head.ptr_bits, view.head.sig, view.head.attrs, [
        column(view.ops),
        column(view.flags),
        column(view.tys),
        column(view.data),
        column(view.extra),
        column(view.attrs),
        column(view.locs),
        column(view.block_starts),
        column(view.block_kinds),
        column(view.compounds),
        column(view.compound_tys),
        column(view.sigs),
        column(view.sig_params),
        column(view.param_facts),
        column(view.mem_attrs),
        column(view.ranges),
        column(view.refs),
        column(view.datas),
        column(view.data_bytes),
        column(view.data_relocs),
        column(view.data_positions),
        column(view.intrinsics),
        column(view.slots),
        column(view.asms),
        column(view.asm_pieces),
        column(view.asm_operands),
        column(view.names),
        column(view.asm_text),
        column(view.spans),
        column(view.span_scopes),
        column(view.span_inlined),
        column(view.variables),
        column(view.scope_parents),
        column(view.inlined),
        column(view.features),
    ])
}

struct CallFrame<'v, 'a> {
    view: View<'v>,
    vals: crate::GuardedVec<'a, SimVal>,
    second: crate::GuardedVec<'a, Option<SimVal>>,
    uses: crate::GuardedVec<'a, u8>,
    first_slot: usize,
    block: Block,
    next: usize,
}

struct Interpreter<'m, C> {
    mem: &'m mut EvalMem,
    data_bufs: &'m mut DataBuffers,
    callees: &'m C,
    config: InterpConfig,
    steps: u64,
    vec_ops: u64,
    volatile: b3::Hasher,
}

// Each operand of a verified body has an SSA definition, including block parameters.
// Checking each definition once also covers source types of conversions and extracts.
fn supported_value(ty: Ty, ptr_bits: u32) -> bool {
    let numeric = ty.is_int() || ty.is_float();
    match ty.form() {
        Form::Scalar => numeric || ty == Ty::PTR,
        // Initialization is tracked per byte. Neighboring lanes must never share one.
        Form::Vector => numeric && vector_shape(ty, ptr_bits).is_ok_and(|(_, width)| width >= 8),
        Form::Scalable | Form::Compound => false,
    }
}

/// Check every local shape before claiming that a closed program can run directly.
pub fn supports_body(view: View<'_>) -> bool {
    if crate::verify::structure(view).is_err() {
        return false;
    }
    let ptr_bits = view.head.ptr_bits;
    let signature = |id| {
        let sig = view.sig(id);
        sig.rets.len() <= 2 && sig.params.iter().chain(sig.rets).all(|p| {
            p.kind != crate::func::ParamKind::Byval.to_byte() && supported_value(Ty(p.ty), ptr_bits)
        })
    };
    signature(SigId(view.head.sig)) && (0..view.len()).all(|i| {
        let op = view.op(i);
        if !supports_op(op) || view.flags(i).contains(Flags::VOLATILE)
            || unmodelled_float_flags(op, view.flags(i))
        {
            return false;
        }
        if op == Op::Load && view.mem_attrs(i).is_some_and(|a| a.bits & MemAttrsRec::INVARIANT != 0) {
            return false;
        }
        if matches!(op, Op::Call | Op::TailCall) {
            let mut operands = view.operands(i);
            let _ = operands.reference();
            // Verified variadic calls can supply extra arguments, but frame entry
            // binds exactly one argument per declared parameter.
            let id = operands.sig();
            return operands.values().len() == view.sig(id).params.len() && signature(id);
        }
        let Ok(index) = u32::try_from(i) else { return false };
        let ty = view.ty(Value(index));
        if matches!(op, Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow
        | Op::UmulOverflow | Op::SmulOverflow) {
            return view.members(ty).iter().all(|&member| supported_value(Ty(member), ptr_bits));
        }
        ty.is_none() || supported_value(ty, ptr_bits)
    })
}

fn unmodelled_float_flags(op: Op, flags: Flags) -> bool {
    flags != Flags::NONE && matches!(op.info().flags, crate::flags::FlagClass::Float)
}

/// Operations eligible for isolated direct execution of verified LIR bodies.
/// The caller must bound frame storage and resolve
/// every direct call to a signature-compatible body in the same closed program.
fn supports_op(op: Op) -> bool {
    match op {
        Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null | Op::Uninit
        | Op::Freeze | Op::Assume | Op::SlotAddr | Op::SlotLive | Op::SlotDead | Op::PtrAdd | Op::Load
        | Op::Store | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi
        | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Icmp | Op::Fcmp | Op::Select | Op::Splat | Op::Insert
        | Op::Extract | Op::Shuffle | Op::Swizzle | Op::Bitmask | Op::Call | Op::Project | Op::Return | Op::Trap
        | Op::Unreachable | Op::Param | Op::TailCall | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow
        | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor
        | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Add | Op::Sub | Op::Mul | Op::Udiv
        | Op::Sdiv | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl
        | Op::Rotr | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::Umulhi | Op::Smulhi | Op::UaddSat
        | Op::UsubSat | Op::SaddSat | Op::SsubSat | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem
        | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign | Op::Neg | Op::Not | Op::Clz
        | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev
        | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin
        | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin
        | Op::ReduceFmax | Op::Jump | Op::Br | Op::Switch => true,
        // Fmuladd is refused when fused and separate rounding would disagree.
        Op::Fmuladd | Op::DataAddr | Op::PtrAddr | Op::Memcmp | Op::Memcpy | Op::Memmove | Op::Memset
        | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr | Op::TlsAddr | Op::AtomicLoad
        | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::MaskedLoad | Op::MaskedStore
        | Op::Gather | Op::Scatter | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm | Op::FrameAddress
        | Op::ReturnAddress | Op::StackPointer | Op::Resume | Op::Invoke | Op::InvokeIndirect
        | Op::TailCallIndirect | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast | Op::GpuBarrier
        | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample | Op::RayQuery
        | Op::DynAlloca | Op::StackSave | Op::StackRestore => false,
    }
}

impl<'m, C: CalleeProvider> Interpreter<'m, C> {
    fn volatile_access(&mut self, op: Op, id: u32, range: &Range<usize>) -> Result<(), EvalOutcome> {
        self.volatile.update(&[op.to_byte()]);
        self.volatile.update(&id.to_le_bytes());
        self.volatile.update(&crate::size64(range.start).to_le_bytes());
        self.volatile.update(&crate::size64(range.len()).to_le_bytes());
        self.mem.bufs.get(crate::index(id)).ok_or(EvalOutcome::OutOfBounds)?.hash_bytes(&mut self.volatile, range);
        Ok(())
    }

    fn enter<'v, 'a>(
        &mut self, verified: crate::Verified<'v>, args: &[SimVal], alloc: Alloc<'a>,
    ) -> Result<CallFrame<'v, 'a>, EvalOutcome> {
        let view = verified.view();
        let ptr_bits = view.head.ptr_bits;
        self.mem.check_layout(ptr_bits)?;
        // Caller-supplied provenance must predate this frame and its static data.
        for arg in args {
            if let SimVal::Ptr { alloc, .. } = *arg {
                if alloc != u32::MAX && crate::index(alloc) >= self.mem.bufs.len() {
                    return Err(ub(UbKind::DanglingPointer));
                }
            }
        }
        let mut vals = guard_vec(with alloc = alloc {
            let Ok(values) = Vec::try_from_elem(SimVal::Uninit, view.len()) else {
                return Err(EvalOutcome::EvalFailed("frame allocation failed"));
            };
            values
        }, alloc);
        let second = guard_vec(Vec::<Option<SimVal>>::new(), alloc);
        // Mark freeze and ordinary uses separately so each load checks its users in O(1).
        let mut uses = guard_vec(with alloc = alloc {
            let Ok(values) = Vec::try_from_elem(0u8, view.len()) else {
                return Err(EvalOutcome::EvalFailed("frame allocation failed"));
            };
            values
        }, alloc);
        // Frame slots form a contiguous allocation range before any heap or static allocations.
        let first_slot = self.mem.bufs.len();
        for slot in view.slots {
            let id = self.mem.allocate(crate::index(slot.size), ByteState::Uninit, false, slot.align, ptr_bits, alloc)?;
            self.mem.bufs.as_mut_slice().get_mut(crate::index(id.0)).ok_or(EvalOutcome::OutOfBounds)?.is_stack_slot = true;
        }
        for inst in 0..view.len() {
            let mut valid_uses = true;
            let kind = if view.op(inst) == Op::Freeze { 1 } else { 2 };
            view.try_each_value(inst, |v| {
                if let Some(slot) = uses.as_mut_slice().get_mut(crate::index(v)) {
                    *slot |= kind;
                } else {
                    valid_uses = false;
                }
            }).ok_or(EvalOutcome::EvalFailed("invalid SSA operands"))?;
            if !valid_uses {
                return Err(EvalOutcome::EvalFailed("missing SSA use"));
            }
        }
        let params = view.params(Block(0));
        if params.len() != args.len() {
            return Err(EvalOutcome::EvalFailed("argument count mismatch"));
        }
        for (p, &arg) in params.zip(args) {
            let ty = view.ty(Value(bounded(u32::try_from(p))?));
            *vals.as_mut_slice().get_mut(p).ok_or(EvalOutcome::OutOfBounds)? = match arg {
                SimVal::Ptr { alloc, offset } if ty.is_scalar() && ty.is_ptr() => {
                    SimVal::Ptr { alloc, offset: pointer_offset(u128::from_ne_bytes(i128::from(offset).to_ne_bytes()), ptr_bits)? }
                }
                SimVal::Scalar(raw) if ty.is_scalar() && !ty.is_ptr() => {
                    SimVal::Scalar(raw & width_mask(ty.bits(ptr_bits)))
                }
                SimVal::Vec { ty: actual, mut bytes, init_mask } if actual == ty => {
                    vector_shape(ty, ptr_bits)?;
                    let bits = ty.bits(ptr_bits);
                    let len = crate::index(crate::arith::ceil_div_u32(bits, 8));
                    bytes.get_mut(len..).ok_or(EvalOutcome::OutOfBounds)?.fill(0);
                    if bits % 8 != 0 {
                        *bytes.get_mut(crate::index(bits / 8)).ok_or(EvalOutcome::OutOfBounds)? &= (1u8 << (bits % 8)) - 1;
                    }
                    SimVal::Vec { bytes, init_mask: init_mask & byte_mask(len), ty }
                }
                SimVal::Uninit | SimVal::Poison(_) => arg,
                SimVal::Scalar(_) | SimVal::Ptr { .. } | SimVal::Vec { .. } => {
                    return Err(EvalOutcome::EvalFailed("argument type mismatch"));
                }
            };
        }
        Ok(CallFrame {
            view, vals, second, uses, first_slot, block: Block(0), next: view.params(Block(0)).end,
        })
    }

    fn run<'v>(
        &mut self, entry: crate::Verified<'v>, args: &[SimVal], alloc: Alloc<'_>,
    ) -> Result<Returns, EvalOutcome>
    where
        'm: 'v,
    {
        let view = entry.view();
        let sig = view.sig(SigId(view.head.sig));
        same_sig(sig, sig).map_err(EvalOutcome::EvalFailed)?;
        let callees: &'v C = self.callees;
        let mut proofs = blaze_own::LinearGuard::new(
            BTreeMap::<BodyKey, crate::Verified<'v>>::new(), |map| map.drop_with(alloc),
        );
        with alloc = alloc {
            let Ok(_) = proofs.try_insert(body_key(view), entry) else {
                return Err(EvalOutcome::EvalFailed("proof cache allocation failed"));
            };
        }
        let mut callers = guard_vec(Vec::new(), alloc);
        let mut active = self.enter(entry, args, alloc)?;
        let mut scratch = guard_vec(Vec::new(), alloc);
        'blocks: loop {
            let view = active.view;
            let ptr_bits = view.head.ptr_bits;
            let first_slot = active.first_slot;
            let vals = &mut active.vals;
            let second = &mut active.second;
            let uses = &active.uses;
            for inst in active.next..view.block(active.block).end {
                if self.steps >= self.config.max_steps {
                    return Err(EvalOutcome::OutOfFuel);
                }
                self.steps += 1;
                let op = view.op(inst);
                let flags = view.flags(inst);
                if unmodelled_float_flags(op, flags) {
                    return Err(EvalOutcome::EvalFailed("unsupported fast-math promises"));
                }
                let ty = view.ty(Value(bounded(u32::try_from(inst))?));
                let mut o = view.operands(inst);
                let width = ty.lane().bits(ptr_bits);
                let mut vector = ty.is_vector();
                let attrs = view.mem_attrs(inst).copied().unwrap_or_default();
                if op != Op::Load && (attrs.range != 0 || attrs.bits != 0 || attrs.pointee_align != 0) {
                    return Err(EvalOutcome::EvalFailed("load promise on another operation"));
                }
                let result = match op {
                    Op::Iconst => SimVal::Scalar(arith::iconst_value(*view.data.get(inst).ok_or(EvalOutcome::OutOfBounds)?, width)),
                    Op::Fconst => SimVal::Scalar(u128::from(*view.data.get(inst).ok_or(EvalOutcome::OutOfBounds)?) & width_mask(width)),
                    Op::IconstWide | Op::FconstWide => SimVal::Scalar(arith::wide_value(o.constant(), width)),
                    Op::Vconst => {
                        vector_shape(ty, ptr_bits)?;
                        let mut bytes = [0; 32];
                        for (dst, word) in bytes.chunks_exact_mut(4).zip(o.constant()) {
                            dst.copy_from_slice(&word.to_le_bytes());
                        }
                        SimVal::Vec { bytes, init_mask: byte_mask(crate::index(crate::arith::ceil_div_u32(ty.bits(ptr_bits), 8))), ty }
                    }
                    Op::Null => SimVal::Ptr { alloc: u32::MAX, offset: 0 },
                    Op::Uninit => SimVal::Uninit,
                    Op::Freeze => freeze(sim_value(vals.as_slice(), o.value())?, ty, ptr_bits)?,
                    Op::Assume => {
                        if scalar(sim_value(vals.as_slice(), o.value())?)? == 0 {
                            return Err(ub(UbKind::AssumedFalse));
                        }
                        SimVal::Uninit
                    }
                    Op::DataAddr => {
                        let id = self.mem.materialize_data(view, o.reference(), self.data_bufs, alloc)?;
                        SimVal::Ptr { alloc: id, offset: 0 }
                    }
                    Op::SlotAddr => SimVal::Ptr { alloc: bounded(u32::try_from(
                        first_slot.checked_add(o.slot().index()).ok_or(EvalOutcome::OutOfBounds)?
                    ))?, offset: 0 },
                    Op::SlotLive | Op::SlotDead => {
                        let slot = o.slot().index();
                        let index = first_slot.checked_add(slot).ok_or(EvalOutcome::OutOfBounds)?;
                        let buf = self.mem.bufs.as_mut_slice().get_mut(index).ok_or(EvalOutcome::OutOfBounds)?;
                        buf.alive = op == Op::SlotLive;
                        buf.bytes.as_mut_slice().fill(0);
                        buf.states.as_mut_slice().fill(ByteState::Uninit);
                        buf.provenance.as_mut_slice().fill(None);
                        SimVal::Uninit
                    }
                    Op::PtrAdd => {
                        let (id, offset) = pointer(sim_value(vals.as_slice(), o.value())?)?;
                        let delta = o.value();
                        let delta_width = view.ty(delta).bits(ptr_bits);
                        let delta = sign_extend(scalar(sim_value(vals.as_slice(), delta)?)?, delta_width);
                        let next = self.mem.ptr_offset(id, offset, delta, ptr_bits, flags)?;
                        if flags.contains(Flags::NUW) {
                            let mask = width_mask(ptr_bits);
                            let addr = u128::from(self.mem.ptr_addr(id, offset)) & mask;
                            let step = (u128::from_ne_bytes(delta.to_ne_bytes())) & mask;
                            if !addr.checked_add(step).is_some_and(|sum| sum <= mask) {
                                return Err(ub(UbKind::UnsignedOverflow));
                            }
                        }
                        SimVal::Ptr { alloc: id, offset: next }
                    }
                    Op::PtrAddr => {
                        let (id, offset) = pointer(sim_value(vals.as_slice(), o.value())?)?;
                        SimVal::Scalar(u128::from(self.mem.ptr_addr(id, offset)) & width_mask(ptr_bits))
                    }
                    Op::Load | Op::Store => {
                        let value = (op == Op::Store).then(|| o.value());
                        let mem_ty = value.map_or(ty, |v| view.ty(v));
                        let bits = mem_ty.bits(ptr_bits);
                        vector = mem_ty.is_vector();
                        if vector {
                            vector_shape(mem_ty, ptr_bits)?;
                        }
                        if bits == 0 || bits > 256 || (!vector && bits > 128) {
                            return Err(EvalOutcome::EvalFailed("unsupported memory width"));
                        }
                        let (id, off) = pointer(sim_value(vals.as_slice(), o.value())?)?;
                        let off = self.mem.ptr_offset(id, off, i128::from(o.offset()), ptr_bits, flags)?;
                        let range = self.mem.range(id, off, crate::index(crate::arith::ceil_div_u32(bits, 8)), attrs.align, value.is_some())?;
                        if let Some(v) = value {
                            self.mem.store(id, &range, sim_value(vals.as_slice(), v)?, bits)?;
                            if flags.contains(Flags::VOLATILE) {
                                self.volatile_access(op, id, &range)?;
                            }
                            SimVal::Uninit
                        } else {
                            let value = self.mem.load(id, &range, ty, ptr_bits)?;
                            if flags.contains(Flags::VOLATILE) {
                                self.volatile_access(op, id, &range)?;
                            }
                            // A freeze can fix unspecified bytes, but it cannot discharge
                            // a no-undef promise made by the load itself.
                            if *uses.get(inst).ok_or(EvalOutcome::OutOfBounds)? != 1 || attrs.bits & MemAttrsRec::NOUNDEF != 0 {
                                initialized(value, ptr_bits)?;
                            }
                            self.mem.check_load(view, id, ty, attrs, value)?;
                            value
                        }
                    }
                    Op::Memcmp => {
                        let (dst, dst_off) = pointer(sim_value(vals.as_slice(), o.value())?)?;
                        let (src, src_off) = pointer(sim_value(vals.as_slice(), o.value())?)?;
                        let len = bounded(usize::try_from(scalar(sim_value(vals.as_slice(), o.value())?)?))?;
                        let to = self.mem.bulk_range(dst, dst_off, len, attrs.align, false, ptr_bits)?;
                        let from = self.mem.bulk_range(src, src_off, len, attrs.src_align, false, ptr_bits)?;
                        if len == 0 {
                            SimVal::Scalar(0)
                        } else {
                            let dst = self.mem.bufs.get(crate::index(dst)).ok_or(EvalOutcome::OutOfBounds)?;
                            let src = self.mem.bufs.get(crate::index(src)).ok_or(EvalOutcome::OutOfBounds)?;
                            check_byte_states([
                                dst.states.as_slice().get(to.clone()).ok_or(EvalOutcome::OutOfBounds)?,
                                src.states.as_slice().get(from.clone()).ok_or(EvalOutcome::OutOfBounds)?,
                            ])?;
                            let order = dst.bytes.as_slice().get(to).ok_or(EvalOutcome::OutOfBounds)?
                                .cmp(src.bytes.as_slice().get(from).ok_or(EvalOutcome::OutOfBounds)?);
                            SimVal::Scalar(match order {
                                core::cmp::Ordering::Less => u128::from(u32::MAX),
                                core::cmp::Ordering::Equal => 0,
                                core::cmp::Ordering::Greater => 1,
                            })
                        }
                    }
                    Op::Memcpy | Op::Memmove | Op::Memset => {
                        let (dst, off) = pointer(sim_value(vals.as_slice(), o.value())?)?;
                        let source = sim_value(vals.as_slice(), o.value())?;
                        let len = bounded(usize::try_from(scalar(sim_value(vals.as_slice(), o.value())?)?))?;
                        let to = self.mem.bulk_range(dst, off, len, attrs.align, true, ptr_bits)?;
                        if op == Op::Memset {
                            let [byte, ..] = scalar(source)?.to_le_bytes();
                            if len != 0 {
                                self.mem.record_writes(len)?;
                                let buf = self.mem.bufs.as_mut_slice().get_mut(crate::index(dst)).ok_or(EvalOutcome::OutOfBounds)?;
                                buf.bytes.as_mut_slice().get_mut(to.clone()).ok_or(EvalOutcome::OutOfBounds)?.fill(byte);
                                buf.states.as_mut_slice().get_mut(to.clone()).ok_or(EvalOutcome::OutOfBounds)?.fill(ByteState::Init);
                                buf.provenance.as_mut_slice().get_mut(to.clone()).ok_or(EvalOutcome::OutOfBounds)?.fill(None);
                            }
                        } else {
                            let (src, off) = pointer(source)?;
                            let from = self.mem.bulk_range(src, off, len, attrs.src_align, false, ptr_bits)?;
                            if len != 0 && flags.contains(Flags::VOLATILE) {
                                self.volatile_access(Op::Load, src, &from)?;
                            }
                            self.mem.transfer(op, dst, &to, src, &from)?;
                        }
                        if len != 0 && flags.contains(Flags::VOLATILE) {
                            self.volatile_access(op, dst, &to)?;
                        }
                        SimVal::Uninit
                    }
                    Op::Add | Op::Sub | Op::Mul | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::And | Op::Or
                    | Op::Xor | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umin | Op::Umax
                    | Op::Smin | Op::Smax | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::UsubSat | Op::SaddSat
                    | Op::SsubSat => {
                        let a = sim_value(vals.as_slice(), o.value())?;
                        let b = sim_value(vals.as_slice(), o.value())?;
                        map_lanes(ty, ptr_bits, |i| {
                            int_bin(op, flags, lane(a, i, width)?, lane(b, i, width)?, width, self.config.strict_overflow_traps)
                                .map_err(EvalOutcome::from)
                        })?
                    }
                    Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow
                    | Op::SmulOverflow => {
                        let lhs = o.value();
                        let input = view.ty(lhs);
                        vector = input.is_vector();
                        let w = input.lane().bits(ptr_bits);
                        let a = sim_value(vals.as_slice(), lhs)?;
                        let b = sim_value(vals.as_slice(), o.value())?;
                        let mut flags = [0; 32];
                        let value = map_lanes(input, ptr_bits, |i| {
                            let (bits, overflow) = arith::overflow(op, lane(a, i, w)?, lane(b, i, w)?, w)
                                .ok_or(IntError::InvalidOperation)?;
                            write_bits(&mut flags, i, 1, u128::from(overflow))?;
                            Ok(bits)
                        })?;
                        if second.is_empty() {
                            let Ok(_) = second.try_reserve(view.len()) else {
                                return Err(EvalOutcome::EvalFailed("compound allocation failed"));
                            };
                            second.resize(view.len(), None);
                        }
                        let overflow = map_lanes(input.with_elem(Scalar::I1), ptr_bits, |i| read_bits(&flags, i, 1))?;
                        *second.as_mut_slice().get_mut(inst).ok_or(EvalOutcome::OutOfBounds)? = Some(overflow);
                        value
                    }
                    Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum
                    | Op::Fminimum | Op::Fmaximum | Op::Fcopysign => {
                        let a = sim_value(vals.as_slice(), o.value())?;
                        let b = sim_value(vals.as_slice(), o.value())?;
                        map_lanes(ty, ptr_bits, |i| {
                            float::float_bin(op, ty.lane(), lane(a, i, width)?, lane(b, i, width)?)
                                .map_err(EvalOutcome::EvalFailed)
                        })?
                    }
                    Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest
                    | Op::Fround => {
                        let a = sim_value(vals.as_slice(), o.value())?;
                        map_lanes(ty, ptr_bits, |i| {
                            float::float_unary(op, ty.lane(), lane(a, i, width)?).map_err(EvalOutcome::EvalFailed)
                        })?
                    }
                    Op::Fma | Op::Fmuladd => {
                        let a = sim_value(vals.as_slice(), o.value())?;
                        let b = sim_value(vals.as_slice(), o.value())?;
                        let c = sim_value(vals.as_slice(), o.value())?;
                        map_lanes(ty, ptr_bits, |i| {
                            float::float_ternary(op, ty.lane(), lane(a, i, width)?, lane(b, i, width)?, lane(c, i, width)?)
                                .map_err(EvalOutcome::EvalFailed)
                        })?
                    }
                    Op::Neg | Op::Not | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev => {
                        let a = sim_value(vals.as_slice(), o.value())?;
                        map_lanes(ty, ptr_bits, |i| {
                            int_unary(op, flags, lane(a, i, width)?, width, self.config.strict_overflow_traps)
                                .map_err(EvalOutcome::from)
                        })?
                    }
                    Op::Zext | Op::Sext | Op::Trunc => {
                        let a = o.value();
                        let from = view.ty(a).lane().bits(ptr_bits);
                        map_lanes(ty, ptr_bits, |i| {
                            let bits = lane(sim_value(vals.as_slice(), a)?, i, from)? & width_mask(from);
                            arith::convert(op, bits, from, width).ok_or(EvalOutcome::EvalFailed("invalid conversion"))
                        })?
                    }
                    Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp => {
                        let input = o.value();
                        let from = view.ty(input).lane();
                        let from_width = from.bits(ptr_bits);
                        map_lanes(ty, ptr_bits, |i| {
                            let bits = lane(sim_value(vals.as_slice(), input)?, i, from_width)?;
                            if matches!(op, Op::FptoUi | Op::FptoSi) {
                                let (value, in_range) = float::float_to_int(op, from, bits, width)
                                    .map_err(EvalOutcome::EvalFailed)?;
                                if flags.contains(Flags::IN_RANGE) && !in_range {
                                    return Err(ub(UbKind::FloatToIntOutOfRange));
                                }
                                Ok(value)
                            } else if matches!(op, Op::UitoFp | Op::SitoFp) {
                                float::int_to_float(op, bits, from_width, ty.lane()).map_err(EvalOutcome::EvalFailed)
                            } else {
                                float::float_convert(op, from, ty.lane(), bits).map_err(EvalOutcome::EvalFailed)
                            }
                        })?
                    }
                    Op::Bitcast => {
                        let a = o.value();
                        let from = view.ty(a);
                        vector |= from.is_vector();
                        if from.is_vector() {
                            vector_shape(from, ptr_bits)?;
                        }
                        if ty.is_vector() {
                            vector_shape(ty, ptr_bits)?;
                        }
                        match initialized(sim_value(vals.as_slice(), a)?, ptr_bits)? {
                            SimVal::Vec { bytes, init_mask, .. } if ty.is_vector() => SimVal::Vec { bytes, init_mask, ty },
                            SimVal::Vec { bytes, .. } => SimVal::Scalar(read_bits(&bytes, 0, width)?),
                            SimVal::Scalar(bits) if ty.is_vector() => {
                                let mut bytes = [0; 32];
                                let len = crate::index(crate::arith::ceil_div_u32(from.bits(ptr_bits), 8));
                                bytes.get_mut(..len).ok_or(EvalOutcome::OutOfBounds)?
                                    .copy_from_slice(bits.to_le_bytes().get(..len).ok_or(EvalOutcome::OutOfBounds)?);
                                SimVal::Vec { bytes, init_mask: byte_mask(len), ty }
                            }
                            value @ SimVal::Scalar(_) => value,
                            SimVal::Ptr { .. } | SimVal::Poison(_) | SimVal::Uninit => {
                                return Err(EvalOutcome::EvalFailed("invalid bitcast operand"));
                            }
                        }
                    }
                    Op::Icmp | Op::Fcmp => {
                        let int = (op == Op::Icmp).then(|| o.int_cond());
                        let float = (op == Op::Fcmp).then(|| o.float_cond());
                        let a = o.value();
                        let b = o.value();
                        let a_ty = view.ty(a);
                        let w = a_ty.lane().bits(ptr_bits);
                        if a_ty.is_vector() {
                            vector_shape(a_ty, ptr_bits)?;
                        }
                        map_lanes(ty, ptr_bits, |i| {
                            let bits = |v: Value| match sim_value(vals.as_slice(), v)? {
                                SimVal::Ptr { alloc, offset } => Ok(u128::from(self.mem.ptr_addr(alloc, offset))),
                                SimVal::Scalar(_) | SimVal::Vec { .. } | SimVal::Poison(_) | SimVal::Uninit => {
                                    lane(sim_value(vals.as_slice(), v)?, i, w)
                                }
                            };
                            let x = bits(a)?;
                            let y = bits(b)?;
                            let cond = if let Some(cond) = int {
                                arith::compare(cond, x & width_mask(w), y & width_mask(w), w)
                            } else if let Some(cond) = float {
                                float::float_cmp(cond, a_ty.lane(), x, y).map_err(EvalOutcome::EvalFailed)?
                            } else {
                                return Err(EvalOutcome::EvalFailed("missing comparison predicate"));
                            };
                            Ok(u128::from(cond))
                        })?
                    }
                    Op::Select => {
                        let cond = o.value();
                        let c = sim_value(vals.as_slice(), cond)?;
                        let a = sim_value(vals.as_slice(), o.value())?;
                        let b = sim_value(vals.as_slice(), o.value())?;
                        if view.ty(cond).is_vector() {
                            map_lanes(ty, ptr_bits, |i| lane(if lane(c, i, 1)? != 0 { a } else { b }, i, width))?
                        } else if scalar(c)? != 0 { a } else { b }
                    }
                    Op::Splat => {
                        let a = scalar(sim_value(vals.as_slice(), o.value())?)?;
                        map_lanes(ty, ptr_bits, |_| Ok(a))?
                    }
                    Op::Insert => {
                        let vec = sim_value(vals.as_slice(), o.value())?;
                        let value = scalar(sim_value(vals.as_slice(), o.value())?)?;
                        let index = crate::index(o.imm());
                        let (_, w) = vector_shape(ty, ptr_bits)?;
                        let (mut bytes, mut init_mask) = match vec {
                            SimVal::Uninit => ([0; 32], 0),
                            SimVal::Vec { bytes, init_mask, .. } => (bytes, init_mask),
                            SimVal::Poison(kind) => return Err(ub(kind)),
                            SimVal::Ptr { .. } | SimVal::Scalar(_) => {
                                return Err(EvalOutcome::EvalFailed("insert requires a vector"));
                            }
                        };
                        let start = index.checked_mul(crate::index(w)).filter(|&i| i < 256)
                            .ok_or(EvalOutcome::OutOfBounds)?;
                        // A write to one bit cannot initialize its neighbors.
                        if w == 1 && init_mask & (1 << (start / 8)) == 0 {
                            return Err(EvalOutcome::EvalFailed("partial initialization of a packed mask"));
                        }
                        write_bits(&mut bytes, start, w, value)?;
                        init_mask |= byte_mask(crate::index(w) / 8) << (start / 8);
                        SimVal::Vec { bytes, init_mask, ty }
                    }
                    Op::Extract => {
                        let v = o.value();
                        vector_shape(view.ty(v), ptr_bits)?;
                        vector = true;
                        SimVal::Scalar(lane(sim_value(vals.as_slice(), v)?, crate::index(o.imm()), width)?)
                    }
                    Op::Shuffle => {
                        let a = o.value();
                        let b = o.value();
                        let mask = o.mask();
                        let (lanes, w) = vector_shape(view.ty(a), ptr_bits)?;
                        map_lanes(ty, ptr_bits, |i| {
                            let j = crate::index(*mask.get(i).ok_or(EvalOutcome::OutOfBounds)?);
                            if j < lanes { lane(sim_value(vals.as_slice(), a)?, j, w) }
                            else { lane(sim_value(vals.as_slice(), b)?, j - lanes, w) }
                        })?
                    }
                    Op::Swizzle => {
                        let a = o.value();
                        let indices = o.value();
                        let (lanes, w) = vector_shape(ty, ptr_bits)?;
                        let (_, index_width) = vector_shape(view.ty(indices), ptr_bits)?;
                        map_lanes(ty, ptr_bits, |i| {
                            let j = lane(sim_value(vals.as_slice(), indices)?, i, index_width)?;
                            if j < u128::from(crate::size64(lanes)) {
                                let j = bounded(usize::try_from(j))?;
                                lane(sim_value(vals.as_slice(), a)?, j, w)
                            } else {
                                Ok(0)
                            }
                        })?
                    }
                    Op::Bitmask => {
                        let v = o.value();
                        let (lanes, w) = vector_shape(view.ty(v), ptr_bits)?;
                        if lanes > 128 {
                            return Err(EvalOutcome::EvalFailed("bitmask exceeds scalar width"));
                        }
                        let mut mask = 0;
                        for i in 0..lanes {
                            mask |= lane(sim_value(vals.as_slice(), v)?, i, w)? << i;
                        }
                        vector = true;
                        SimVal::Scalar(mask)
                    }
                    Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin
                    | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul
                    | Op::ReduceFmin | Op::ReduceFmax => {
                        let start = if matches!(op, Op::ReduceFadd | Op::ReduceFmul) {
                            Some(scalar(sim_value(vals.as_slice(), o.value())?)?)
                        } else {
                            None
                        };
                        let v = o.value();
                        let (lanes, w) = vector_shape(view.ty(v), ptr_bits)?;
                        let op = op.reduction_scalar_op().ok_or(EvalOutcome::EvalFailed("invalid reduction"))?;
                        let (mut sum, first) = match start {
                            Some(value) => (value, 0),
                            None => (lane(sim_value(vals.as_slice(), v)?, 0, w)?, 1),
                        };
                        for i in first..lanes {
                            let value = lane(sim_value(vals.as_slice(), v)?, i, w)?;
                            sum = if ty.is_float() {
                                float::float_bin(op, ty, sum, value).map_err(EvalOutcome::EvalFailed)?
                            } else {
                                int_bin(op, Flags::NONE, sum, value, w, self.config.strict_overflow_traps)?
                            };
                        }
                        vector = true;
                        SimVal::Scalar(sum)
                    }
                    Op::Call | Op::TailCall => {
                        if op == Op::Call && callers.len() >= crate::index(self.config.max_call_depth) {
                            return Err(EvalOutcome::OutOfFuel);
                        }
                        let callee = callees.lookup_callee_from(view, o.reference())
                            .ok_or(EvalOutcome::EvalFailed("missing direct callee"))?;
                        let key = body_key(callee);
                        let verified = match proofs.get(&key) {
                            Some(&proof) => proof,
                            None => {
                                let proof = crate::verify_in(callee, alloc)
                                    .map_err(|e| EvalOutcome::EvalFailed(e.rule))?;
                                with alloc = alloc {
                                    let Ok(_) = proofs.try_insert(key, proof) else {
                                        return Err(EvalOutcome::EvalFailed("proof cache allocation failed"));
                                    };
                                }
                                proof
                            }
                        };
                        if callee.head.ptr_bits != ptr_bits {
                            return Err(EvalOutcome::EvalFailed("callee pointer width mismatch"));
                        }
                        let want = view.sig(o.sig());
                        let have = callee.sig(SigId(callee.head.sig));
                        if !same_sig(want, have).map_err(EvalOutcome::EvalFailed)? {
                            return Err(EvalOutcome::EvalFailed("callee signature mismatch"));
                        }
                        scratch.clear();
                        for arg in o.values().iter() {
                            let Ok(_) = scratch.try_push(sim_value(vals.as_slice(), arg)?) else {
                                return Err(EvalOutcome::EvalFailed("call argument allocation failed"));
                            };
                        }
                        if op == Op::TailCall {
                            self.mem.kill_stack_slots(first_slot, view.slots.len(), alloc);
                            active = self.enter(verified, scratch.as_slice(), alloc)?;
                        } else {
                            let Ok(_) = callers.try_reserve(1) else {
                                return Err(EvalOutcome::EvalFailed("call stack allocation failed"));
                            };
                            active.next = inst + 1;
                            let child = self.enter(verified, scratch.as_slice(), alloc)?;
                            callers.push(core::mem::replace(&mut active, child));
                        }
                        continue 'blocks;
                    }
                    Op::Project => {
                        let v = o.value();
                        let index = crate::index(o.imm());
                        let other = second.get(v.index()).copied().flatten()
                            .ok_or(EvalOutcome::EvalFailed("missing compound value"))?;
                        match index {
                            0 => sim_value(vals.as_slice(), v)?,
                            1 => other,
                            2.. => return Err(EvalOutcome::EvalFailed("compound member out of range")),
                        }
                    }
                    Op::Jump | Op::Br | Op::Switch => {
                        let target = if op == Op::Jump {
                            o.target()
                        } else if op == Op::Br {
                            let c = scalar(sim_value(vals.as_slice(), o.value())?)?;
                            let yes = o.target();
                            let no = o.target();
                            if c != 0 { yes } else { no }
                        } else {
                            let tag = o.value();
                            let value = scalar(sim_value(vals.as_slice(), tag)?)?;
                            let default = o.target();
                            o.cases(tag).find_map(|(words, t)| (arith::wide_value(words, 128) == value).then_some(t))
                                .unwrap_or(default)
                        };
                        active.block = take_edge(view, target, vals.as_mut_slice(), &mut scratch)?;
                        active.next = view.params(active.block).end;
                        continue 'blocks;
                    }
                    Op::Return => {
                        let returns = o.values();
                        let mut values = [SimVal::Uninit; 2];
                        if returns.len() > values.len() {
                            return Err(EvalOutcome::EvalFailed("return arity exceeds two"));
                        }
                        for (dst, v) in values.iter_mut().zip(returns.iter()) {
                            *dst = initialized(sim_value(vals.as_slice(), v)?, ptr_bits)?;
                        }
                        self.mem.kill_stack_slots(first_slot, view.slots.len(), alloc);
                        let Some(mut caller) = callers.pop() else {
                            return Ok((values, returns.len()));
                        };
                        // Only ordinary calls suspend, with next set just past the call.
                        let call = caller.next.checked_sub(1).ok_or(EvalOutcome::OutOfBounds)?;
                        let [first, other] = values;
                        *caller.vals.as_mut_slice().get_mut(call).ok_or(EvalOutcome::OutOfBounds)? = first;
                        if returns.len() == 2 {
                            if caller.second.is_empty() {
                                let Ok(_) = caller.second.try_reserve(caller.view.len()) else {
                                    return Err(EvalOutcome::EvalFailed("compound allocation failed"));
                                };
                                caller.second.resize(caller.view.len(), None);
                            }
                            *caller.second.as_mut_slice().get_mut(call).ok_or(EvalOutcome::OutOfBounds)? = Some(other);
                        }
                        let result_id = Value(bounded(u32::try_from(call))?);
                        self.vec_ops += u64::from(caller.view.ty(result_id).is_vector());
                        active = caller;
                        continue 'blocks;
                    }
                    Op::Trap => return Err(EvalOutcome::Trapped(o.imm())),
                    Op::Unreachable => return Err(ub(UbKind::Unreachable)),
                    Op::Param | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr | Op::TlsAddr
                    | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::MaskedLoad
                    | Op::MaskedStore | Op::Gather | Op::Scatter | Op::CallIndirect | Op::TargetIntrinsic
                    | Op::Asm | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer | Op::Resume | Op::Invoke
                    | Op::InvokeIndirect | Op::TailCallIndirect | Op::AsmBr | Op::Suspend | Op::Cancelled
                    | Op::AddrSpaceCast | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard
                    | Op::GpuDeriv | Op::TexSample | Op::RayQuery | Op::DynAlloca | Op::StackSave
                    | Op::StackRestore => {
                        return Err(EvalOutcome::EvalFailed("unsupported LIR operation"));
                    }
                };
                *vals.as_mut_slice().get_mut(inst).ok_or(EvalOutcome::OutOfBounds)? = result;
                self.vec_ops += u64::from(vector);
            }
            return Err(EvalOutcome::EvalFailed("block ended without a terminator"));
        }
    }
}

/// Verify and evaluate a function with the default limits.
pub fn eval<C: CalleeProvider>(
    view: View<'_>, args: &[SimVal], mem: &mut EvalMem, callees: &C, alloc: Alloc<'_>,
) -> EvalReport {
    eval_with_config(view, args, mem, callees, InterpConfig::default(), alloc)
}

/// Verify and evaluate a function. All its callees share the same step budget.
pub fn eval_with_config<C: CalleeProvider>(
    view: View<'_>, args: &[SimVal], mem: &mut EvalMem, callees: &C, config: InterpConfig, alloc: Alloc<'_>,
) -> EvalReport {
    let writes_before = mem.writes;
    let mut data_bufs = blaze_own::LinearGuard::new(DataBuffers::new(), |map| map.drop_with(alloc));
    let mut interpreter = Interpreter {
        mem, data_bufs: &mut data_bufs, callees, config, steps: 0, vec_ops: 0, volatile: b3::Hasher::new(),
    };
    let aliases = if config.check_slice_aliasing { interpreter.mem.aliases.check_aliases(alloc) } else { Ok(()) };
    let result = aliases.and_then(|()| {
        let first = interpreter.mem.bufs.len();
        let result = crate::verify_in(view, alloc)
            .map_err(|e| EvalOutcome::EvalFailed(e.rule))
            .and_then(|verified| interpreter.run(verified, args, alloc));
        if result.is_err() {
            // Include suspended callers and any partially initialized frame.
            let count = interpreter.mem.bufs.len() - first;
            interpreter.mem.kill_stack_slots(first, count, alloc);
        }
        result
    });
    let outcome = match result {
        Ok((values, count)) => {
            let mut bits = [0; 2];
            if values.iter().take(count).zip(&mut bits).all(|(&value, dst)| {
                if let SimVal::Scalar(raw) = value { *dst = raw; true } else { false }
            }) {
                EvalOutcome::Returned(bits, count)
            } else {
                EvalOutcome::ReturnedValues(values, count)
            }
        }
        Err(outcome) => outcome,
    };
    EvalReport {
        outcome,
        memory_digest: interpreter.mem.digest(interpreter.volatile.finalize()),
        mem_writes: interpreter.mem.writes - writes_before,
        steps_executed: interpreter.steps,
        vec_ops_executed: interpreter.vec_ops,
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, AllocId, ByteState, CalleeProvider, DropWith, EvalMem, EvalOutcome, Flags, IntError,
        InterpConfig, MemAttrsRec, NoCallees, Op, RefId, RefKind, Scalar, SimVal, Ty, UbKind, View,
        arith, eval, eval_with_config, int_bin, supports_body, supports_op, ub, unmodelled_float_flags,
        width_mask,
    };
    use crate::tests::{must_ok_msg, must_some};
    use crate::builder::{Builder, MemAttrs, Param, Variadic};
    use crate::func::{BlockKind, Conv};
    use blaze_own::LinearGuard;
    use blaze_own::testing::heap;

    #[test]
    fn signed_remainder_checks_the_overflow_promise_at_lane_width() {
        for width in 1..=128 {
            let min = 1u128 << (width - 1);
            let neg_one = width_mask(width);
            assert_eq!(int_bin(Op::Umulhi, Flags::NONE, neg_one, neg_one, width, false), Ok(neg_one - 1));
            assert_eq!(int_bin(Op::Smulhi, Flags::NONE, neg_one, neg_one, width, false), Ok(0));
            assert_eq!(
                int_bin(Op::Sdiv, Flags::NONE, min, neg_one, width, false),
                Err(IntError::Trap(arith::Trap::DivOverflow)),
            );
            for op in [Op::Sdiv, Op::Srem, Op::Udiv, Op::Urem] {
                assert_eq!(int_bin(op, Flags::NONE, min, 0, width, false), Err(IntError::Trap(arith::Trap::DivByZero)));
                assert_eq!(int_bin(op, Flags::NONZERO, min, 0, width, false), Err(IntError::Promise(UbKind::ZeroViolation)));
            }
            for op in [Op::Shl, Op::Lshr, Op::Ashr, Op::Rotl, Op::Rotr] {
                assert_eq!(int_bin(op, Flags::NONE, min, u128::from(width), width, false), Ok(min));
            }
            assert_eq!(int_bin(Op::Srem, Flags::NONE, min, neg_one, width, false), Ok(0));
            assert_eq!(
                int_bin(Op::Srem, Flags::NSW, min, neg_one, width, false),
                Err(IntError::Promise(UbKind::SignedOverflow)),
            );
        }
    }

    #[test]
    fn vector_overflow_projects_independent_wrapped_values_and_mask_bits() {
        let alloc = heap().alloc();
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I32), Param::of(Ty::I8)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let ty = must_some(Ty::vector(Scalar::I8, 4));
        let x = b.vconst(ty, &[0xff01_807f]);
        let pair = b.overflow(Op::UaddOverflow, x, x);
        let sum = b.project(pair, 0);
        let bits = b.convert(Op::Bitcast, Flags::NONE, Ty::I32, sum);
        let flags = b.project(pair, 1);
        let one = b.iconst(Ty::I1, 1);
        let flags = b.insert(flags, one, 0);
        let mask = b.convert(Op::Bitmask, Flags::NONE, Ty::I8, flags);
        b.ret(&[bits, mask]);
        let func = must_ok_msg(b.finish_verified(), "verified vector overflow");
        let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
        let result = eval(func.view(), &[], &mut mem, &NoCallees, alloc);
        assert_eq!(result.outcome, EvalOutcome::Returned([0xfe02_00fe, 0b1011], 2));
    }

    #[test]
    fn half_float_arithmetic_and_reductions_use_shared_rounding() {
        assert!(unmodelled_float_flags(Op::Fmul, Flags::NNAN));
        assert!(!unmodelled_float_flags(Op::FptoSi, Flags::IN_RANGE));
        let alloc = heap().alloc();
        let mut b = Builder::new_in(64, alloc);
        let half = Param::of(Ty::F16);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[half, half]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let ty = must_some(Ty::vector(Scalar::F16, 2));
        let x = b.vconst(ty, &[0x3c00_4000]);
        let neg = b.unary(Op::Fneg, Flags::NONE, x);
        let square = b.ternary(Op::Fma, Flags::NONE, neg, neg, x);
        let lo = b.convert(Op::ReduceFmin, Flags::NONE, Ty::F16, square);
        let hi = b.convert(Op::ReduceFmax, Flags::NONE, Ty::F16, square);
        b.ret(&[lo, hi]);
        let func = must_ok_msg(b.finish_verified(), "verified half reductions");
        let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
        let result = eval(func.view(), &[], &mut mem, &NoCallees, alloc);
        assert_eq!(result.outcome, EvalOutcome::Returned([0x4000, 0x4600], 2));
    }

    #[test]
    fn freeze_does_not_weaken_a_loads_initialization_promise() {
        let alloc = heap().alloc();
        for (bits, expected) in [
            (0, EvalOutcome::Returned([0, 0], 1)),
            (MemAttrsRec::NOUNDEF, ub(UbKind::Uninitialized)),
        ] {
            let mut b = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I8)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let ptr = b.param(Ty::PTR);
            let attrs = MemAttrs { bits, ..MemAttrs::default() };
            let byte = b.load(Ty::I8, Flags::NONE, ptr, 0, attrs);
            let frozen = b.unary(Op::Freeze, Flags::NONE, byte);
            b.ret(&[frozen]);
            let func = must_ok_msg(b.finish_verified(), "verified frozen load");
            let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
            let id = mem.alloc_bytes_with_state(&[1], ByteState::Uninit, false, 0, alloc);
            let arg = SimVal::Ptr { alloc: id.0, offset: 0 };
            assert_eq!(eval(func.view(), &[arg], &mut mem, &NoCallees, alloc).outcome, expected);
        }
    }

    #[test]
    fn exclusive_slice_overlap_blocks_entry_until_release() {
        let alloc = heap().alloc();
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        b.ret(&[]);
        let func = must_ok_msg(b.finish_verified(), "verified return");
        let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
        let id = AllocId(mem.alloc_buf(8, alloc));
        let first = must_ok_msg(mem.register_exclusive_slice(id, 0, 4, alloc), "first slice");
        let adjacent = must_ok_msg(mem.register_exclusive_slice(id, 4, 4, alloc), "adjacent");
        let empty = must_ok_msg(mem.register_exclusive_slice(id, 2, 0, alloc), "empty");
        let second = must_ok_msg(mem.register_exclusive_slice(id, 3, 5, alloc), "overlap");
        let report = eval(func.view(), &[], &mut mem, &NoCallees, alloc);
        assert_eq!(report.outcome, ub(UbKind::OverlappingSliceAlias));
        assert_eq!(report.steps_executed, 0);
        mem.release_exclusive_slice(second);
        let report = eval(func.view(), &[], &mut mem, &NoCallees, alloc);
        assert_eq!(report.outcome, EvalOutcome::Returned([0, 0], 0));
        mem.release_exclusive_slice(empty);
        mem.release_exclusive_slice(adjacent);
        mem.release_exclusive_slice(first);
    }

    #[test]
    fn preflight_rejects_extra_variadic_arguments_before_frame_entry() {
        let mut b = Builder::new_in(64, heap().alloc());
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        let target_sig = b.sig(Conv::C, Variadic::Yes, &[Param::of(Ty::I32)], &[]);
        b.set_signature(sig);
        let target = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.iconst(Ty::I32, 1);
        let _ = b.call(Flags::NONE, target, target_sig, &[x, x]);
        b.ret(&[]);
        let caller = must_ok_msg(b.finish_verified(), "verified variadic call");
        assert!(!supports_body(caller.view()));
    }

    struct OneCallee<'a>(RefId, View<'a>);
    impl CalleeProvider for OneCallee<'_> {
        fn lookup_callee_from(&self, _caller: View<'_>, id: RefId) -> Option<View<'_>> {
            (id == self.0).then_some(self.1)
        }
    }

    #[test]
    fn depth_counts_only_suspended_callers() {
        let alloc = heap().alloc();
        for tail in [false, true] {
            let mut b = Builder::new_in(64, alloc);
            let word = Param::of(Ty::I32);
            let sig = b.sig(Conv::C, Variadic::No, &[word], &[word]);
            b.set_signature(sig);
            let target = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            let done = b.create_block(BlockKind::Normal);
            let step = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let n = b.param(Ty::I32);
            let zero = b.iconst(Ty::I32, 0);
            let finished = b.icmp(crate::IntCond::Eq, n, zero);
            b.br(Flags::NONE, finished, (done, &[]), (step, &[]));
            b.begin(done);
            b.ret(&[zero]);
            b.begin(step);
            let one = b.iconst(Ty::I32, 1);
            let next = b.binary(Op::Sub, Flags::NONE, n, one);
            if tail {
                b.tail_call(Flags::NONE, target, sig, &[next]);
            } else {
                let value = b.call(Flags::NONE, target, sig, &[next]);
                let incremented = b.binary(Op::Add, Flags::NONE, value, one);
                b.ret(&[incremented]);
            }
            let body = must_ok_msg(b.finish_verified(), "verified countdown");
            let provider = OneCallee(target, body.view());
            let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
            let depth = if tail { 0 } else { 64 };
            let config = InterpConfig { max_call_depth: depth, ..InterpConfig::default() };
            let report = eval_with_config(body.view(), &[SimVal::Scalar(64)], &mut mem, &provider, config, alloc);
            assert_eq!(report.outcome, EvalOutcome::Returned([u128::from(depth), 0], 1));
            if !tail {
                let report = eval_with_config(body.view(), &[SimVal::Scalar(65)], &mut mem, &provider, config, alloc);
                assert_eq!(report.outcome, EvalOutcome::OutOfFuel);
            }
        }
    }

    #[test]
    fn repeated_calls_share_a_data_address() {
        let alloc = heap().alloc();
        let ptr = Param::of(Ty::PTR);
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[ptr]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let data = b.data(&[7], 0, &[]);
        let addr = b.data_addr(data);
        b.ret(&[addr]);
        let callee = must_ok_msg(b.finish_verified(), "verified data owner");

        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I1)]);
        b.set_signature(sig);
        let target_sig = b.sig(Conv::C, Variadic::No, &[], &[ptr]);
        let target = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let left = b.call(Flags::NONE, target, target_sig, &[]);
        let right = b.call(Flags::NONE, target, target_sig, &[]);
        let same = b.icmp(crate::IntCond::Eq, left, right);
        b.ret(&[same]);
        let caller = must_ok_msg(b.finish_verified(), "verified address comparison");
        let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
        let provider = OneCallee(target, callee.view());
        let report = eval(caller.view(), &[], &mut mem, &provider, alloc);
        assert_eq!(report.outcome, EvalOutcome::Returned([1, 0], 1));
    }

    #[test]
    fn direct_calls_share_the_entry_step_budget() {
        let alloc = heap().alloc();
        let word = Param::of(Ty::I32);
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[word], &[word, word]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I32);
        let doubled = b.binary(Op::Add, Flags::NONE, x, x);
        b.ret(&[x, doubled]);
        let double = must_ok_msg(b.finish_verified(), "verified double");

        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[word], &[word, word]);
        b.set_signature(sig);
        let target = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I32);
        let result = b.call(Flags::NONE, target, sig, &[x]);
        let hi = b.project(result, 1);
        let lo = b.project(result, 0);
        b.ret(&[hi, lo]);
        let caller = must_ok_msg(b.finish_verified(), "verified caller");
        let callees = OneCallee(target, double.view());
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[word], &[word]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I32);
        b.ret(&[x]);
        let wrong = must_ok_msg(b.finish_verified(), "verified incompatible callee");
        let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
        let result = eval(caller.view(), &[SimVal::Scalar(2)], &mut mem, &OneCallee(target, wrong.view()), alloc);
        assert_eq!(result.outcome, EvalOutcome::EvalFailed("callee signature mismatch"));
        for view in [caller.view(), double.view()] {
            assert!(supports_body(view));
        }
        assert!(supports_op(Op::TailCall));
        for op in [Op::TailCallIndirect, Op::CallIndirect, Op::AtomicStore, Op::Asm] {
            assert!(!supports_op(op));
        }

        // Call, add, callee return, two projections, caller return. Parameters consume no steps.
        for (max_steps, expected) in [
            (5, EvalOutcome::OutOfFuel),
            (6, EvalOutcome::Returned([42, 21], 2)),
        ] {
            let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
            let config = InterpConfig { max_steps, ..InterpConfig::default() };
            let report = eval_with_config(
                caller.view(), &[SimVal::Scalar(21)], &mut mem, &callees, config, alloc,
            );
            assert_eq!(report.outcome, expected);
            assert_eq!(report.steps_executed, max_steps);
        }
    }

    /// The invariant: bulk copies preserve byte state, including through overlapping moves.
    /// The refinement: an overlapping memcpy is rejected before its first byte changes.
    #[test]
    fn bulk_copy_preserves_provenance_and_rejects_overlap() {
        let alloc = heap().alloc();
        for op in [Op::Memcpy, Op::Memmove] {
            let mut b: Builder<Alloc<'_>> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I16)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let src = b.param(Ty::PTR);
            let one = b.iconst(Ty::I64, 1);
            let len = b.iconst(Ty::I64, 2);
            let dst = b.ptr_add(Flags::INBOUNDS, src, one);
            b.bulk(op, Flags::NONE, dst, src, len, MemAttrs::aligned(0));
            let moved = b.load(Ty::I16, Flags::NONE, dst, 0, MemAttrs::aligned(0));
            let result = b.unary(Op::Freeze, Flags::NONE, moved);
            b.ret(&[result]);
            let func = must_ok_msg(b.finish_verified(), "verified bulk memory case");
            let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
            let id = mem.alloc_bytes_with_state(&[1, 2, 3], ByteState::Uninit, false, 0, alloc);
            let arg = SimVal::Ptr { alloc: id.0, offset: 0 };
            let report = eval(func.view(), &[arg], &mut mem, &NoCallees, alloc);
            if op == Op::Memcpy {
                assert_eq!(report.outcome, EvalOutcome::UndefinedBehavior(UbKind::OverlappingMemcpy));
                assert_eq!(report.mem_writes, 0);
                assert_eq!(mem.bytes(id), Some(&[1, 2, 3][..]));
            } else {
                assert_eq!(report.outcome, EvalOutcome::Returned([0, 0], 1));
                assert_eq!(report.mem_writes, 2);
                assert_eq!(mem.bytes(id), Some(&[1, 1, 2][..]));
            }
        }
    }

    #[test]
    fn a_future_slot_cannot_be_named_by_an_argument_and_live_only_resets_at_execution() {
        let alloc = heap().alloc();
        let mut b = Builder::new_in(32, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I8)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let arg = b.param(Ty::PTR);
        let slot = b.slot(1, 0, crate::func::SlotKind::Temp);
        let local = b.slot_addr(slot);
        let step = b.iconst(Ty::I64, 1 << 32);
        let ptr = b.ptr_add(Flags::NONE, arg, step);
        let byte = b.load(Ty::I8, Flags::NONE, ptr, 0, MemAttrs::aligned(0));
        b.store(Flags::NONE, byte, local, 0, MemAttrs::aligned(0));
        let result = b.load(Ty::I8, Flags::NONE, local, 0, MemAttrs::aligned(0));
        b.slot_dead(slot);
        b.slot_live(slot);
        b.ret(&[result]);
        let func = must_ok_msg(b.finish_verified(), "verified slot restart");
        let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
        let args = [SimVal::Ptr { alloc: 0, offset: 0 }];
        assert_eq!(eval(func.view(), &args, &mut mem, &NoCallees, alloc).outcome, ub(UbKind::DanglingPointer));
        assert_eq!(mem.alloc_bytes(&[17], false, 0, alloc), AllocId(0));
        assert_eq!(eval(func.view(), &args, &mut mem, &NoCallees, alloc).outcome, EvalOutcome::Returned([17, 0], 1));
    }

    #[test]
    fn data_relocations_have_target_width_and_aligned_addresses() {
        let alloc = heap().alloc();
        let mut b = Builder::new_in(32, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I8)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let target = b.data(&[7], 18, &[]);
        let reloc = crate::builder::DataReloc { offset: 0, target, addend: 1 << 32 };
        let data = b.data(&[0; 4], 2, &[reloc]);
        let root = b.data_addr(data);
        let attrs = MemAttrs { pointee_align: 18, ..MemAttrs::aligned(2) };
        let ptr = b.load(Ty::PTR, Flags::NONE, root, 0, attrs);
        let value = b.load(Ty::I8, Flags::NONE, ptr, 0, MemAttrs::aligned(0));
        b.ret(&[value]);
        let func = must_ok_msg(b.finish_verified(), "verified relocation");
        let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
        assert_eq!(eval(func.view(), &[], &mut mem, &NoCallees, alloc).outcome, EvalOutcome::Returned([7, 0], 1));
        assert_eq!(mem.ptr_addr(1, 0) & ((1 << 18) - 1), 0);
    }

    #[test]
    fn data_relocations_cannot_overlap() {
        let alloc = heap().alloc();
        let mut b = Builder::new_in(32, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let target = b.data(&[7], 0, &[]);
        let reloc = crate::builder::DataReloc { offset: 0, target, addend: 0 };
        let data = b.data(&[0; 5], 0, &[reloc, crate::builder::DataReloc { offset: 1, ..reloc }]);
        let root = b.data_addr(data);
        b.ret(&[root]);
        let func = must_ok_msg(b.finish_verified(), "relocations are individually in bounds");
        let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
        assert_eq!(
            eval(func.view(), &[], &mut mem, &NoCallees, alloc).outcome,
            EvalOutcome::EvalFailed("overlapping pointer relocations"),
        );
    }

    #[test]
    fn wrapped_ranges_nonnull_and_pointee_alignment_are_load_promises() {
        let alloc = heap().alloc();
        let range = MemAttrs { range: Some((254, 1)), ..MemAttrs::default() };
        let nonnull = MemAttrs { bits: MemAttrsRec::NONNULL, ..MemAttrs::default() };
        let aligned = MemAttrs { pointee_align: 2, ..MemAttrs::default() };
        let invariant = MemAttrs { bits: MemAttrsRec::INVARIANT, ..MemAttrs::default() };
        for (ty, attrs, byte, expected) in [
            (Ty::I8, range, 1, EvalOutcome::Returned([1, 0], 1)),
            (Ty::I8, range, 2, ub(UbKind::AssumedFalse)),
            (Ty::PTR, nonnull, 0, ub(UbKind::AssumedFalse)),
            (Ty::PTR, aligned, 1, ub(UbKind::MisalignedAccess)),
            (Ty::I8, invariant, 0, EvalOutcome::EvalFailed("invariance of mutable memory is unchecked")),
        ] {
            let mut b = Builder::new_in(32, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(ty)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let ptr = b.param(Ty::PTR);
            let value = b.load(ty, Flags::NONE, ptr, 0, attrs);
            b.ret(&[value]);
            let func = must_ok_msg(b.finish_verified(), "verified promised load");
            let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
            let id = mem.alloc_bytes(&[byte, 0, 0, 0], false, 0, alloc);
            let arg = SimVal::Ptr { alloc: id.0, offset: 0 };
            assert_eq!(eval(func.view(), &[arg], &mut mem, &NoCallees, alloc).outcome, expected);
        }
    }

    #[test]
    fn partial_pointer_bytes_cannot_be_reinterpreted_at_a_narrower_width() {
        let alloc = heap().alloc();
        let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
        let id = mem.alloc_buf(8, alloc);
        let ptr = SimVal::Ptr { alloc: id, offset: 1 };
        assert_eq!(mem.ptr_offset(id, -1, 1, 32, Flags::NONE), Ok(0));
        assert_eq!(mem.ptr_offset(id, -1, 1, 32, Flags::INBOUNDS), Err(ub(UbKind::OutOfBoundsPtrAdd)));
        assert_eq!(mem.ptr_offset(id, 0, 1 << 32, 32, Flags::INBOUNDS), Err(ub(UbKind::OutOfBoundsPtrAdd)));
        assert!(mem.store(id, &(0..8), ptr, 256).is_err());
        assert!(mem.store(id, &(0..8), SimVal::Scalar(1), 256).is_err());
        must_ok_msg(mem.store(id, &(0..8), ptr, 64), "stored pointer");
        assert_eq!(mem.load(id, &(0..8), Ty::PTR, 64), Ok(ptr));
        assert!(mem.load(id, &(0..4), Ty::PTR, 32).is_err());
        must_ok_msg(mem.store(id, &(1..2), SimVal::Scalar(0), 8), "partial overwrite");
        assert!(mem.load(id, &(0..8), Ty::PTR, 64).is_err());
        assert_eq!(mem.bulk_range(u32::MAX, 0, 0, 2, true, 32), Ok(0..0));
        assert_eq!(mem.bulk_range(u32::MAX, 1, 0, 2, false, 32), Err(ub(UbKind::MisalignedAccess)));
        let weak = mem.alloc_bytes(&[0; 8], false, 0, alloc).0;
        assert_eq!(mem.range(weak, 0, 1, 3, false), Ok(0..1));
        assert_eq!(mem.bulk_range(weak, 0, 0, 3, false, 32), Ok(0..0));
        assert_eq!(mem.range(weak, 1, 1, 3, false), Err(ub(UbKind::MisalignedAccess)));
        let _ = mem.alloc_bytes(&[0], false, 32, alloc);
        assert!(mem.check_layout(32).is_err());
        assert_eq!(mem.check_layout(64), Ok(()));
    }

    #[test]
    fn float_and_int_conversions_round_trip_and_saturate() {
        let alloc = heap().alloc();
        let eval_one = |op: Op, from_ty: Ty, to_ty: Ty, input_bits: u128| -> u128 {
            let mut b: Builder<Alloc<'_>> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(from_ty)], &[Param::of(to_ty)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(from_ty);
            let y = b.convert(op, Flags::NONE, to_ty, x);
            b.ret(&[y]);
            let func = must_ok_msg(b.finish_verified(), "verified conversion");
            let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
            let report = eval(func.view(), &[SimVal::Scalar(input_bits)], &mut mem, &NoCallees, alloc);
            let EvalOutcome::Returned([bits, _], 1) = report.outcome else {
                panic!("{op:?} {from_ty:?}->{to_ty:?} unexpected outcome: {:?}", report.outcome);
            };
            bits
        };

        assert_eq!(eval_one(Op::Fpext, Ty::F16, Ty::F128, 1), 16359u128 << 112);
        assert_eq!(eval_one(Op::Fptrunc, Ty::F128, Ty::F16, 16359u128 << 112), 1);
        assert_eq!(eval_one(Op::FptoSi, Ty::F128, Ty::I64, 16446u128 << 112), u128::from(i64::MAX.unsigned_abs()));
        assert_eq!(eval_one(Op::UitoFp, Ty::I8, Ty::F16, 1), 0x3c00);
        // u32 -> f64, i64 -> f64, i128 -> f64, u128 -> f64
        assert_eq!(eval_one(Op::UitoFp, Ty::I32, Ty::F64, u128::from(u32::MAX)), u128::from(f64::from(u32::MAX).to_bits()));
        assert_eq!(eval_one(Op::SitoFp, Ty::I64, Ty::F64, u128::from(u64::from_ne_bytes((-42i64).to_ne_bytes()))), u128::from((-42.0f64).to_bits()));
        assert_eq!(eval_one(Op::SitoFp, Ty::I8, Ty::F32, u128::from(u8::from_ne_bytes((-5i8).to_ne_bytes()))), u128::from((-5.0f32).to_bits()));
        // Exactly -2^127, then 2^128 - 1 rounded up to 2^128 in binary64.
        assert_eq!(eval_one(Op::SitoFp, Ty::I128, Ty::F64, 1u128 << 127), u128::from(0xc7e0_0000_0000_0000u64));
        assert_eq!(eval_one(Op::UitoFp, Ty::I128, Ty::F64, u128::MAX), u128::from(0x47f0_0000_0000_0000u64));

        // f64 -> i64, f64 -> u64, f64 -> i128, f64 -> u128 (including NaN & saturation)
        assert_eq!(eval_one(Op::FptoSi, Ty::F64, Ty::I64, u128::from((-42.9f64).to_bits())), u128::from(u64::from_ne_bytes((-42i64).to_ne_bytes())));
        assert_eq!(eval_one(Op::FptoUi, Ty::F64, Ty::I64, u128::from(42.9f64.to_bits())), 42u128);
        assert_eq!(eval_one(Op::FptoSi, Ty::F64, Ty::I128, u128::from(f64::MIN.to_bits())), 1u128 << 127);
        assert_eq!(eval_one(Op::FptoUi, Ty::F64, Ty::I128, u128::from(f64::MAX.to_bits())), u128::MAX);
        assert_eq!(eval_one(Op::FptoSi, Ty::F64, Ty::I128, u128::from(f64::NAN.to_bits())), 0u128);

        // f32 <-> f64
        assert_eq!(eval_one(Op::Fpext, Ty::F32, Ty::F64, u128::from(1.25f32.to_bits())), u128::from(1.25f64.to_bits()));
        assert_eq!(eval_one(Op::Fptrunc, Ty::F64, Ty::F32, u128::from(1.25f64.to_bits())), u128::from(1.25f32.to_bits()));
    }
}

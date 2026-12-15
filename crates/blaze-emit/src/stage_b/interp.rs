//! Deterministic reference execution of verified Stage B AIR.
#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::ops::Range;

use blaze_ids::b3;
use blaze_lir::func::{DataId, RefId, RefKind, SigId};
use blaze_lir::op::Target;
use blaze_lir::ty::{Form, Scalar};
use blaze_lir::{Block, Flags, Op, Ty, Value, View};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith};

use crate::stage_b::{
    CalleeProvider, const_float_of, const_int_of, eval_fcmp_f64, eval_icmp, guard_vec,
    sign_extend, width_mask,
};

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
    #[cfg(test)]
    return_types: [Ty; 2],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InterpConfig {
    pub max_steps: u64,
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
    alloc: u32,
    offset: i64,
    byte: u8,
}

struct Buffer {
    base: u64,
    alive: bool,
    bytes: Vec<u8>,
    states: Vec<ByteState>,
    provenance: Vec<Option<PointerByte>>,
    readonly: bool,
    is_stack_slot: bool,
    is_static_data: bool,
    align: u8,
}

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
    fn conflicts(&self) -> bool {
        let slices = self.slices.as_slice();
        slices.iter().enumerate().any(|(i, a)| {
            a.active && slices[..i].iter().any(|b| {
                b.active && a.alloc == b.alloc && overlaps(&a.range, &b.range)
            })
        })
    }
}

/// Simulated allocations. Use the same allocator for allocation, execution and cleanup.
pub struct EvalMem {
    bufs: Vec<Buffer>,
    aliases: SliceAliasTracker,
    writes: u64,
    next_base: u64,
}

impl EvalMem {
    pub const fn new() -> Self {
        Self {
            bufs: Vec::new(),
            aliases: SliceAliasTracker { slices: Vec::new() },
            writes: 0,
            next_base: 0x0001_0000,
        }
    }

    fn allocate(&mut self, len: usize, state: ByteState, readonly: bool, align: u8, alloc: Alloc<'_>) -> AllocId {
        let id = AllocId(u32::try_from(self.bufs.len()).expect("allocation ID exhausted"));
        let base = self.next_base;
        let stride = (len as u64).max(1).checked_add(0xffff)
            .expect("synthetic address stride exhausted") & !0xffff;
        self.next_base = base.checked_add(stride).expect("synthetic address space exhausted");
        with alloc = alloc {
            self.bufs.push(Buffer {
                base,
                alive: true,
                bytes: Vec::from_elem(0, len),
                states: Vec::from_elem(state, len),
                provenance: Vec::from_elem(None, len),
                readonly,
                is_stack_slot: false,
                is_static_data: false,
                align,
            });
        }
        id
    }

    pub fn alloc_buf(&mut self, len: usize, alloc: Alloc<'_>) -> u32 {
        self.allocate(len, ByteState::Init, false, 16, alloc).0
    }

    pub fn alloc_bytes(&mut self, bytes: &[u8], readonly: bool, align: u8, alloc: Alloc<'_>) -> AllocId {
        self.alloc_bytes_with_state(bytes, ByteState::Init, readonly, align, alloc)
    }

    /// Seed external memory. Alignment is a base-two exponent.
    pub fn alloc_bytes_with_state(
        &mut self, bytes: &[u8], state: ByteState, readonly: bool, align: u8, alloc: Alloc<'_>,
    ) -> AllocId {
        let id = self.allocate(bytes.len(), state, readonly, align, alloc);
        self.bufs[id.0 as usize].bytes.as_mut_slice().copy_from_slice(bytes);
        id
    }

    #[cfg(test)]
    fn alloc_elements<const N: usize, T: Copy>(
        &mut self, alloc: Alloc<'_>,
        elems: &[T],
        encode: impl Fn(T) -> [u8; N],
    ) -> u32 {
        let id = self.alloc_buf(core::mem::size_of_val(elems), alloc);
        for (&elem, dest) in elems.iter().zip(self.bufs[id as usize].bytes.as_mut_slice().chunks_exact_mut(N)) {
            dest.copy_from_slice(&encode(elem));
        }
        id
    }

    #[cfg(test)]
    pub(crate) fn alloc_i32_slice(&mut self, elems: &[i32], alloc: Alloc<'_>) -> u32 {
        self.alloc_elements(alloc, elems, i32::to_le_bytes)
    }

    #[cfg(test)]
    pub(crate) fn alloc_i64_slice(&mut self, elems: &[i64], alloc: Alloc<'_>) -> u32 {
        self.alloc_elements(alloc, elems, i64::to_le_bytes)
    }

    #[cfg(test)]
    pub(crate) fn alloc_f32_slice(&mut self, elems: &[f32], alloc: Alloc<'_>) -> u32 {
        self.alloc_elements(alloc, elems, f32::to_le_bytes)
    }

    pub fn bytes(&self, id: AllocId) -> Option<&[u8]> {
        let buf = self.bufs.get(id.0 as usize)?;
        buf.alive.then_some(buf.bytes.as_slice())
    }

    #[cfg(test)]
    pub(crate) fn checked_read(&self, id: u32, offset: i64, len: usize) -> Result<&[u8], EvalOutcome> {
        let range = self.range(id, offset, len, 0, false)?;
        let buf = &self.bufs[id as usize];
        check_byte_states([&buf.states.as_slice()[range.clone()]])?;
        Ok(&buf.bytes.as_slice()[range])
    }

    #[cfg(test)]
    pub(crate) fn write_bytes(&mut self, id: u32, offset: i64, bytes: &[u8]) -> Result<(), EvalOutcome> {
        let range = self.range(id, offset, bytes.len(), 0, true)?;
        let buf = &mut self.bufs[id as usize];
        buf.bytes.as_mut_slice()[range.clone()].copy_from_slice(bytes);
        buf.states.as_mut_slice()[range.clone()].fill(ByteState::Init);
        buf.provenance.as_mut_slice()[range].fill(None);
        self.writes += bytes.len() as u64;
        Ok(())
    }

    pub fn register_exclusive_slice(
        &mut self,
        id: AllocId,
        offset: usize,
        len: usize,
        alloc: Alloc<'_>,
    ) -> Result<usize, EvalOutcome> {
        let offset = i64::try_from(offset).map_err(|_| EvalOutcome::OutOfBounds)?;
        let range = self.range(id.0, offset, len, 0, true)?;
        let token = self.aliases.slices.len();
        with alloc = alloc {
            self.aliases.slices.push(ExclusiveSlice { alloc: id, range, active: true });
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
        let buf = self.bufs.get(id as usize).filter(|b| b.alive)
            .ok_or(ub(UbKind::DanglingPointer))?;
        let start = usize::try_from(offset).map_err(|_| EvalOutcome::OutOfBounds)?;
        let end = start.checked_add(len).filter(|&end| end <= buf.bytes.len())
            .ok_or(EvalOutcome::OutOfBounds)?;
        if align > buf.align || (u128::from(start as u64) & width_mask(u32::from(align))) != 0 {
            return Err(ub(UbKind::MisalignedAccess));
        }
        if write && buf.readonly && len != 0 {
            return Err(ub(UbKind::ReadonlyWrite));
        }
        Ok(start..end)
    }

    fn digest(&self, volatile_digest: [u8; 32]) -> [u8; 32] {
        let mut hash = b3::Hasher::new();
        for (i, buf) in self.bufs.iter().enumerate().filter(|(_, b)| b.alive && !b.is_static_data) {
            hash.update(&(i as u64).to_le_bytes());
            hash.update(&(buf.bytes.len() as u64).to_le_bytes());
            buf.hash_bytes(&mut hash, &(0..buf.bytes.len()));
        }
        hash.update(&volatile_digest);
        hash.finalize()
    }

    #[cfg(test)]
    pub(crate) fn free(self, alloc: Alloc<'_>) {
        self.drop_with(alloc);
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
        for i in range.clone() {
            match self.states[i] {
                ByteState::Uninit => {
                    hash.update(&[0]);
                }
                ByteState::Poison => {
                    hash.update(&[2]);
                }
                ByteState::Init => {
                    hash.update(&[1, self.bytes[i], u8::from(self.provenance[i].is_some())]);
                    if let Some(p) = self.provenance[i] {
                        hash.update(&p.alloc.to_le_bytes());
                        hash.update(&p.offset.to_le_bytes());
                        hash.update(&[p.byte]);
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
    width_mask(len as u32) as u32
}

fn read_bits(bytes: &[u8], start: usize, width: u32) -> u128 {
    if start.is_multiple_of(8) && width.is_multiple_of(8) {
        let mut raw = [0; 16];
        let len = width as usize / 8;
        raw[..len].copy_from_slice(&bytes[start / 8..start / 8 + len]);
        return u128::from_le_bytes(raw);
    }
    (0..width as usize).rev().fold(0, |acc, bit| {
        let i = start + bit;
        (acc << 1) | u128::from((bytes[i / 8] >> (i % 8)) & 1)
    })
}

fn write_bits(bytes: &mut [u8], start: usize, width: u32, value: u128) {
    if start.is_multiple_of(8) && width.is_multiple_of(8) {
        let len = width as usize / 8;
        bytes[start / 8..start / 8 + len].copy_from_slice(&value.to_le_bytes()[..len]);
        return;
    }
    for bit in 0..width as usize {
        let i = start + bit;
        let mask = 1 << (i % 8);
        bytes[i / 8] = (bytes[i / 8] & !mask) | ((((value >> bit) as u8) & 1) << (i % 8));
    }
}

fn lane(value: SimVal, index: usize, width: u32) -> Result<u128, EvalOutcome> {
    if let SimVal::Vec { bytes, init_mask, .. } = value {
        let start = index * width as usize;
        let end = start + width as usize;
        let mask = byte_mask(end.div_ceil(8)) & !byte_mask(start / 8);
        if mask & !init_mask != 0 {
            return Err(ub(UbKind::Uninitialized));
        }
        Ok(read_bits(&bytes, start, width))
    } else {
        scalar(value)
    }
}

fn vector_shape(ty: Ty, ptr_bits: u32) -> Result<(usize, u32), EvalOutcome> {
    let width = ty.lane().bits(ptr_bits);
    if ty.form() != Form::Vector || ty.bits(ptr_bits) > 256 || !(1..=128).contains(&width) {
        return Err(EvalOutcome::EvalFailed("unsupported vector shape"));
    }
    Ok((ty.lanes() as usize, width))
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
        write_bits(&mut bytes, i * width as usize, width, f(i)?);
    }
    Ok(SimVal::Vec { bytes, init_mask: byte_mask((lanes * width as usize).div_ceil(8)), ty })
}

// Shared by execution and preflight so unsupported instructions cannot drift.
macro_rules! unsupported_stage_b_ops {
    () => {(
        Op::Umulhi | Op::Smulhi | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow
        | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow | Op::Sqrt | Op::Floor | Op::Ceil
        | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Expose
        | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr | Op::TlsAddr | Op::AtomicLoad
        | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::ReduceFmin
        | Op::ReduceFmax | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter
        | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm | Op::FrameAddress | Op::ReturnAddress
        | Op::StackPointer | Op::Resume | Op::Invoke | Op::InvokeIndirect | Op::TailCallIndirect
        | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast | Op::GpuBarrier
        | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample
        | Op::RayQuery | Op::DynAlloca | Op::StackSave | Op::StackRestore
    )};
}

macro_rules! int_binary_ops {
    () => {(
        Op::Add | Op::Sub | Op::Mul | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::And | Op::Or
        | Op::Xor | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umin | Op::Umax | Op::Smin
        | Op::Smax | Op::UaddSat | Op::UsubSat | Op::SaddSat | Op::SsubSat
    )};
}

macro_rules! float_binary_ops {
    () => {(
        Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum
        | Op::Fmaximum | Op::Fcopysign
    )};
}

macro_rules! unary_ops {
    () => {(
        Op::Neg | Op::Not | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Fneg | Op::Fabs
    )};
}

macro_rules! reduction_ops {
    () => {(
        Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin
        | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul
    )};
}

macro_rules! branch_ops {
    () => {(
        Op::Jump | Op::Br | Op::Switch
    )};
}

macro_rules! direct_ops {
    () => {(
        Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null | Op::Uninit
        | Op::Freeze | Op::Assume | Op::SlotAddr | Op::SlotLive | Op::SlotDead | Op::PtrAdd | Op::Load
        | Op::Store | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi
        | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Icmp | Op::Fcmp | Op::Select | Op::Splat
        | Op::Insert | Op::Extract | Op::Shuffle | Op::Swizzle | Op::Bitmask | Op::Call | Op::Project
        | Op::Return | Op::Trap | Op::Unreachable | Op::Param | Op::TailCall
    )};
}

macro_rules! memory_ops {
    () => {(
        Op::DataAddr | Op::PtrAddr | Op::Memcmp | Op::Memcpy | Op::Memmove | Op::Memset
    )};
}

macro_rules! other_ops {
    () => {(direct_ops!() | memory_ops!() | unsupported_stage_b_ops!())};
}

fn int_bin(
    op: Op, flags: Flags, a: u128, b: u128, width: u32, strict: bool,
) -> Result<u128, EvalOutcome> {
    let mask = width_mask(width);
    let a = a & mask;
    let b = b & mask;
    let sa = sign_extend(a, width);
    let sb = sign_extend(b, width);
    let min = sign_extend(1 << (width - 1), width);
    let max = !min;
    let checked = |unsigned: Option<u128>, signed: Option<i128>, wrapped| {
        let signed_overflow = !signed.is_some_and(|s| (min..=max).contains(&s));
        let unsigned_overflow = !unsigned.is_some_and(|u| u <= mask);
        if flags.contains(Flags::NSW) && signed_overflow {
            return Err(ub(UbKind::SignedOverflow));
        }
        if flags.contains(Flags::NUW) && unsigned_overflow {
            return Err(ub(UbKind::UnsignedOverflow));
        }
        if strict && (signed_overflow || unsigned_overflow) {
            return Err(EvalOutcome::ArithTrap);
        }
        Ok(wrapped)
    };
    if matches!(op, Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem) && b == 0 {
        return Err(if flags.contains(Flags::NONZERO) {
            ub(UbKind::ZeroViolation)
        } else {
            EvalOutcome::ArithTrap
        });
    }
    let shift = || {
        if flags.contains(Flags::IN_RANGE) && b >= u128::from(width) {
            return Err(ub(UbKind::ShiftOutOfRange));
        }
        let n = (b % u128::from(width)) as u32;
        if matches!(op, Op::Lshr | Op::Ashr)
            && flags.contains(Flags::EXACT) && a & width_mask(n) != 0
        {
            return Err(ub(UbKind::InexactOp));
        }
        Ok(n)
    };
    let result = match op {
        Op::Add => checked(a.checked_add(b), sa.checked_add(sb), a.wrapping_add(b))?,
        Op::Sub => checked(a.checked_sub(b), sa.checked_sub(sb), a.wrapping_sub(b))?,
        Op::Mul => checked(a.checked_mul(b), sa.checked_mul(sb), a.wrapping_mul(b))?,
        Op::Urem => a % b,
        Op::Srem => sa.wrapping_rem(sb) as u128,
        Op::Udiv => {
            if flags.contains(Flags::EXACT) && a % b != 0 {
                return Err(ub(UbKind::InexactOp));
            }
            a / b
        }
        Op::Sdiv => {
            if sa == min && sb == -1 {
                return Err(if flags.contains(Flags::NSW) {
                    ub(UbKind::SignedOverflow)
                } else {
                    EvalOutcome::ArithTrap
                });
            }
            if flags.contains(Flags::EXACT) && sa % sb != 0 {
                return Err(ub(UbKind::InexactOp));
            }
            (sa / sb) as u128
        }
        Op::And => a & b,
        Op::Or => {
            if flags.contains(Flags::DISJOINT) && a & b != 0 {
                return Err(ub(UbKind::DisjointViolation));
            }
            a | b
        }
        Op::Xor => a ^ b,
        Op::Shl => {
            let n = shift()?;
            if flags.contains(Flags::NUW) && a >> (width - n - 1) > 1 {
                return Err(ub(UbKind::UnsignedOverflow));
            }
            let shifted = a << n;
            if flags.contains(Flags::NSW) && sign_extend(shifted, width) >> n != sa {
                return Err(ub(UbKind::SignedOverflow));
            }
            shifted
        }
        Op::Lshr => a >> shift()?,
        Op::Ashr => (sa >> shift()?) as u128,
        Op::Rotl | Op::Rotr => {
            let n = (b % u128::from(width)) as u32;
            if n == 0 { a }
            else if op == Op::Rotl { (a << n) | (a >> (width - n)) }
            else { (a >> n) | (a << (width - n)) }
        }
        Op::Umin => a.min(b),
        Op::Umax => a.max(b),
        Op::Smin => sa.min(sb) as u128,
        Op::Smax => sa.max(sb) as u128,
        Op::UaddSat => a.saturating_add(b).min(mask),
        Op::UsubSat => a.saturating_sub(b),
        Op::SaddSat => sa.saturating_add(sb).clamp(min, max) as u128,
        Op::SsubSat => sa.saturating_sub(sb).clamp(min, max) as u128,
        float_binary_ops!() | unary_ops!() | reduction_ops!() | branch_ops!()
        | other_ops!() => return Err(EvalOutcome::EvalFailed("unsupported integer binary operation")),
    };
    Ok(result & mask)
}

fn int_unary(op: Op, flags: Flags, a: u128, width: u32, strict: bool) -> Result<u128, EvalOutcome> {
    let mask = width_mask(width);
    let a = a & mask;
    let result = match op {
        Op::Neg => {
            if a == 1 << (width - 1) {
                if flags.contains(Flags::NSW) {
                    return Err(ub(UbKind::SignedOverflow));
                }
                if strict {
                    return Err(EvalOutcome::ArithTrap);
                }
            }
            a.wrapping_neg()
        }
        Op::Not => !a,
        Op::Clz | Op::Ctz => {
            if a == 0 && flags.contains(Flags::NONZERO) {
                return Err(ub(UbKind::ZeroViolation));
            }
            let count = if op == Op::Clz {
                a.leading_zeros() - (128 - width)
            } else {
                a.trailing_zeros().min(width)
            };
            u128::from(count)
        }
        Op::Popcnt => u128::from(a.count_ones()),
        Op::Bswap if width < 16 => a,
        Op::Bswap => a.swap_bytes() >> (128 - width),
        Op::Bitrev => a.reverse_bits() >> (128 - width),
        Op::Fneg => a ^ (1 << (width - 1)),
        Op::Fabs => a & !(1 << (width - 1)),
        int_binary_ops!() | float_binary_ops!() | reduction_ops!() | branch_ops!()
        | other_ops!() => return Err(EvalOutcome::EvalFailed("unsupported unary operation")),
    };
    Ok(result & mask)
}

#[derive(Clone, Copy)]
enum Precision {
    Single,
    Double,
}

fn precision(ty: Ty) -> Result<Precision, EvalOutcome> {
    match ty.elem() {
        Scalar::F32 => Ok(Precision::Single),
        Scalar::F64 => Ok(Precision::Double),
        Scalar::None | Scalar::I1 | Scalar::I8 | Scalar::I16 | Scalar::I32 | Scalar::I64
        | Scalar::I128 | Scalar::F16 | Scalar::F128 | Scalar::Ptr | Scalar::Tex2d
        | Scalar::Sampler | Scalar::Tlas => Err(EvalOutcome::EvalFailed("unsupported floating-point width")),
    }
}

fn float_value(ty: Ty, bits: u128) -> Result<f64, EvalOutcome> {
    match precision(ty)? {
        Precision::Single => Ok(f64::from(f32::from_bits(bits as u32))),
        Precision::Double => Ok(f64::from_bits(bits as u64)),
    }
}

fn int_to_float(op: Op, bits: u128, from_width: u32, to: Ty) -> Result<u128, EvalOutcome> {
    let raw = bits & width_mask(from_width);
    match (op == Op::SitoFp, precision(to)?) {
        (true, Precision::Single) => Ok(u128::from((sign_extend(raw, from_width) as f32).to_bits())),
        (true, Precision::Double) => Ok(u128::from((sign_extend(raw, from_width) as f64).to_bits())),
        (false, Precision::Single) => Ok(u128::from((raw as f32).to_bits())),
        (false, Precision::Double) => Ok(u128::from((raw as f64).to_bits())),
    }
}

fn float_to_int(op: Op, flags: Flags, value: f64, width: u32) -> Result<u128, EvalOutcome> {
    let signed = op == Op::FptoSi;
    let upper = f64::from_bits((1023 + u64::from(width - u32::from(signed))) << 52);
    let lower = if signed { -upper } else { 0.0 };
    if flags.contains(Flags::IN_RANGE) {
        // The integer is rounded toward zero. At large widths, lower - 1 rounds to lower.
        let above_min = value >= lower || value > lower - 1.0;
        if !(above_min && value < upper) {
            return Err(ub(UbKind::FloatToIntOutOfRange));
        }
    }
    let mask = width_mask(width);
    if signed {
        let max = (mask >> 1) as i128;
        Ok((value as i128).clamp(-max - 1, max) as u128 & mask)
    } else {
        Ok((value as u128).min(mask))
    }
}

fn float_bin(op: Op, ty: Ty, a: u128, b: u128) -> Result<u128, EvalOutcome> {
    // Arithmetic must round at the lane's own precision.
    macro_rules! evaluate {
        ($float:ty, $bits:ty) => {{
            let a = <$float>::from_bits(a as $bits);
            let b = <$float>::from_bits(b as $bits);
            let result = match op {
                Op::Fadd => a + b,
                Op::Fsub => a - b,
                Op::Fmul => a * b,
                Op::Fdiv => a / b,
                Op::Frem => a % b,
                Op::FminNum => a.min(b),
                Op::FmaxNum => a.max(b),
                Op::Fcopysign => a.copysign(b),
                Op::Fminimum | Op::Fmaximum if a.is_nan() || b.is_nan() => a + b,
                Op::Fminimum if a == b => <$float>::from_bits(a.to_bits() | b.to_bits()),
                Op::Fmaximum if a == b => <$float>::from_bits(a.to_bits() & b.to_bits()),
                Op::Fminimum => a.min(b),
                Op::Fmaximum => a.max(b),
                int_binary_ops!() | unary_ops!() | reduction_ops!() | branch_ops!()
                | other_ops!() => return Err(EvalOutcome::EvalFailed("unsupported floating-point operation")),
            };
            Ok(u128::from(result.to_bits()))
        }};
    }
    match precision(ty)? {
        Precision::Single => evaluate!(f32, u32),
        Precision::Double => evaluate!(f64, u64),
    }
}

impl EvalMem {
    fn ptr_addr(&self, id: u32, offset: i64) -> u64 {
        let base = self.bufs.get(id as usize).map_or(0, |buf| buf.base);
        base.wrapping_add(offset as u64)
    }

    fn materialize_data(
        &mut self, view: View<'_>, reference: RefId, data_bufs: &mut [Option<u32>], alloc: Alloc<'_>,
    ) -> Result<u32, EvalOutcome> {
        let reference = view.reference(reference);
        if reference.kind != RefKind::Data as u32 {
            return Err(EvalOutcome::EvalFailed("unsupported data relocation target"));
        }
        let data = DataId(reference.place);
        if let Some(id) = data_bufs[data.index()] {
            return Ok(id);
        }
        let id = self.alloc_bytes(view.data_bytes_of(data), true, view.datas[data.index()].align as u8, alloc).0;
        // Publish the allocation before recursing so self-references and cycles resolve.
        data_bufs[data.index()] = Some(id);
        self.bufs[id as usize].is_static_data = true;
        let ptr_len = view.head.ptr_bits as usize / 8;
        for reloc in view.data_relocs_of(data) {
            let target = self.materialize_data(view, RefId(reloc.target), data_bufs, alloc)?;
            let address = self.ptr_addr(target, reloc.addend).to_le_bytes();
            let start = reloc.offset as usize;
            let range = start..start + ptr_len;
            let buf = &mut self.bufs[id as usize];
            buf.bytes.as_mut_slice()[range.clone()].copy_from_slice(&address[..ptr_len]);
            for (byte, tag) in buf.provenance.as_mut_slice()[range].iter_mut().enumerate() {
                *tag = Some(PointerByte { alloc: target, offset: reloc.addend, byte: byte as u8 });
            }
        }
        Ok(id)
    }

    fn allocator_call(
        &mut self, name: &str, args: &[SimVal], alloc: Alloc<'_>,
    ) -> Result<Option<SimVal>, EvalOutcome> {
        if matches!(name, "__rust_alloc" | "__rust_alloc_zeroed") {
            let [size, align] = args else {
                return Err(EvalOutcome::EvalFailed("invalid allocator call"));
            };
            let size = usize::try_from(scalar(*size)?).map_err(|_| EvalOutcome::OutOfBounds)?;
            let align = scalar(*align)?;
            let align = if align.is_power_of_two() { align.trailing_zeros() as u8 } else { 4 };
            let state = if name == "__rust_alloc" { ByteState::Uninit } else { ByteState::Init };
            let id = self.allocate(size, state, false, align, alloc);
            Ok(Some(SimVal::Ptr { alloc: id.0, offset: 0 }))
        } else if name == "__rust_dealloc" {
            let [ptr, size, align] = args else {
                return Err(EvalOutcome::EvalFailed("invalid allocator call"));
            };
            let (id, offset) = pointer(*ptr)?;
            let _ = (scalar(*size)?, scalar(*align)?);
            if offset != 0 {
                return Err(EvalOutcome::EvalFailed("dealloc of non-base pointer"));
            }
            let idx = id as usize;
            if idx >= self.bufs.len() || !self.bufs[idx].alive {
                return Err(ub(UbKind::DanglingPointer));
            }
            let buf = &mut self.bufs[idx];
            if buf.is_stack_slot || buf.readonly {
                return Err(EvalOutcome::EvalFailed("dealloc of non-heap buffer"));
            }
            buf.kill(alloc);
            Ok(Some(SimVal::Uninit))
        } else {
            Ok(None)
        }
    }

    fn kill_stack_slots(&mut self, slots: Range<usize>, alloc: Alloc<'_>) {
        for buf in &mut self.bufs.as_mut_slice()[slots] {
            if buf.is_stack_slot {
                buf.kill(alloc);
            }
        }
    }

    fn load(
        &self, id: u32, range: &Range<usize>, ty: Ty, ptr_bits: u32,
    ) -> Result<SimVal, EvalOutcome> {
        let buf = &self.bufs[id as usize];
        let data = &buf.bytes.as_slice()[range.clone()];
        let states = &buf.states.as_slice()[range.clone()];
        if states.contains(&ByteState::Poison) {
            return Ok(SimVal::Poison(UbKind::PoisonedByte));
        }
        let bits = ty.bits(ptr_bits);
        if ty.is_vector() {
            let mut bytes = [0; 32];
            let mut init_mask = 0;
            for (i, (&byte, &state)) in data.iter().zip(states).enumerate() {
                if state == ByteState::Init {
                    bytes[i] = byte;
                    init_mask |= 1 << i;
                }
            }
            return Ok(SimVal::Vec { bytes, init_mask, ty });
        }
        if states.contains(&ByteState::Uninit) {
            return Ok(SimVal::Uninit);
        }
        let raw = read_bits(data, 0, bits);
        if ty.is_ptr() {
            let provenance = &buf.provenance.as_slice()[range.clone()];
            if let Some(first) = provenance[0] {
                if provenance.iter().enumerate().all(|(byte, p)| {
                    *p == Some(PointerByte { byte: byte as u8, ..first })
                }) {
                    return Ok(SimVal::Ptr { alloc: first.alloc, offset: first.offset });
                }
            }
            return Ok(SimVal::Ptr { alloc: u32::MAX, offset: raw as i64 });
        }
        Ok(SimVal::Scalar(raw))
    }

    fn store(
        &mut self, id: u32, range: &Range<usize>, value: SimVal, bits: u32,
    ) -> Result<(), EvalOutcome> {
        let mut bytes = [0; 32];
        let ptr = match value {
            SimVal::Ptr { alloc, offset } => {
                write_bits(&mut bytes, 0, bits, u128::from(self.ptr_addr(alloc, offset)));
                Some((alloc, offset))
            }
            SimVal::Vec { bytes: data, init_mask, .. } => {
                if byte_mask(range.len()) & !init_mask != 0 {
                    return Err(ub(UbKind::Uninitialized));
                }
                bytes = data;
                None
            }
            SimVal::Uninit => None,
            other => {
                write_bits(&mut bytes, 0, bits, scalar(other)?);
                None
            }
        };
        let buf = &mut self.bufs[id as usize];
        buf.bytes.as_mut_slice()[range.clone()].copy_from_slice(&bytes[..range.len()]);
        let state = if value == SimVal::Uninit { ByteState::Uninit } else { ByteState::Init };
        buf.states.as_mut_slice()[range.clone()].fill(state);
        for (byte, tag) in buf.provenance.as_mut_slice()[range.clone()].iter_mut().enumerate() {
            *tag = ptr.map(|(alloc, offset)| PointerByte { alloc, offset, byte: byte as u8 });
        }
        self.writes += range.len() as u64;
        Ok(())
    }

    fn transfer(
        &mut self, op: Op, dst: u32, to: &Range<usize>, src: u32, from: &Range<usize>,
    ) -> Result<(), EvalOutcome> {
        let len = to.len();
        let overlap = dst == src && overlaps(to, from);
        if op == Op::Memcpy && overlap {
            return Err(ub(UbKind::OverlappingMemcpy));
        }
        for i in 0..len {
            let i = if overlap && to.start > from.start { len - i - 1 } else { i };
            let source = &self.bufs[src as usize];
            let j = from.start + i;
            let (byte, state, provenance) = (source.bytes[j], source.states[j], source.provenance[j]);
            let dest = &mut self.bufs[dst as usize];
            let j = to.start + i;
            dest.bytes[j] = byte;
            dest.states[j] = state;
            dest.provenance[j] = provenance;
        }
        self.writes += len as u64;
        Ok(())
    }
}

fn initialized(value: SimVal, ptr_bits: u32) -> Result<SimVal, EvalOutcome> {
    match value {
        SimVal::Uninit => Err(ub(UbKind::Uninitialized)),
        SimVal::Poison(kind) => Err(ub(kind)),
        SimVal::Vec { init_mask, ty, .. }
            if byte_mask(ty.bits(ptr_bits).div_ceil(8) as usize) & !init_mask != 0 =>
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
                init_mask: byte_mask(ty.bits(ptr_bits).div_ceil(8) as usize),
                ty,
            })
        }
        SimVal::Scalar(_) | SimVal::Ptr { .. } => Ok(value),
    }
}

fn words_bits(words: &[u32]) -> u128 {
    words.iter().rev().fold(0, |bits, &word| (bits << 32) | u128::from(word))
}

fn load_only_frozen(view: View<'_>, load: usize) -> bool {
    let mut frozen = false;
    for inst in 0..view.len() {
        let mut uses_load = false;
        view.each_value(inst, |v| uses_load |= v as usize == load);
        if uses_load {
            if view.op(inst) != Op::Freeze {
                return false;
            }
            frozen = true;
        }
    }
    frozen
}

fn take_edge(
    view: View<'_>, target: Target<'_>, vals: &mut [SimVal], scratch: &mut Vec<SimVal>,
    alloc: Alloc<'_>,
) -> Block {
    scratch.clear();
    for arg in target.args.iter() {
        with alloc = alloc { scratch.push(vals[arg.index()]); }
    }
    for (param, &value) in view.params(target.block).zip(scratch.as_slice()) {
        vals[param] = value;
    }
    target.block
}

type Returns = ([SimVal; 2], usize);

struct Interpreter<'m, C> {
    mem: &'m mut EvalMem,
    callees: &'m C,
    config: InterpConfig,
    steps: u64,
    vec_ops: u64,
    volatile: b3::Hasher,
}

// Each operand of a verified body has an SSA definition, including block parameters.
// Checking each definition once also covers source types of conversions and extracts.
fn stage_b_value(ty: Ty, ptr_bits: u32) -> bool {
    let numeric = ty.is_int() || (ty.is_float() && precision(ty).is_ok());
    match ty.form() {
        Form::Scalar => numeric || ty == Ty::PTR,
        // Initialization is tracked per byte. Neighboring lanes must never share one.
        Form::Vector => numeric && vector_shape(ty, ptr_bits).is_ok_and(|(_, width)| width >= 8),
        Form::Scalable | Form::Compound => false,
    }
}

/// Check every local shape before claiming that a closed program can run directly.
pub fn supports_stage_b_body(view: View<'_>) -> bool {
    let ptr_bits = view.head.ptr_bits;
    let signature = |id| {
        let sig = view.sig(id);
        sig.rets.len() <= 2 && sig.params.iter().chain(sig.rets).all(|p| stage_b_value(Ty(p.ty), ptr_bits))
    };
    signature(SigId(view.head.sig)) && (0..view.len()).all(|i| {
        let op = view.op(i);
        if !supports_stage_b_op(op) || view.flags(i).contains(Flags::VOLATILE) {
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
        let ty = view.ty(Value(i as u32));
        ty.is_none() || stage_b_value(ty, ptr_bits)
    })
}

/// Operations eligible for isolated direct execution of verified Stage B bodies.
/// The caller must bound frame storage and resolve
/// every direct call to a signature-compatible body in the same closed program.
fn supports_stage_b_op(op: Op) -> bool {
    match op {
        direct_ops!() | int_binary_ops!() | float_binary_ops!() | unary_ops!()
        | reduction_ops!() | branch_ops!() => true,
        memory_ops!() | unsupported_stage_b_ops!() => false,
    }
}

impl<C: CalleeProvider> Interpreter<'_, C> {
    fn volatile_access(&mut self, op: Op, id: u32, range: &Range<usize>) {
        self.volatile.update(&[op as u8]);
        self.volatile.update(&id.to_le_bytes());
        self.volatile.update(&(range.start as u64).to_le_bytes());
        self.volatile.update(&(range.len() as u64).to_le_bytes());
        self.mem.bufs[id as usize].hash_bytes(&mut self.volatile, range);
    }

    fn frame(&mut self, view: View<'_>, args: &[SimVal], depth: u32, alloc: Alloc<'_>) -> Result<Returns, EvalOutcome> {
        if depth > self.config.max_call_depth {
            return Err(EvalOutcome::OutOfFuel);
        }
        let first = self.mem.bufs.len();
        let result = self.run(view, args, depth, alloc);
        self.mem.kill_stack_slots(first..first + view.slots.len(), alloc);
        result
    }

    fn run(&mut self, view: View<'_>, args: &[SimVal], depth: u32, alloc: Alloc<'_>) -> Result<Returns, EvalOutcome> {
        let ptr_bits = view.head.ptr_bits;
        let mut vals = guard_vec(with alloc = alloc { Vec::from_elem(SimVal::Uninit, view.len()) }, alloc);
        let mut pairs = guard_vec(with alloc = alloc { Vec::<(usize, Returns)>::new() }, alloc);
        let mut data_bufs = guard_vec(with alloc = alloc { Vec::from_elem(None, view.datas.len()) }, alloc);
        let mut scratch = guard_vec(with alloc = alloc { Vec::new() }, alloc);
        // Frame slots form a contiguous allocation range before any heap or static allocations.
        let first_slot = self.mem.bufs.len();
        for slot in view.slots {
            let id = self.mem.allocate(slot.size as usize, ByteState::Uninit, false, slot.align, alloc);
            self.mem.bufs[id.0 as usize].is_stack_slot = true;
        }
        for inst in 0..view.len() {
            if view.op(inst) == Op::SlotLive {
                let slot = view.operands(inst).slot().index();
                self.mem.bufs[first_slot + slot].alive = false;
            }
        }
        let params = view.params(Block(0));
        if params.len() != args.len() {
            return Err(EvalOutcome::EvalFailed("argument count mismatch"));
        }
        for (p, &arg) in params.zip(args) {
            vals[p] = arg;
        }
        let mut block = Block(0);
        'blocks: loop {
            for inst in view.params(block).end..view.block(block).end {
                if self.steps >= self.config.max_steps {
                    return Err(EvalOutcome::OutOfFuel);
                }
                self.steps += 1;
                let op = view.op(inst);
                let flags = view.flags(inst);
                let ty = view.ty(Value(inst as u32));
                let mut o = view.operands(inst);
                let width = ty.lane().bits(ptr_bits);
                let mut vector = ty.is_vector();
                let attrs = view.mem_attrs(inst).copied().unwrap_or_default();
                let result = match op {
                    Op::Iconst | Op::IconstWide => SimVal::Scalar(
                        const_int_of(view, inst).ok_or(EvalOutcome::EvalFailed("integer constant"))?.0,
                    ),
                    Op::Fconst | Op::FconstWide => SimVal::Scalar(
                        const_float_of(view, inst).ok_or(EvalOutcome::EvalFailed("float constant"))?.0,
                    ),
                    Op::Vconst => {
                        vector_shape(ty, ptr_bits)?;
                        let mut bytes = [0; 32];
                        for (dst, word) in bytes.chunks_exact_mut(4).zip(o.constant()) {
                            dst.copy_from_slice(&word.to_le_bytes());
                        }
                        SimVal::Vec { bytes, init_mask: byte_mask(ty.bits(ptr_bits).div_ceil(8) as usize), ty }
                    }
                    Op::Null => SimVal::Ptr { alloc: u32::MAX, offset: 0 },
                    Op::Uninit => SimVal::Uninit,
                    Op::Freeze => freeze(vals[o.value().index()], ty, ptr_bits)?,
                    Op::Assume => {
                        if scalar(vals[o.value().index()])? == 0 {
                            return Err(ub(UbKind::AssumedFalse));
                        }
                        SimVal::Uninit
                    }
                    Op::DataAddr => {
                        let id = self.mem.materialize_data(view, o.reference(), data_bufs.as_mut_slice(), alloc)?;
                        SimVal::Ptr { alloc: id, offset: 0 }
                    }
                    Op::SlotAddr => SimVal::Ptr { alloc: (first_slot + o.slot().index()) as u32, offset: 0 },
                    Op::SlotLive | Op::SlotDead => {
                        let slot = o.slot().index();
                        let buf = &mut self.mem.bufs[first_slot + slot];
                        buf.alive = op == Op::SlotLive;
                        buf.bytes.as_mut_slice().fill(0);
                        buf.states.as_mut_slice().fill(ByteState::Uninit);
                        buf.provenance.as_mut_slice().fill(None);
                        SimVal::Uninit
                    }
                    Op::PtrAdd => {
                        let (id, offset) = pointer(vals[o.value().index()])?;
                        let delta = o.value();
                        let delta_width = view.ty(delta).bits(ptr_bits);
                        let delta = sign_extend(scalar(vals[delta.index()])?, delta_width);
                        if flags.contains(Flags::INBOUNDS) && delta != 0 {
                            let buf = self.mem.bufs.get(id as usize).filter(|b| b.alive)
                                .ok_or(ub(UbKind::DanglingPointer))?;
                            let bounds = 0..=buf.bytes.len() as i128;
                            let valid = bounds.contains(&i128::from(offset))
                                && i128::from(offset).checked_add(delta).is_some_and(|off| bounds.contains(&off));
                            if !valid {
                                return Err(ub(UbKind::OutOfBoundsPtrAdd));
                            }
                        }
                        if flags.contains(Flags::NUW) {
                            let mask = width_mask(ptr_bits);
                            let addr = u128::from(self.mem.ptr_addr(id, offset)) & mask;
                            let step = (delta as u128) & mask;
                            if !addr.checked_add(step).is_some_and(|sum| sum <= mask) {
                                return Err(ub(UbKind::UnsignedOverflow));
                            }
                        }
                        SimVal::Ptr { alloc: id, offset: offset.wrapping_add(delta as i64) }
                    }
                    Op::PtrAddr => {
                        let (id, offset) = pointer(vals[o.value().index()])?;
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
                        let (id, off) = pointer(vals[o.value().index()])?;
                        let off = off.checked_add(i64::from(o.offset())).ok_or(EvalOutcome::OutOfBounds)?;
                        let range = self.mem.range(id, off, bits.div_ceil(8) as usize, attrs.align, value.is_some())?;
                        if let Some(v) = value {
                            self.mem.store(id, &range, vals[v.index()], bits)?;
                            if flags.contains(Flags::VOLATILE) {
                                self.volatile_access(op, id, &range);
                            }
                            SimVal::Uninit
                        } else {
                            let value = self.mem.load(id, &range, ty, ptr_bits)?;
                            if flags.contains(Flags::VOLATILE) {
                                self.volatile_access(op, id, &range);
                            }
                            match initialized(value, ptr_bits) {
                                Err(error) if !load_only_frozen(view, inst) => return Err(error),
                                Ok(_) | Err(_) => value,
                            }
                        }
                    }
                    Op::Memcmp => {
                        let lhs = vals[o.value().index()];
                        let rhs = vals[o.value().index()];
                        let len = usize::try_from(scalar(vals[o.value().index()])?)
                            .map_err(|_| EvalOutcome::OutOfBounds)?;
                        if len == 0 {
                            SimVal::Scalar(0)
                        } else {
                            let (dst, dst_off) = pointer(lhs)?;
                            let (src, src_off) = pointer(rhs)?;
                            let to = self.mem.range(dst, dst_off, len, attrs.align, false)?;
                            let from = self.mem.range(src, src_off, len, attrs.src_align, false)?;
                            let dst = &self.mem.bufs[dst as usize];
                            let src = &self.mem.bufs[src as usize];
                            check_byte_states([
                                &dst.states.as_slice()[to.clone()],
                                &src.states.as_slice()[from.clone()],
                            ])?;
                            let diff = dst.bytes.as_slice()[to].iter().zip(&src.bytes.as_slice()[from])
                                .find_map(|(&a, &b)| (a != b).then_some(i32::from(a) - i32::from(b)))
                                .unwrap_or(0);
                            SimVal::Scalar(diff as u32 as u128)
                        }
                    }
                    Op::Memcpy | Op::Memmove | Op::Memset => {
                        let (dst, off) = pointer(vals[o.value().index()])?;
                        let source = vals[o.value().index()];
                        let len = usize::try_from(scalar(vals[o.value().index()])?)
                            .map_err(|_| EvalOutcome::OutOfBounds)?;
                        let to = self.mem.range(dst, off, len, attrs.align, true)?;
                        if op == Op::Memset {
                            let byte = scalar(source)? as u8;
                            let buf = &mut self.mem.bufs[dst as usize];
                            buf.bytes.as_mut_slice()[to.clone()].fill(byte);
                            buf.states.as_mut_slice()[to.clone()].fill(ByteState::Init);
                            buf.provenance.as_mut_slice()[to.clone()].fill(None);
                            self.mem.writes += len as u64;
                        } else {
                            let (src, off) = pointer(source)?;
                            let from = self.mem.range(src, off, len, attrs.src_align, false)?;
                            if flags.contains(Flags::VOLATILE) {
                                self.volatile_access(Op::Load, src, &from);
                            }
                            self.mem.transfer(op, dst, &to, src, &from)?;
                        }
                        if flags.contains(Flags::VOLATILE) {
                            self.volatile_access(op, dst, &to);
                        }
                        SimVal::Uninit
                    }
                    int_binary_ops!() => {
                        let a = vals[o.value().index()];
                        let b = vals[o.value().index()];
                        map_lanes(ty, ptr_bits, |i| {
                            int_bin(op, flags, lane(a, i, width)?, lane(b, i, width)?, width, self.config.strict_overflow_traps)
                        })?
                    }
                    float_binary_ops!() => {
                        let a = vals[o.value().index()];
                        let b = vals[o.value().index()];
                        map_lanes(ty, ptr_bits, |i| float_bin(op, ty.lane(), lane(a, i, width)?, lane(b, i, width)?))?
                    }
                    unary_ops!() => {
                        let a = vals[o.value().index()];
                        map_lanes(ty, ptr_bits, |i| int_unary(op, flags, lane(a, i, width)?, width, self.config.strict_overflow_traps))?
                    }
                    Op::Zext | Op::Sext | Op::Trunc => {
                        let a = o.value();
                        let from = view.ty(a).lane().bits(ptr_bits);
                        map_lanes(ty, ptr_bits, |i| {
                            let bits = lane(vals[a.index()], i, from)? & width_mask(from);
                            let bits = if op == Op::Sext { sign_extend(bits, from) as u128 } else { bits };
                            Ok(bits & width_mask(width))
                        })?
                    }
                    Op::Fpext | Op::Fptrunc => {
                        let input = o.value();
                        let from = view.ty(input).lane();
                        let from_width = from.bits(ptr_bits);
                        map_lanes(ty, ptr_bits, |i| {
                            let value = float_value(from, lane(vals[input.index()], i, from_width)?)?;
                            match precision(ty.lane())? {
                                Precision::Single => Ok(u128::from((value as f32).to_bits())),
                                Precision::Double => Ok(u128::from(value.to_bits())),
                            }
                        })?
                    }
                    Op::FptoUi | Op::FptoSi => {
                        let input = o.value();
                        let from = view.ty(input).lane();
                        let from_width = from.bits(ptr_bits);
                        map_lanes(ty, ptr_bits, |i| {
                            let value = float_value(from, lane(vals[input.index()], i, from_width)?)?;
                            float_to_int(op, flags, value, width)
                        })?
                    }
                    Op::UitoFp | Op::SitoFp => {
                        let input = o.value();
                        let from = view.ty(input).lane();
                        let from_width = from.bits(ptr_bits);
                        let to = ty.lane();
                        map_lanes(ty, ptr_bits, |i| {
                            int_to_float(op, lane(vals[input.index()], i, from_width)?, from_width, to)
                        })?
                    }
                    Op::Bitcast => {
                        let a = o.value();
                        let from = view.ty(a);
                        vector |= from.is_vector();
                        match initialized(vals[a.index()], ptr_bits)? {
                            SimVal::Vec { bytes, init_mask, .. } if ty.is_vector() => SimVal::Vec { bytes, init_mask, ty },
                            SimVal::Vec { bytes, .. } => SimVal::Scalar(read_bits(&bytes, 0, width)),
                            SimVal::Scalar(bits) if ty.is_vector() => {
                                let mut bytes = [0; 32];
                                let len = from.bits(ptr_bits).div_ceil(8) as usize;
                                bytes[..len].copy_from_slice(&bits.to_le_bytes()[..len]);
                                SimVal::Vec { bytes, init_mask: byte_mask(len), ty }
                            }
                            value => value,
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
                            let bits = |v: Value| match vals[v.index()] {
                                SimVal::Ptr { alloc, offset } => Ok(u128::from(self.mem.ptr_addr(alloc, offset))),
                                val => lane(val, i, w),
                            };
                            let x = bits(a)?;
                            let y = bits(b)?;
                            let cond = if let Some(cond) = int {
                                eval_icmp(cond, x, y, w)
                            } else if let Some(cond) = float {
                                eval_fcmp_f64(cond, float_value(a_ty.lane(), x)?, float_value(a_ty.lane(), y)?)
                            } else {
                                return Err(EvalOutcome::EvalFailed("missing comparison predicate"));
                            };
                            Ok(u128::from(cond))
                        })?
                    }
                    Op::Select => {
                        let cond = o.value();
                        let c = vals[cond.index()];
                        let a = vals[o.value().index()];
                        let b = vals[o.value().index()];
                        if view.ty(cond).is_vector() {
                            map_lanes(ty, ptr_bits, |i| lane(if lane(c, i, 1)? != 0 { a } else { b }, i, width))?
                        } else if scalar(c)? != 0 { a } else { b }
                    }
                    Op::Splat => {
                        let a = scalar(vals[o.value().index()])?;
                        map_lanes(ty, ptr_bits, |_| Ok(a))?
                    }
                    Op::Insert => {
                        let vec = vals[o.value().index()];
                        let value = scalar(vals[o.value().index()])?;
                        let index = o.imm() as usize;
                        let (_, w) = vector_shape(ty, ptr_bits)?;
                        if w < 8 {
                            return Err(EvalOutcome::EvalFailed("sub-byte vector insert"));
                        }
                        let (mut bytes, mut init_mask) = match vec {
                            SimVal::Uninit => ([0; 32], 0),
                            SimVal::Vec { bytes, init_mask, .. } => (bytes, init_mask),
                            SimVal::Poison(kind) => return Err(ub(kind)),
                            SimVal::Ptr { .. } | SimVal::Scalar(_) => {
                                return Err(EvalOutcome::EvalFailed("insert requires a vector"));
                            }
                        };
                        let start = index * w as usize;
                        write_bits(&mut bytes, start, w, value);
                        init_mask |= byte_mask(w as usize / 8) << (start / 8);
                        SimVal::Vec { bytes, init_mask, ty }
                    }
                    Op::Extract => {
                        let v = o.value();
                        vector_shape(view.ty(v), ptr_bits)?;
                        vector = true;
                        SimVal::Scalar(lane(vals[v.index()], o.imm() as usize, width)?)
                    }
                    Op::Shuffle => {
                        let a = o.value();
                        let b = o.value();
                        let mask = o.mask();
                        let (lanes, w) = vector_shape(view.ty(a), ptr_bits)?;
                        map_lanes(ty, ptr_bits, |i| {
                            let j = mask[i] as usize;
                            if j < lanes { lane(vals[a.index()], j, w) }
                            else { lane(vals[b.index()], j - lanes, w) }
                        })?
                    }
                    Op::Swizzle => {
                        let a = o.value();
                        let indices = o.value();
                        let (lanes, w) = vector_shape(ty, ptr_bits)?;
                        let (_, index_width) = vector_shape(view.ty(indices), ptr_bits)?;
                        map_lanes(ty, ptr_bits, |i| {
                            let j = lane(vals[indices.index()], i, index_width)?;
                            if j < lanes as u128 { lane(vals[a.index()], j as usize, w) }
                            else { Ok(0) }
                        })?
                    }
                    Op::Bitmask => {
                        let v = o.value();
                        let (lanes, w) = vector_shape(view.ty(v), ptr_bits)?;
                        let mut mask = 0;
                        for i in 0..lanes {
                            mask |= lane(vals[v.index()], i, w)? << i;
                        }
                        vector = true;
                        SimVal::Scalar(mask)
                    }
                    reduction_ops!() => {
                        let float = matches!(op, Op::ReduceFadd | Op::ReduceFmul);
                        let start = if float { Some(scalar(vals[o.value().index()])?) } else { None };
                        let v = o.value();
                        let (lanes, w) = vector_shape(view.ty(v), ptr_bits)?;
                        let op = match op {
                            Op::ReduceAdd => Op::Add, Op::ReduceMul => Op::Mul,
                            Op::ReduceAnd => Op::And, Op::ReduceOr => Op::Or, Op::ReduceXor => Op::Xor,
                            Op::ReduceUmin => Op::Umin, Op::ReduceUmax => Op::Umax,
                            Op::ReduceSmin => Op::Smin, Op::ReduceSmax => Op::Smax,
                            Op::ReduceFadd => Op::Fadd, Op::ReduceFmul => Op::Fmul,
                            int_binary_ops!() | float_binary_ops!() | unary_ops!() | branch_ops!()
                            | other_ops!() => unreachable!("reduction dispatch"),
                        };
                        let (mut sum, first) = match start {
                            Some(value) => (value, 0),
                            None => (lane(vals[v.index()], 0, w)?, 1),
                        };
                        for i in first..lanes {
                            let value = lane(vals[v.index()], i, w)?;
                            sum = if float { float_bin(op, ty, sum, value)? }
                            else { int_bin(op, Flags::NONE, sum, value, w, self.config.strict_overflow_traps)? };
                        }
                        vector = true;
                        SimVal::Scalar(sum)
                    }
                    Op::Call | Op::TailCall => {
                        let callee = self.callees.lookup_callee_from(view, o.reference())
                            .ok_or(EvalOutcome::EvalFailed("missing direct callee"))?;
                        let _ = o.sig();
                        scratch.clear();
                        for arg in o.values().iter() {
                            with alloc = alloc { scratch.push(vals[arg.index()]); }
                        }
                        if op == Op::TailCall {
                            self.mem.kill_stack_slots(first_slot..first_slot + view.slots.len(), alloc);
                            return self.frame(callee.view, scratch.as_slice(), depth + 1, alloc);
                        }
                        let builtin = if self.callees.models_rust_allocators() {
                            self.mem.allocator_call(callee.name, scratch.as_slice(), alloc)?
                        } else {
                            None
                        };
                        if let Some(value) = builtin {
                            value
                        } else {
                            let ret = self.frame(callee.view, scratch.as_slice(), depth + 1, alloc)?;
                            if ret.1 == 2 {
                                if let Some((_, previous)) = pairs.iter_mut().find(|(i, _)| *i == inst) {
                                    *previous = ret;
                                } else {
                                    with alloc = alloc { pairs.push((inst, ret)); }
                                }
                            }
                            ret.0[0]
                        }
                    }
                    Op::Project => {
                        let v = o.value();
                        let index = o.imm() as usize;
                        let (_, (values, n)) = pairs.iter().find(|(i, _)| *i == v.index())
                            .ok_or(EvalOutcome::EvalFailed("missing compound value"))?;
                        if index >= *n {
                            return Err(EvalOutcome::EvalFailed("compound member out of range"));
                        }
                        values[index]
                    }
                    branch_ops!() => {
                        let target = match op {
                            Op::Jump => o.target(),
                            Op::Br => {
                                let c = scalar(vals[o.value().index()])?;
                                let yes = o.target();
                                let no = o.target();
                                if c != 0 { yes } else { no }
                            }
                            Op::Switch => {
                                let tag = o.value();
                                let value = scalar(vals[tag.index()])?;
                                let default = o.target();
                                o.cases(tag).find_map(|(words, t)| (words_bits(words) == value).then_some(t))
                                    .unwrap_or(default)
                            }
                            int_binary_ops!() | float_binary_ops!() | unary_ops!() | reduction_ops!()
                            | other_ops!() => unreachable!("branch dispatch"),
                        };
                        block = take_edge(view, target, vals.as_mut_slice(), &mut scratch, alloc);
                        continue 'blocks;
                    }
                    Op::Return => {
                        let returns = o.values();
                        let mut values = [SimVal::Uninit; 2];
                        if returns.len() > values.len() {
                            return Err(EvalOutcome::EvalFailed("return arity exceeds two"));
                        }
                        for (dst, v) in values.iter_mut().zip(returns.iter()) {
                            *dst = initialized(vals[v.index()], ptr_bits)?;
                        }
                        return Ok((values, returns.len()));
                    }
                    Op::Trap => return Err(EvalOutcome::Trapped(o.imm())),
                    Op::Unreachable => return Err(ub(UbKind::Unreachable)),
                    Op::Param | unsupported_stage_b_ops!() => {
                        return Err(EvalOutcome::EvalFailed("unsupported Stage B operation"));
                    }
                };
                vals[inst] = result;
                self.vec_ops += u64::from(vector);
            }
            return Err(EvalOutcome::EvalFailed("block ended without a terminator"));
        }
    }
}

/// Evaluate an already verified function with the default limits.
pub fn eval_stage_b<C: CalleeProvider>(
    view: View<'_>, args: &[SimVal], mem: &mut EvalMem, callees: &C, alloc: Alloc<'_>,
) -> EvalReport {
    eval_stage_b_with_config(view, args, mem, callees, InterpConfig::default(), alloc)
}

/// Evaluate an already verified function. All its callees share the same step budget.
pub fn eval_stage_b_with_config<C: CalleeProvider>(
    view: View<'_>, args: &[SimVal], mem: &mut EvalMem, callees: &C, config: InterpConfig, alloc: Alloc<'_>,
) -> EvalReport {
    let writes_before = mem.writes;
    let mut interpreter = Interpreter { mem, callees, config, steps: 0, vec_ops: 0, volatile: b3::Hasher::new() };
    let result = if config.check_slice_aliasing && interpreter.mem.aliases.conflicts() {
        Err(ub(UbKind::OverlappingSliceAlias))
    } else {
        interpreter.frame(view, args, 0, alloc)
    };
    let outcome = match result {
        Ok((values, count)) => {
            let mut bits = [0; 2];
            if values[..count].iter().zip(&mut bits).all(|(&value, dst)| {
                if let SimVal::Scalar(raw) = value { *dst = raw; true } else { false }
            }) {
                EvalOutcome::Returned(bits, count)
            } else {
                EvalOutcome::ReturnedValues(values, count)
            }
        }
        Err(outcome) => outcome,
    };
    #[cfg(test)]
    let mut return_types = [Ty::NONE; 2];
    #[cfg(test)]
    if (view.head.sig as usize) < view.sigs.len() {
        for (ty, ret) in return_types.iter_mut().zip(view.sig(SigId(view.head.sig)).rets) {
            *ty = Ty(ret.ty);
        }
    }
    EvalReport {
        outcome,
        memory_digest: interpreter.mem.digest(interpreter.volatile.finalize()),
        mem_writes: interpreter.mem.writes - writes_before,
        steps_executed: interpreter.steps,
        vec_ops_executed: interpreter.vec_ops,
        #[cfg(test)]
        return_types,
    }
}

#[cfg(test)]
fn scalar_returns_equivalent(a: u128, b: u128, ty: Ty) -> bool {
    a == b || match precision(ty) {
        Ok(Precision::Single) => f32::from_bits(a as u32).is_nan() && f32::from_bits(b as u32).is_nan(),
        Ok(Precision::Double) => f64::from_bits(a as u64).is_nan() && f64::from_bits(b as u64).is_nan(),
        Err(_) => false,
    }
}

/// Equivalent executions have the same outcome and observable memory.
#[cfg(test)]
pub(super) fn outcomes_equivalent(before: &EvalReport, after: &EvalReport) -> bool {
    let equivalent = match (before.outcome, after.outcome) {
        (EvalOutcome::OutOfFuel | EvalOutcome::EvalFailed(_) | EvalOutcome::UndefinedBehavior(_), _) => false,
        (EvalOutcome::Returned(a, count), EvalOutcome::Returned(b, other_count)) => {
            count == other_count && before.return_types == after.return_types
                && a[..count].iter().zip(&b).zip(before.return_types).all(|((&a, &b), ty)| {
                    scalar_returns_equivalent(a, b, ty)
                })
        }
        (EvalOutcome::ReturnedValues(a, count), EvalOutcome::ReturnedValues(b, other_count)) => {
            count == other_count && before.return_types == after.return_types
                && a[..count].iter().zip(&b).zip(before.return_types).all(|((&a, &b), ty)| {
                    match (a, b) {
                        (SimVal::Scalar(a), SimVal::Scalar(b)) => scalar_returns_equivalent(a, b, ty),
                        (left, right) => left == right,
                    }
                })
        }
        (a, b) => a == b,
    };
    equivalent && before.memory_digest == after.memory_digest
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_lir::builder::{Builder, MemAttrs, Param, Variadic};
    use blaze_lir::func::{BlockKind, Conv};
    use blaze_own::LinearGuard;
    use blaze_own::testing::heap;

    use crate::stage_b::{CalleeInfo, NoCallees, SliceCalleeProvider};

    #[test]
    fn exclusive_slice_overlap_blocks_entry_until_release() {
        let alloc = heap().alloc();
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        b.ret(&[]);
        let func = b.finish_verified().expect("verified return");
        let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
        let id = AllocId(mem.alloc_buf(8, alloc));
        let first = mem.register_exclusive_slice(id, 0, 4, alloc).expect("first slice");
        let second = mem.register_exclusive_slice(id, 3, 5, alloc).expect("overlap");
        let report = eval_stage_b(func.view(), &[], &mut mem, &NoCallees, alloc);
        assert_eq!(report.outcome, ub(UbKind::OverlappingSliceAlias));
        assert_eq!(report.steps_executed, 0);
        mem.release_exclusive_slice(second);
        let report = eval_stage_b(func.view(), &[], &mut mem, &NoCallees, alloc);
        assert_eq!(report.outcome, EvalOutcome::Returned([0, 0], 0));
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
        let caller = b.finish_verified().expect("verified variadic call");
        assert!(!supports_stage_b_body(caller.view()));
    }

    #[test]
    fn direct_calls_share_the_entry_step_budget() {
        let alloc = heap().alloc();
        let word = Param::of(Ty::I32);
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[word], &[word]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I32);
        let doubled = b.binary(Op::Add, Flags::NONE, x, x);
        b.ret(&[doubled]);
        let double = b.finish_verified().expect("verified double");

        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[word], &[word]);
        b.set_signature(sig);
        let target = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I32);
        let result = b.call(Flags::NONE, target, sig, &[x]);
        b.ret(&[result]);
        let caller = b.finish_verified().expect("verified caller");
        let entries = [(target, CalleeInfo {
            name: "double", is_cold: false, is_panic: false, view: double.view(),
        })];
        let callees = SliceCalleeProvider { entries: &entries };
        for view in [caller.view(), double.view()] {
            assert!(supports_stage_b_body(view));
        }
        assert!(supports_stage_b_op(Op::TailCall));
        for op in [Op::TailCallIndirect, Op::CallIndirect, Op::AtomicStore, Op::Asm] {
            assert!(!supports_stage_b_op(op));
        }

        // Call, add, callee return, caller return. Parameters consume no steps.
        for (max_steps, expected) in [
            (3, EvalOutcome::OutOfFuel),
            (4, EvalOutcome::Returned([42, 0], 1)),
        ] {
            let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
            let config = InterpConfig { max_steps, ..InterpConfig::default() };
            let report = eval_stage_b_with_config(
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
            let func = b.finish_verified().expect("verified bulk memory case");
            let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
            let id = mem.alloc_bytes_with_state(&[1, 2, 3], ByteState::Uninit, false, 0, alloc);
            let arg = SimVal::Ptr { alloc: id.0, offset: 0 };
            let report = eval_stage_b(func.view(), &[arg], &mut mem, &NoCallees, alloc);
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
            let func = b.finish_verified().expect("verified conversion");
            let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
            let report = eval_stage_b(func.view(), &[SimVal::Scalar(input_bits)], &mut mem, &NoCallees, alloc);
            match report.outcome {
                EvalOutcome::Returned([bits, _], 1) => bits,
                other => panic!("{op:?} {from_ty:?}->{to_ty:?} unexpected outcome: {other:?}"),
            }
        };

        // u32 -> f64, i64 -> f64, i128 -> f64, u128 -> f64
        assert_eq!(eval_one(Op::UitoFp, Ty::I32, Ty::F64, u128::from(u32::MAX)), u128::from(f64::from(u32::MAX).to_bits()));
        assert_eq!(eval_one(Op::SitoFp, Ty::I64, Ty::F64, (-42i64) as u64 as u128), u128::from((-42.0f64).to_bits()));
        assert_eq!(eval_one(Op::SitoFp, Ty::I8, Ty::F32, u128::from((-5i8) as u8)), u128::from((-5.0f32).to_bits()));
        assert_eq!(eval_one(Op::SitoFp, Ty::I128, Ty::F64, i128::MIN as u128), u128::from((i128::MIN as f64).to_bits()));
        assert_eq!(eval_one(Op::UitoFp, Ty::I128, Ty::F64, u128::MAX), u128::from((u128::MAX as f64).to_bits()));

        // f64 -> i64, f64 -> u64, f64 -> i128, f64 -> u128 (including NaN & saturation)
        assert_eq!(eval_one(Op::FptoSi, Ty::F64, Ty::I64, u128::from((-42.9f64).to_bits())), (-42i64) as u64 as u128);
        assert_eq!(eval_one(Op::FptoUi, Ty::F64, Ty::I64, u128::from(42.9f64.to_bits())), 42u128);
        assert_eq!(eval_one(Op::FptoSi, Ty::F64, Ty::I128, u128::from(f64::MIN.to_bits())), i128::MIN as u128);
        assert_eq!(eval_one(Op::FptoUi, Ty::F64, Ty::I128, u128::from(f64::MAX.to_bits())), u128::MAX);
        assert_eq!(eval_one(Op::FptoSi, Ty::F64, Ty::I128, u128::from(f64::NAN.to_bits())), 0u128);

        // f32 <-> f64
        assert_eq!(eval_one(Op::Fpext, Ty::F32, Ty::F64, u128::from(1.25f32.to_bits())), u128::from(1.25f64.to_bits()));
        assert_eq!(eval_one(Op::Fptrunc, Ty::F64, Ty::F32, u128::from(1.25f64.to_bits())), u128::from(1.25f32.to_bits()));
    }
}

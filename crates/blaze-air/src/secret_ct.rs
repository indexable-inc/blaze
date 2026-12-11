//! Constant-time (`Secret<T>`) taint-propagation verifier and non-eliminable zeroize
//! predicate over Blaze AIR (Stage A [`AirBodyView`] and Stage B [`blaze_lir::View`]).
//!
//! Propagates [`Taint::Secret`] forward to fixpoint across arithmetic, bitwise ops, copies,
//! loads/stores, stack slots, block parameters (phi edges), and calls, rejecting any
//! secret-dependent timing side-channel with a typed [`SecretCtViolation`]:
//! - [`SecretCtViolationKind::SecretBranch`]: conditional branch, `SwitchInt`, `Assert`,
//!   `RefineCheck`, or short-circuiting `Memcmp` controlled by a secret.
//! - [`SecretCtViolationKind::SecretIndex`]: dynamic memory index (`Proj::Index`), pointer
//!   offset (`PtrAdd` / `BinOp::Offset`), secret-derived load/store address, bulk copy/set
//!   with secret length, or vector table lookup (`Swizzle`/`Gather`/`Scatter`) derived from a
//!   secret.
//! - [`SecretCtViolationKind::SecretVarTimeDivRem`]: variable-time division or remainder
//!   (`Div`/`Rem`/`Udiv`/`Sdiv`/`Urem`/`Srem`/`Fdiv`/`Frem`) with a secret operand.
//!
//! Also exposes [`is_non_eliminable_zeroize`] so dead-store elimination passes never drop
//! volatile zeroization stores or compiler/memory fences.
#![blaze::sans_io]

use core::fmt;

use blaze_lir::cfg::for_each_succ;
use blaze_lir::func::SlotId;
use blaze_lir::{Block, Flags, Op as LirOp, View as LirView};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::tys::{
    AirBodyView, AirTy, BinOp, Callee, Local, Operand, PlaceId, PortableTy, PortableTysView, Proj,
    StmtKind, Unwind, Value as AirValue,
};

const NONE_U32: u32 = u32::MAX;

/// Security taint lattice (`Public < Secret`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Taint {
    Public = 0,
    Secret = 1,
}

impl Taint {
    /// Monotone lattice join: `Secret` dominates `Public`.
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Public, Self::Public) => Self::Public,
            (Self::Secret, _) | (_, Self::Secret) => Self::Secret,
        }
    }

    /// Returns `true` iff this taint is [`Taint::Secret`].
    #[inline]
    pub const fn is_secret(self) -> bool {
        match self {
            Self::Public => false,
            Self::Secret => true,
        }
    }
}

/// Specific constant-time side-channel violation class.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SecretCtViolationKind {
    /// Conditional branch, `SwitchInt`, assertion, or short-circuiting compare on a secret.
    SecretBranch,
    /// Dynamic memory index, pointer offset (`PtrAdd` / `Offset`), secret-derived address,
    /// secret bulk length, or secret vector table lookup (`Swizzle` / `Gather` / `Scatter`).
    SecretIndex,
    /// Variable-time division or remainder (`Div` / `Rem`) with a secret operand.
    SecretVarTimeDivRem,
}

impl fmt::Display for SecretCtViolationKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SecretBranch => f.write_str("secret-dependent branch or switch"),
            Self::SecretIndex => f.write_str("secret-dependent memory index or pointer offset"),
            Self::SecretVarTimeDivRem => {
                f.write_str("variable-time division or remainder on secret operand")
            }
        }
    }
}

/// Typed constant-time verification failure naming the exact block, instruction, and leak kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SecretCtViolation {
    pub block: u32,
    pub inst: u32,
    pub kind: SecretCtViolationKind,
}

impl fmt::Display for SecretCtViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "constant-time violation at block {} inst {}: {}",
            self.block, self.inst, self.kind
        )
    }
}

impl core::error::Error for SecretCtViolation {}

/// Non-forgeable proof token attesting that a function passed constant-time verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SecretCtProof {
    secret_values_tracked: u32,
    instructions_checked: u32,
    zeroize_barriers: u32,
}

impl SecretCtProof {
    /// Number of distinct values or locals that carried [`Taint::Secret`] at fixpoint.
    #[inline]
    pub const fn secret_values_tracked(self) -> u32 {
        self.secret_values_tracked
    }

    /// Number of reachable instructions/statements inspected.
    #[inline]
    pub const fn instructions_checked(self) -> u32 {
        self.instructions_checked
    }

    /// Number of non-eliminable zeroize barriers observed in reachable blocks.
    #[inline]
    pub const fn zeroize_barriers(self) -> u32 {
        self.zeroize_barriers
    }
}

/// Initial secret-taint configuration for Stage B LIR verification ([`verify_secret_ct_lir`]).
#[derive(Clone, Copy, Debug, Default)]
pub struct SecretCtConfig<'a> {
    /// Entry-block parameter indices whose scalar/value bits are [`Taint::Secret`].
    pub secret_value_params: &'a [u32],
    /// Entry-block parameter indices that are pointers to secret memory (the address itself
    /// is public, while loads through it yield [`Taint::Secret`] values).
    pub secret_ptr_params: &'a [u32],
    /// Stack slots that hold secret data (loads from them yield [`Taint::Secret`]).
    pub secret_slots: &'a [SlotId],
}

impl<'a> SecretCtConfig<'a> {
    /// Marks the given entry parameter indices as holding secret values.
    #[inline]
    pub const fn from_secret_params(secret_value_params: &'a [u32]) -> Self {
        Self { secret_value_params, secret_ptr_params: &[], secret_slots: &[] }
    }

    /// Marks the given entry pointer parameter indices as pointing to secret buffers.
    #[inline]
    pub const fn from_secret_ptrs(secret_ptr_params: &'a [u32]) -> Self {
        Self { secret_value_params: &[], secret_ptr_params, secret_slots: &[] }
    }
}

// ---------------------------------------------------------------------------
// Non-eliminable zeroize barrier predicate (for DSE passes)
// ---------------------------------------------------------------------------

/// Returns `true` iff `(op, flags)` represents a non-eliminable zeroization write or
/// compiler/memory barrier that dead-store elimination passes must never drop or sink past
/// lifetime end.
///
/// Exhaustive over all [`blaze_lir::Op`] variants (zero wildcards).
#[inline]
pub const fn is_non_eliminable_zeroize(op: LirOp, flags: Flags) -> bool {
    match op {
        LirOp::Store | LirOp::Memset | LirOp::Memcpy | LirOp::Memmove => {
            flags.contains(Flags::VOLATILE)
        }
        LirOp::AtomicStore | LirOp::Fence => true,
        LirOp::Param
        | LirOp::Iconst
        | LirOp::IconstWide
        | LirOp::Fconst
        | LirOp::FconstWide
        | LirOp::Vconst
        | LirOp::Null
        | LirOp::Uninit
        | LirOp::Add
        | LirOp::Sub
        | LirOp::Mul
        | LirOp::Neg
        | LirOp::Udiv
        | LirOp::Sdiv
        | LirOp::Urem
        | LirOp::Srem
        | LirOp::And
        | LirOp::Or
        | LirOp::Xor
        | LirOp::Not
        | LirOp::Shl
        | LirOp::Lshr
        | LirOp::Ashr
        | LirOp::Rotl
        | LirOp::Rotr
        | LirOp::Umulhi
        | LirOp::Smulhi
        | LirOp::UaddSat
        | LirOp::SaddSat
        | LirOp::UsubSat
        | LirOp::SsubSat
        | LirOp::Umin
        | LirOp::Umax
        | LirOp::Smin
        | LirOp::Smax
        | LirOp::UaddOverflow
        | LirOp::SaddOverflow
        | LirOp::UsubOverflow
        | LirOp::SsubOverflow
        | LirOp::UmulOverflow
        | LirOp::SmulOverflow
        | LirOp::Clz
        | LirOp::Ctz
        | LirOp::Popcnt
        | LirOp::Bswap
        | LirOp::Bitrev
        | LirOp::Icmp
        | LirOp::Fcmp
        | LirOp::Select
        | LirOp::Zext
        | LirOp::Sext
        | LirOp::Trunc
        | LirOp::Fpext
        | LirOp::Fptrunc
        | LirOp::FptoUi
        | LirOp::FptoSi
        | LirOp::UitoFp
        | LirOp::SitoFp
        | LirOp::Bitcast
        | LirOp::Fadd
        | LirOp::Fsub
        | LirOp::Fmul
        | LirOp::Fdiv
        | LirOp::Frem
        | LirOp::FminNum
        | LirOp::FmaxNum
        | LirOp::Fminimum
        | LirOp::Fmaximum
        | LirOp::Fcopysign
        | LirOp::Fneg
        | LirOp::Fabs
        | LirOp::Sqrt
        | LirOp::Floor
        | LirOp::Ceil
        | LirOp::Ftrunc
        | LirOp::Nearest
        | LirOp::Fround
        | LirOp::Fma
        | LirOp::Fmuladd
        | LirOp::Freeze
        | LirOp::Assume
        | LirOp::PtrAdd
        | LirOp::PtrAddr
        | LirOp::Expose
        | LirOp::FromExposed
        | LirOp::PtrWithAddr
        | LirOp::FuncAddr
        | LirOp::DataAddr
        | LirOp::TlsAddr
        | LirOp::SlotAddr
        | LirOp::SlotLive
        | LirOp::SlotDead
        | LirOp::Load
        | LirOp::Memcmp
        | LirOp::AtomicLoad
        | LirOp::AtomicRmw
        | LirOp::Cmpxchg
        | LirOp::Splat
        | LirOp::Extract
        | LirOp::Insert
        | LirOp::Shuffle
        | LirOp::Swizzle
        | LirOp::ReduceAdd
        | LirOp::ReduceMul
        | LirOp::ReduceAnd
        | LirOp::ReduceOr
        | LirOp::ReduceXor
        | LirOp::ReduceUmin
        | LirOp::ReduceUmax
        | LirOp::ReduceSmin
        | LirOp::ReduceSmax
        | LirOp::ReduceFadd
        | LirOp::ReduceFmul
        | LirOp::ReduceFmin
        | LirOp::ReduceFmax
        | LirOp::Bitmask
        | LirOp::MaskedLoad
        | LirOp::MaskedStore
        | LirOp::Gather
        | LirOp::Scatter
        | LirOp::Call
        | LirOp::CallIndirect
        | LirOp::TargetIntrinsic
        | LirOp::Asm
        | LirOp::Project
        | LirOp::FrameAddress
        | LirOp::ReturnAddress
        | LirOp::StackPointer
        | LirOp::Jump
        | LirOp::Br
        | LirOp::Switch
        | LirOp::Return
        | LirOp::Unreachable
        | LirOp::Trap
        | LirOp::Resume
        | LirOp::Invoke
        | LirOp::InvokeIndirect
        | LirOp::TailCall
        | LirOp::TailCallIndirect
        | LirOp::AsmBr
        | LirOp::Suspend
        | LirOp::Cancelled
        | LirOp::AddrSpaceCast
        | LirOp::GpuBarrier
        | LirOp::SubgroupOp
        | LirOp::GpuBuiltin
        | LirOp::GpuDiscard
        | LirOp::GpuDeriv
        | LirOp::TexSample
        | LirOp::RayQuery
        | LirOp::DynAlloca
        | LirOp::StackSave
        | LirOp::StackRestore => false,
    }
}

/// Convenience wrapper inspecting instruction `inst` of a Stage B [`LirView`].
#[inline]
pub fn is_non_eliminable_zeroize_inst(view: LirView<'_>, inst: usize) -> bool {
    let Some(&raw_op) = view.ops.get(inst) else {
        return false;
    };
    let Some(op) = LirOp::from_byte(raw_op) else {
        return false;
    };
    let flags = view.flags.get(inst).copied().map_or(Flags::NONE, Flags);
    is_non_eliminable_zeroize(op, flags)
}

/// Returns `true` iff a Stage A AIR [`StmtKind`] is a non-eliminable zeroize barrier
/// (a `write_volatile` / `volatile_set_memory` / `compiler_fence` / `zeroize` intrinsic or
/// call, or a `DropPlace` / `DropWith` on a `Secret` place).
pub fn is_non_eliminable_zeroize_air_stmt(body: AirBodyView<'_>, stmt: StmtKind) -> bool {
    match stmt {
        StmtKind::Intrinsic { callee, .. } | StmtKind::CallPoly { callee, .. } => {
            callee_is_zeroize_barrier(body, callee)
        }
        StmtKind::DropPlace { place, .. } | StmtKind::DropWith { place, .. } => {
            place_ty_contains_secret(body, place)
        }
        StmtKind::Nop
        | StmtKind::Assign { .. }
        | StmtKind::BorrowPlace { .. }
        | StmtKind::TwoPhaseActivate(_)
        | StmtKind::LoadPlace { .. }
        | StmtKind::StorePlace { .. }
        | StmtKind::MovePlace { .. }
        | StmtKind::StorageLive(_)
        | StmtKind::StorageDead(_)
        | StmtKind::MakeClosure { .. }
        | StmtKind::Suspend { .. }
        | StmtKind::SwitchInt { .. }
        | StmtKind::Goto(_)
        | StmtKind::Return
        | StmtKind::Resume
        | StmtKind::Unreachable
        | StmtKind::InlineAsm { .. }
        | StmtKind::Assert { .. }
        | StmtKind::Assume(_)
        | StmtKind::RefineCheck { .. }
        | StmtKind::SetDiscriminant { .. }
        | StmtKind::Cancelled
        | StmtKind::Terminate
        | StmtKind::FakeRead(_)
        | StmtKind::Deinit(_)
        | StmtKind::Defer(_)
        | StmtKind::TailCall { .. } => false,
    }
}

fn callee_is_zeroize_barrier(body: AirBodyView<'_>, callee_id: crate::tys::CalleeId) -> bool {
    let Some(&callee) = body.callees.get(callee_id.index()) else {
        return false;
    };
    let item = match callee {
        Callee::FnItem { item, .. }
        | Callee::Method { item, .. }
        | Callee::Intrinsic { item, .. } => item,
        Callee::Value(_) | Callee::WitnessMethod { .. } => return false,
    };
    let Some(ref_entry) = body.refs.get(item.index()) else {
        return false;
    };
    let Some(bytes) = body.data.get(ref_entry.name_start as usize..ref_entry.name_end as usize)
    else {
        return false;
    };
    let Ok(name) = core::str::from_utf8(bytes) else {
        return false;
    };
    name.contains("write_volatile")
        || name.contains("volatile_set_memory")
        || name.contains("compiler_fence")
        || name.contains("zeroize")
}

fn place_ty_contains_secret(body: AirBodyView<'_>, place_id: PlaceId) -> bool {
    let Some(place) = body.places.get(place_id.index()) else {
        return false;
    };
    ty_directly_secret(body.tys, place.ty)
}

fn ty_directly_secret(tys: PortableTysView<'_>, ty: AirTy) -> bool {
    let Some(node) = tys.get(ty) else {
        return false;
    };
    match node {
        PortableTy::Secret(_) => true,
        PortableTy::Array(elem, _) | PortableTy::ArrayGeneric(elem, _) | PortableTy::Slice(elem) => {
            ty_directly_secret(tys, elem)
        }
        PortableTy::Pattern { base, .. } => ty_directly_secret(tys, base),
        PortableTy::Tuple(list)
        | PortableTy::Union(list)
        | PortableTy::Record { fields: list, .. } => tys
            .list(list)
            .is_some_and(|mut elems| elems.any(|child| ty_directly_secret(tys, child))),
        PortableTy::Unit
        | PortableTy::Bool
        | PortableTy::Char
        | PortableTy::Never
        | PortableTy::I8
        | PortableTy::I16
        | PortableTy::I32
        | PortableTy::I64
        | PortableTy::I128
        | PortableTy::Isize
        | PortableTy::U8
        | PortableTy::U16
        | PortableTy::U32
        | PortableTy::U64
        | PortableTy::U128
        | PortableTy::Usize
        | PortableTy::BitInt { .. }
        | PortableTy::F16
        | PortableTy::F32
        | PortableTy::F64
        | PortableTy::F128
        | PortableTy::Str
        | PortableTy::SharedRef(_)
        | PortableTy::MutRef(_)
        | PortableTy::RawConst(_)
        | PortableTy::RawMut(_)
        | PortableTy::OutRef(_)
        | PortableTy::Adt { .. }
        | PortableTy::FnDef { .. }
        | PortableTy::FnPtr { .. }
        | PortableTy::Closure { .. }
        | PortableTy::Coroutine { .. }
        | PortableTy::Future { .. }
        | PortableTy::DynTrait(_)
        | PortableTy::Param(_)
        | PortableTy::ConstParam(_)
        | PortableTy::ConstValue { .. }
        | PortableTy::Opaque { .. }
        | PortableTy::Alias { .. }
        | PortableTy::ExTrait { .. }
        | PortableTy::ExProjection { .. }
        | PortableTy::ExAuto(_)
        | PortableTy::Foreign(_)
        | PortableTy::Capability(_) => false,
    }
}

// ---------------------------------------------------------------------------
// Stage B LIR Constant-Time Verifier (`blaze_lir::View`)
// ---------------------------------------------------------------------------

fn guard_vec<'a, T>(
    #[blaze::consumes] values: Vec<T>,
    alloc: Alloc<'a>,
) -> LinearGuard<Vec<T>, impl FnOnce(Vec<T>) + use<'a, T>> {
    LinearGuard::new(values, move |v| v.drop_with(alloc))
}

#[inline]
fn set_taint(slot: &mut Taint, incoming: Taint) -> bool {
    let joined = slot.join(incoming);
    if joined != *slot {
        *slot = joined;
        true
    } else {
        false
    }
}

#[inline]
fn set_bool(slot: &mut bool, incoming: bool) -> bool {
    if incoming && !*slot {
        *slot = true;
        true
    } else {
        false
    }
}

fn propagate_target_args(
    view: LirView<'_>,
    target: blaze_lir::op::Target<'_>,
    val_taint: &mut [Taint],
    pts_secret: &mut [bool],
    slot_of: &mut [u32],
) -> bool {
    let mut changed = false;
    let params = view.params(target.block);
    for (param_inst, arg) in params.zip(target.args.iter()) {
        let a = arg.index();
        if a < val_taint.len() && param_inst < val_taint.len() {
            let incoming_taint = val_taint[a];
            let incoming_pts = pts_secret[a];
            changed |= set_taint(&mut val_taint[param_inst], incoming_taint);
            changed |= set_bool(&mut pts_secret[param_inst], incoming_pts);
            if slot_of[param_inst] == NONE_U32 && slot_of[a] != NONE_U32 {
                slot_of[param_inst] = slot_of[a];
                changed = true;
            }
        }
    }
    changed
}

/// Verifies constant-time discipline on a Stage B LIR function (`blaze_lir::View`).
///
/// Propagates [`Taint::Secret`] to fixpoint over reachable blocks (across arithmetic, copies,
/// stack slots, memory loads/stores, block-parameter phi edges, and calls) and rejects any
/// secret-dependent branch, switch, memory index/offset, or variable-time div/rem.
pub fn verify_secret_ct_lir(
    view: LirView<'_>,
    config: SecretCtConfig<'_>,
) -> Result<SecretCtProof, SecretCtViolation>
using alloc: Alloc<'_> {
    let num_insts = view.len();
    let num_blocks = view.blocks();
    if num_blocks == 0 {
        return Ok(SecretCtProof {
            secret_values_tracked: 0,
            instructions_checked: 0,
            zeroize_barriers: 0,
        });
    }

    // 1. Compute reachable blocks via iterative BFS from entry block 0.
    let mut reachable = guard_vec(Vec::from_elem(false, num_blocks), alloc);
    let mut queue = guard_vec(Vec::with_capacity(num_blocks), alloc);
    reachable[0] = true;
    queue.push(0u32);
    let mut q_head = 0usize;
    while q_head < queue.len() {
        let b = queue[q_head];
        q_head += 1;
        for_each_succ(&view, b, |succ| {
            let si = succ as usize;
            if si < num_blocks && !reachable[si] {
                reachable[si] = true;
                queue.push(succ);
            }
        });
    }

    // 2. Allocate taint tables in caller's allocator.
    let mut val_taint = guard_vec(Vec::from_elem(Taint::Public, num_insts), alloc);
    let mut pts_secret = guard_vec(Vec::from_elem(false, num_insts), alloc);
    let mut slot_of = guard_vec(Vec::from_elem(NONE_U32, num_insts), alloc);
    let mut slot_taint = guard_vec(Vec::from_elem(Taint::Public, view.slots.len()), alloc);

    // Seed entry block parameters and secret stack slots.
    let entry_params = view.params(Block(0));
    for &idx in config.secret_value_params {
        let inst = entry_params.start + idx as usize;
        if inst < entry_params.end {
            val_taint[inst] = Taint::Secret;
        }
    }
    for &idx in config.secret_ptr_params {
        let inst = entry_params.start + idx as usize;
        if inst < entry_params.end {
            pts_secret[inst] = true;
        }
    }
    for &slot in config.secret_slots {
        if slot.index() < slot_taint.len() {
            slot_taint[slot.index()] = Taint::Secret;
        }
    }

    // 3. Monotone forward dataflow propagation to fixpoint.
    loop {
        let mut changed = false;
        for b_idx in 0..num_blocks {
            if !reachable[b_idx] {
                continue;
            }
            let block = Block(b_idx as u32);
            for inst in view.block(block) {
                let op = view.op(inst);
                let mut o = view.operands(inst);
                match op {
                    LirOp::Param
                    | LirOp::Iconst
                    | LirOp::IconstWide
                    | LirOp::Fconst
                    | LirOp::FconstWide
                    | LirOp::Vconst
                    | LirOp::Null
                    | LirOp::Uninit
                    | LirOp::FuncAddr
                    | LirOp::DataAddr
                    | LirOp::TlsAddr
                    | LirOp::SlotLive
                    | LirOp::SlotDead
                    | LirOp::Fence
                    | LirOp::FrameAddress
                    | LirOp::ReturnAddress
                    | LirOp::StackPointer
                    | LirOp::Return
                    | LirOp::Unreachable
                    | LirOp::Trap
                    | LirOp::Resume
                    | LirOp::Cancelled
                    | LirOp::GpuBarrier
                    | LirOp::GpuBuiltin
                    | LirOp::GpuDiscard
                    | LirOp::StackSave
                    | LirOp::StackRestore
                    | LirOp::Assume => {}

                    LirOp::SlotAddr => {
                        let slot = o.slot();
                        if slot_of[inst] != slot.0 {
                            slot_of[inst] = slot.0;
                            changed = true;
                        }
                        if slot.index() < slot_taint.len() && slot_taint[slot.index()].is_secret() {
                            changed |= set_bool(&mut pts_secret[inst], true);
                        }
                    }

                    LirOp::PtrAdd => {
                        let base = o.value().index();
                        let off = o.value().index();
                        let t = val_taint[base].join(val_taint[off]);
                        let base_pts = pts_secret[base];
                        changed |= set_taint(&mut val_taint[inst], t);
                        changed |= set_bool(&mut pts_secret[inst], base_pts);
                        if slot_of[inst] == NONE_U32 && slot_of[base] != NONE_U32 {
                            slot_of[inst] = slot_of[base];
                            changed = true;
                        }
                    }

                    LirOp::PtrWithAddr => {
                        let ptr = o.value().index();
                        let addr = o.value().index();
                        let t = val_taint[ptr].join(val_taint[addr]);
                        let ptr_pts = pts_secret[ptr];
                        changed |= set_taint(&mut val_taint[inst], t);
                        changed |= set_bool(&mut pts_secret[inst], ptr_pts);
                    }

                    LirOp::AddrSpaceCast | LirOp::Freeze => {
                        let src = o.value().index();
                        let src_taint = val_taint[src];
                        let src_pts = pts_secret[src];
                        changed |= set_taint(&mut val_taint[inst], src_taint);
                        changed |= set_bool(&mut pts_secret[inst], src_pts);
                        if slot_of[inst] == NONE_U32 && slot_of[src] != NONE_U32 {
                            slot_of[inst] = slot_of[src];
                            changed = true;
                        }
                    }

                    LirOp::Select => {
                        let c = o.value().index();
                        let a = o.value().index();
                        let b = o.value().index();
                        let t = val_taint[c].join(val_taint[a]).join(val_taint[b]);
                        let sel_pts = pts_secret[a] || pts_secret[b];
                        changed |= set_taint(&mut val_taint[inst], t);
                        changed |= set_bool(&mut pts_secret[inst], sel_pts);
                    }

                    LirOp::Load | LirOp::AtomicLoad => {
                        let addr = o.value().index();
                        let mut loaded = val_taint[addr];
                        if pts_secret[addr] {
                            loaded = Taint::Secret;
                        }
                        let slot = slot_of[addr];
                        if slot != NONE_U32 && (slot as usize) < slot_taint.len() {
                            loaded = loaded.join(slot_taint[slot as usize]);
                        }
                        changed |= set_taint(&mut val_taint[inst], loaded);
                    }

                    LirOp::Store | LirOp::AtomicStore => {
                        let val = o.value().index();
                        let addr = o.value().index();
                        if val_taint[val].is_secret() {
                            changed |= set_bool(&mut pts_secret[addr], true);
                            let slot = slot_of[addr];
                            if slot != NONE_U32 && (slot as usize) < slot_taint.len() {
                                changed |= set_taint(&mut slot_taint[slot as usize], Taint::Secret);
                            }
                        }
                    }

                    LirOp::AtomicRmw => {
                        let _rmw = o.rmw();
                        let addr = o.value().index();
                        let operand = o.value().index();
                        let mut res = val_taint[addr].join(val_taint[operand]);
                        if pts_secret[addr] {
                            res = Taint::Secret;
                        }
                        let slot = slot_of[addr];
                        if slot != NONE_U32 && (slot as usize) < slot_taint.len() {
                            res = res.join(slot_taint[slot as usize]);
                            if val_taint[operand].is_secret() {
                                changed |= set_taint(&mut slot_taint[slot as usize], Taint::Secret);
                            }
                        }
                        if val_taint[operand].is_secret() {
                            changed |= set_bool(&mut pts_secret[addr], true);
                        }
                        changed |= set_taint(&mut val_taint[inst], res);
                    }

                    LirOp::Cmpxchg => {
                        let addr = o.value().index();
                        let expected = o.value().index();
                        let new_val = o.value().index();
                        let mut res = val_taint[addr]
                            .join(val_taint[expected])
                            .join(val_taint[new_val]);
                        if pts_secret[addr] {
                            res = Taint::Secret;
                        }
                        let slot = slot_of[addr];
                        if slot != NONE_U32 && (slot as usize) < slot_taint.len() {
                            res = res.join(slot_taint[slot as usize]);
                            if val_taint[new_val].is_secret() {
                                changed |= set_taint(&mut slot_taint[slot as usize], Taint::Secret);
                            }
                        }
                        if val_taint[new_val].is_secret() {
                            changed |= set_bool(&mut pts_secret[addr], true);
                        }
                        changed |= set_taint(&mut val_taint[inst], res);
                    }

                    LirOp::Memcpy | LirOp::Memmove => {
                        let dst = o.value().index();
                        let src = o.value().index();
                        let _len = o.value();
                        let src_slot = slot_of[src];
                        let src_secret = pts_secret[src]
                            || (src_slot != NONE_U32
                                && (src_slot as usize) < slot_taint.len()
                                && slot_taint[src_slot as usize].is_secret());
                        if src_secret {
                            changed |= set_bool(&mut pts_secret[dst], true);
                            let dst_slot = slot_of[dst];
                            if dst_slot != NONE_U32 && (dst_slot as usize) < slot_taint.len() {
                                changed |=
                                    set_taint(&mut slot_taint[dst_slot as usize], Taint::Secret);
                            }
                        }
                    }

                    LirOp::Memset => {
                        let dst = o.value().index();
                        let byte = o.value().index();
                        let _len = o.value();
                        if val_taint[byte].is_secret() {
                            changed |= set_bool(&mut pts_secret[dst], true);
                            let dst_slot = slot_of[dst];
                            if dst_slot != NONE_U32 && (dst_slot as usize) < slot_taint.len() {
                                changed |=
                                    set_taint(&mut slot_taint[dst_slot as usize], Taint::Secret);
                            }
                        }
                    }

                    LirOp::MaskedLoad | LirOp::Gather => {
                        let addr = o.value().index();
                        let mask = o.value().index();
                        let pass = o.value().index();
                        let mut res = val_taint[addr].join(val_taint[mask]).join(val_taint[pass]);
                        if pts_secret[addr] {
                            res = Taint::Secret;
                        }
                        changed |= set_taint(&mut val_taint[inst], res);
                    }

                    LirOp::MaskedStore | LirOp::Scatter => {
                        let val = o.value().index();
                        let addr = o.value().index();
                        let _mask = o.value();
                        if val_taint[val].is_secret() {
                            changed |= set_bool(&mut pts_secret[addr], true);
                        }
                    }

                    LirOp::Jump => {
                        let target = o.target();
                        changed |= propagate_target_args(
                            view,
                            target,
                            &mut val_taint,
                            &mut pts_secret,
                            &mut slot_of,
                        );
                    }

                    LirOp::Br => {
                        let _cond = o.value();
                        let t_true = o.target();
                        let t_false = o.target();
                        changed |= propagate_target_args(
                            view,
                            t_true,
                            &mut val_taint,
                            &mut pts_secret,
                            &mut slot_of,
                        );
                        changed |= propagate_target_args(
                            view,
                            t_false,
                            &mut val_taint,
                            &mut pts_secret,
                            &mut slot_of,
                        );
                    }

                    LirOp::Switch => {
                        let scrut = o.value();
                        let default_target = o.target();
                        let cases = o.cases(scrut);
                        changed |= propagate_target_args(
                            view,
                            default_target,
                            &mut val_taint,
                            &mut pts_secret,
                            &mut slot_of,
                        );
                        for (_, target) in cases {
                            changed |= propagate_target_args(
                                view,
                                target,
                                &mut val_taint,
                                &mut pts_secret,
                                &mut slot_of,
                            );
                        }
                    }

                    // All pure/arithmetic/bitwise/vector/conversion/call ops propagate taint from
                    // every input value (and any secret-buffer pointer argument on calls) to result.
                    LirOp::Add
                    | LirOp::Sub
                    | LirOp::Mul
                    | LirOp::Neg
                    | LirOp::Udiv
                    | LirOp::Sdiv
                    | LirOp::Urem
                    | LirOp::Srem
                    | LirOp::And
                    | LirOp::Or
                    | LirOp::Xor
                    | LirOp::Not
                    | LirOp::Shl
                    | LirOp::Lshr
                    | LirOp::Ashr
                    | LirOp::Rotl
                    | LirOp::Rotr
                    | LirOp::Umulhi
                    | LirOp::Smulhi
                    | LirOp::UaddSat
                    | LirOp::SaddSat
                    | LirOp::UsubSat
                    | LirOp::SsubSat
                    | LirOp::Umin
                    | LirOp::Umax
                    | LirOp::Smin
                    | LirOp::Smax
                    | LirOp::UaddOverflow
                    | LirOp::SaddOverflow
                    | LirOp::UsubOverflow
                    | LirOp::SsubOverflow
                    | LirOp::UmulOverflow
                    | LirOp::SmulOverflow
                    | LirOp::Clz
                    | LirOp::Ctz
                    | LirOp::Popcnt
                    | LirOp::Bswap
                    | LirOp::Bitrev
                    | LirOp::Icmp
                    | LirOp::Fcmp
                    | LirOp::Zext
                    | LirOp::Sext
                    | LirOp::Trunc
                    | LirOp::Fpext
                    | LirOp::Fptrunc
                    | LirOp::FptoUi
                    | LirOp::FptoSi
                    | LirOp::UitoFp
                    | LirOp::SitoFp
                    | LirOp::Bitcast
                    | LirOp::Fadd
                    | LirOp::Fsub
                    | LirOp::Fmul
                    | LirOp::Fdiv
                    | LirOp::Frem
                    | LirOp::FminNum
                    | LirOp::FmaxNum
                    | LirOp::Fminimum
                    | LirOp::Fmaximum
                    | LirOp::Fcopysign
                    | LirOp::Fneg
                    | LirOp::Fabs
                    | LirOp::Sqrt
                    | LirOp::Floor
                    | LirOp::Ceil
                    | LirOp::Ftrunc
                    | LirOp::Nearest
                    | LirOp::Fround
                    | LirOp::Fma
                    | LirOp::Fmuladd
                    | LirOp::PtrAddr
                    | LirOp::Expose
                    | LirOp::FromExposed
                    | LirOp::Memcmp
                    | LirOp::Splat
                    | LirOp::Extract
                    | LirOp::Insert
                    | LirOp::Shuffle
                    | LirOp::Swizzle
                    | LirOp::ReduceAdd
                    | LirOp::ReduceMul
                    | LirOp::ReduceAnd
                    | LirOp::ReduceOr
                    | LirOp::ReduceXor
                    | LirOp::ReduceUmin
                    | LirOp::ReduceUmax
                    | LirOp::ReduceSmin
                    | LirOp::ReduceSmax
                    | LirOp::ReduceFadd
                    | LirOp::ReduceFmul
                    | LirOp::ReduceFmin
                    | LirOp::ReduceFmax
                    | LirOp::Bitmask
                    | LirOp::Call
                    | LirOp::CallIndirect
                    | LirOp::TargetIntrinsic
                    | LirOp::Asm
                    | LirOp::Project
                    | LirOp::Invoke
                    | LirOp::InvokeIndirect
                    | LirOp::TailCall
                    | LirOp::TailCallIndirect
                    | LirOp::AsmBr
                    | LirOp::Suspend
                    | LirOp::SubgroupOp
                    | LirOp::GpuDeriv
                    | LirOp::TexSample
                    | LirOp::RayQuery
                    | LirOp::DynAlloca => {
                        let is_call_like = matches!(
                            op,
                            LirOp::Call
                                | LirOp::CallIndirect
                                | LirOp::TargetIntrinsic
                                | LirOp::Asm
                                | LirOp::Invoke
                                | LirOp::InvokeIndirect
                                | LirOp::AsmBr
                        );
                        let mut joined = Taint::Public;
                        view.each_value(inst, |v| {
                            let vi = v as usize;
                            if vi < val_taint.len() {
                                joined = joined.join(val_taint[vi]);
                                if is_call_like && pts_secret[vi] {
                                    joined = Taint::Secret;
                                }
                            }
                        });
                        changed |= set_taint(&mut val_taint[inst], joined);
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // 4. Verify zero secret-dependent timing violations across all reachable instructions.
    let mut instructions_checked = 0u32;
    let mut zeroize_barriers = 0u32;
    for b_idx in 0..num_blocks {
        if !reachable[b_idx] {
            continue;
        }
        let block = Block(b_idx as u32);
        for inst in view.block(block) {
            instructions_checked = instructions_checked.saturating_add(1);
            let op = view.op(inst);
            let flags = view.flags(inst);
            if is_non_eliminable_zeroize(op, flags) {
                zeroize_barriers = zeroize_barriers.saturating_add(1);
            }
            let mut o = view.operands(inst);
            let violation = match op {
                LirOp::Br => {
                    let cond = o.value();
                    val_taint[cond.index()]
                        .is_secret()
                        .then_some(SecretCtViolationKind::SecretBranch)
                }
                LirOp::Switch => {
                    let scrut = o.value();
                    val_taint[scrut.index()]
                        .is_secret()
                        .then_some(SecretCtViolationKind::SecretBranch)
                }
                LirOp::Memcmp => {
                    let a = o.value().index();
                    let b = o.value().index();
                    let len = o.value().index();
                    if val_taint[a].is_secret()
                        || val_taint[b].is_secret()
                        || val_taint[len].is_secret()
                        || pts_secret[a]
                        || pts_secret[b]
                    {
                        Some(SecretCtViolationKind::SecretBranch)
                    } else {
                        None
                    }
                }
                LirOp::PtrAdd => {
                    let _base = o.value();
                    let offset = o.value();
                    val_taint[offset.index()]
                        .is_secret()
                        .then_some(SecretCtViolationKind::SecretIndex)
                }
                LirOp::Load | LirOp::AtomicLoad => {
                    let addr = o.value();
                    val_taint[addr.index()]
                        .is_secret()
                        .then_some(SecretCtViolationKind::SecretIndex)
                }
                LirOp::Store | LirOp::AtomicStore => {
                    let _val = o.value();
                    let addr = o.value();
                    val_taint[addr.index()]
                        .is_secret()
                        .then_some(SecretCtViolationKind::SecretIndex)
                }
                LirOp::AtomicRmw => {
                    let _rmw = o.rmw();
                    let addr = o.value();
                    val_taint[addr.index()]
                        .is_secret()
                        .then_some(SecretCtViolationKind::SecretIndex)
                }
                LirOp::Cmpxchg => {
                    let addr = o.value();
                    val_taint[addr.index()]
                        .is_secret()
                        .then_some(SecretCtViolationKind::SecretIndex)
                }
                LirOp::Memcpy | LirOp::Memmove => {
                    let dst = o.value().index();
                    let src = o.value().index();
                    let len = o.value().index();
                    (val_taint[dst].is_secret()
                        || val_taint[src].is_secret()
                        || val_taint[len].is_secret())
                    .then_some(SecretCtViolationKind::SecretIndex)
                }
                LirOp::Memset => {
                    let dst = o.value().index();
                    let _byte = o.value();
                    let len = o.value().index();
                    (val_taint[dst].is_secret() || val_taint[len].is_secret())
                        .then_some(SecretCtViolationKind::SecretIndex)
                }
                LirOp::MaskedLoad | LirOp::Gather => {
                    let addr = o.value();
                    val_taint[addr.index()]
                        .is_secret()
                        .then_some(SecretCtViolationKind::SecretIndex)
                }
                LirOp::MaskedStore | LirOp::Scatter => {
                    let _val = o.value();
                    let addr = o.value();
                    val_taint[addr.index()]
                        .is_secret()
                        .then_some(SecretCtViolationKind::SecretIndex)
                }
                LirOp::Swizzle => {
                    let _table = o.value();
                    let indices = o.value();
                    val_taint[indices.index()]
                        .is_secret()
                        .then_some(SecretCtViolationKind::SecretIndex)
                }
                LirOp::Udiv
                | LirOp::Sdiv
                | LirOp::Urem
                | LirOp::Srem
                | LirOp::Fdiv
                | LirOp::Frem => {
                    let lhs = o.value().index();
                    let rhs = o.value().index();
                    (val_taint[lhs].is_secret() || val_taint[rhs].is_secret())
                        .then_some(SecretCtViolationKind::SecretVarTimeDivRem)
                }
                LirOp::CallIndirect | LirOp::InvokeIndirect | LirOp::TailCallIndirect => {
                    let callee = o.value();
                    val_taint[callee.index()]
                        .is_secret()
                        .then_some(SecretCtViolationKind::SecretBranch)
                }
                LirOp::Param
                | LirOp::Iconst
                | LirOp::IconstWide
                | LirOp::Fconst
                | LirOp::FconstWide
                | LirOp::Vconst
                | LirOp::Null
                | LirOp::Uninit
                | LirOp::Add
                | LirOp::Sub
                | LirOp::Mul
                | LirOp::Neg
                | LirOp::And
                | LirOp::Or
                | LirOp::Xor
                | LirOp::Not
                | LirOp::Shl
                | LirOp::Lshr
                | LirOp::Ashr
                | LirOp::Rotl
                | LirOp::Rotr
                | LirOp::Umulhi
                | LirOp::Smulhi
                | LirOp::UaddSat
                | LirOp::SaddSat
                | LirOp::UsubSat
                | LirOp::SsubSat
                | LirOp::Umin
                | LirOp::Umax
                | LirOp::Smin
                | LirOp::Smax
                | LirOp::UaddOverflow
                | LirOp::SaddOverflow
                | LirOp::UsubOverflow
                | LirOp::SsubOverflow
                | LirOp::UmulOverflow
                | LirOp::SmulOverflow
                | LirOp::Clz
                | LirOp::Ctz
                | LirOp::Popcnt
                | LirOp::Bswap
                | LirOp::Bitrev
                | LirOp::Icmp
                | LirOp::Fcmp
                | LirOp::Select
                | LirOp::Zext
                | LirOp::Sext
                | LirOp::Trunc
                | LirOp::Fpext
                | LirOp::Fptrunc
                | LirOp::FptoUi
                | LirOp::FptoSi
                | LirOp::UitoFp
                | LirOp::SitoFp
                | LirOp::Bitcast
                | LirOp::Fadd
                | LirOp::Fsub
                | LirOp::Fmul
                | LirOp::FminNum
                | LirOp::FmaxNum
                | LirOp::Fminimum
                | LirOp::Fmaximum
                | LirOp::Fcopysign
                | LirOp::Fneg
                | LirOp::Fabs
                | LirOp::Sqrt
                | LirOp::Floor
                | LirOp::Ceil
                | LirOp::Ftrunc
                | LirOp::Nearest
                | LirOp::Fround
                | LirOp::Fma
                | LirOp::Fmuladd
                | LirOp::Freeze
                | LirOp::Assume
                | LirOp::PtrAddr
                | LirOp::Expose
                | LirOp::FromExposed
                | LirOp::PtrWithAddr
                | LirOp::FuncAddr
                | LirOp::DataAddr
                | LirOp::TlsAddr
                | LirOp::SlotAddr
                | LirOp::SlotLive
                | LirOp::SlotDead
                | LirOp::Fence
                | LirOp::Splat
                | LirOp::Extract
                | LirOp::Insert
                | LirOp::Shuffle
                | LirOp::ReduceAdd
                | LirOp::ReduceMul
                | LirOp::ReduceAnd
                | LirOp::ReduceOr
                | LirOp::ReduceXor
                | LirOp::ReduceUmin
                | LirOp::ReduceUmax
                | LirOp::ReduceSmin
                | LirOp::ReduceSmax
                | LirOp::ReduceFadd
                | LirOp::ReduceFmul
                | LirOp::ReduceFmin
                | LirOp::ReduceFmax
                | LirOp::Bitmask
                | LirOp::Call
                | LirOp::TargetIntrinsic
                | LirOp::Asm
                | LirOp::Project
                | LirOp::FrameAddress
                | LirOp::ReturnAddress
                | LirOp::StackPointer
                | LirOp::Jump
                | LirOp::Return
                | LirOp::Unreachable
                | LirOp::Trap
                | LirOp::Resume
                | LirOp::Invoke
                | LirOp::TailCall
                | LirOp::AsmBr
                | LirOp::Suspend
                | LirOp::Cancelled
                | LirOp::AddrSpaceCast
                | LirOp::GpuBarrier
                | LirOp::SubgroupOp
                | LirOp::GpuBuiltin
                | LirOp::GpuDiscard
                | LirOp::GpuDeriv
                | LirOp::TexSample
                | LirOp::RayQuery
                | LirOp::DynAlloca
                | LirOp::StackSave
                | LirOp::StackRestore => None,
            };
            if let Some(kind) = violation {
                return Err(SecretCtViolation {
                    block: b_idx as u32,
                    inst: inst as u32,
                    kind,
                });
            }
        }
    }

    let secret_values_tracked = val_taint.iter().filter(|t| t.is_secret()).count() as u32;
    Ok(SecretCtProof { secret_values_tracked, instructions_checked, zeroize_barriers })
}

// ---------------------------------------------------------------------------
// Stage A AIR Constant-Time Verifier (`AirBodyView`)
// ---------------------------------------------------------------------------

fn air_place_taint(
    body: AirBodyView<'_>,
    place_id: PlaceId,
    local_taint: &[Taint],
    local_pts_secret: &[bool],
) -> Taint {
    let Some(place) = body.places.get(place_id.index()) else {
        return Taint::Public;
    };
    let mut t = local_taint.get(place.local.index()).copied().unwrap_or(Taint::Public);
    if ty_directly_secret(body.tys, place.ty) {
        t = Taint::Secret;
    }
    let mut cur = Some(place_id);
    while let Some(pid) = cur {
        let Some(p) = body.places.get(pid.index()) else {
            break;
        };
        if let Some(proj) = p.projection {
            match proj {
                Proj::Deref | Proj::DerefBox => {
                    if local_pts_secret.get(p.local.index()).copied().unwrap_or(false) {
                        t = Taint::Secret;
                    }
                }
                Proj::Field(_)
                | Proj::Fields(_)
                | Proj::Index(_)
                | Proj::ConstIndex { .. }
                | Proj::Subslice { .. }
                | Proj::Downcast(_) => {}
            }
        }
        cur = p.parent;
    }
    t
}

fn air_place_has_secret_index(
    body: AirBodyView<'_>,
    place_id: PlaceId,
    local_taint: &[Taint],
) -> bool {
    let mut cur = Some(place_id);
    while let Some(pid) = cur {
        let Some(p) = body.places.get(pid.index()) else {
            break;
        };
        if let Some(Proj::Index(idx_local)) = p.projection {
            if local_taint.get(idx_local.index()).copied().unwrap_or(Taint::Public).is_secret() {
                return true;
            }
        }
        cur = p.parent;
    }
    false
}

fn air_operand_taint(
    body: AirBodyView<'_>,
    op: Operand,
    local_taint: &[Taint],
    local_pts_secret: &[bool],
) -> Taint {
    match op {
        Operand::Copy(place) | Operand::Move(place) => {
            air_place_taint(body, place, local_taint, local_pts_secret)
        }
        Operand::Const(_) => Taint::Public,
    }
}

fn air_operand_has_secret_index(body: AirBodyView<'_>, op: Operand, local_taint: &[Taint]) -> bool {
    match op {
        Operand::Copy(place) | Operand::Move(place) => {
            air_place_has_secret_index(body, place, local_taint)
        }
        Operand::Const(_) => false,
    }
}

fn air_value_taint(
    body: AirBodyView<'_>,
    value: AirValue,
    local_taint: &[Taint],
    local_pts_secret: &[bool],
) -> Taint {
    match value {
        AirValue::Use(op) | AirValue::Unary { operand: op, .. } | AirValue::Cast { operand: op, .. }
        | AirValue::Repeat { operand: op, .. } => {
            air_operand_taint(body, op, local_taint, local_pts_secret)
        }
        AirValue::Binary { lhs, rhs, .. } | AirValue::CheckedBinary { lhs, rhs, .. } => {
            air_operand_taint(body, lhs, local_taint, local_pts_secret)
                .join(air_operand_taint(body, rhs, local_taint, local_pts_secret))
        }
        AirValue::Aggregate { operands, .. } | AirValue::FormatArgs { args: operands, .. } => {
            let mut t = Taint::Public;
            for &op in body.operands.get(operands.range()).unwrap_or(&[]) {
                t = t.join(air_operand_taint(body, op, local_taint, local_pts_secret));
            }
            t
        }
        AirValue::Discriminant(place) => {
            air_place_taint(body, place, local_taint, local_pts_secret)
        }
        AirValue::RawAddress { .. }
        | AirValue::Len(_)
        | AirValue::SizeOf(_)
        | AirValue::AlignOf(_)
        | AirValue::ThreadLocalAddr(_)
        | AirValue::OffsetOf { .. } => Taint::Public,
    }
}

fn air_stmt_succs(body: AirBodyView<'_>, stmt: StmtKind, mut f: impl FnMut(u32)) {
    match stmt {
        StmtKind::Goto(next) => f(next.0),
        StmtKind::SwitchInt { cases, otherwise, .. } => {
            for case in body.cases.get(cases.range()).unwrap_or(&[]) {
                f(case.target.0);
            }
            f(otherwise.0);
        }
        StmtKind::DropPlace { next, unwind, .. }
        | StmtKind::DropWith { next, unwind, .. }
        | StmtKind::Assert { next, unwind, .. }
        | StmtKind::RefineCheck { next, unwind, .. } => {
            f(next.0);
            match unwind {
                Unwind::Cleanup(b) => f(b.0),
                Unwind::Continue | Unwind::Unreachable | Unwind::Terminate => {}
            }
        }
        StmtKind::CallPoly { next, unwind, .. }
        | StmtKind::Intrinsic { next, unwind, .. }
        | StmtKind::InlineAsm { next, unwind, .. } => {
            if let Some(next) = next {
                f(next.0);
            }
            match unwind {
                Unwind::Cleanup(b) => f(b.0),
                Unwind::Continue | Unwind::Unreachable | Unwind::Terminate => {}
            }
        }
        StmtKind::Suspend { resume, drop, .. } => {
            f(resume.0);
            f(drop.0);
        }
        StmtKind::Nop
        | StmtKind::Assign { .. }
        | StmtKind::BorrowPlace { .. }
        | StmtKind::TwoPhaseActivate(_)
        | StmtKind::LoadPlace { .. }
        | StmtKind::StorePlace { .. }
        | StmtKind::MovePlace { .. }
        | StmtKind::StorageLive(_)
        | StmtKind::StorageDead(_)
        | StmtKind::MakeClosure { .. }
        | StmtKind::Return
        | StmtKind::Resume
        | StmtKind::Unreachable
        | StmtKind::Assume(_)
        | StmtKind::SetDiscriminant { .. }
        | StmtKind::Cancelled
        | StmtKind::Terminate
        | StmtKind::FakeRead(_)
        | StmtKind::Deinit(_)
        | StmtKind::Defer(_)
        | StmtKind::TailCall { .. } => {}
    }
}

/// Verifies constant-time discipline on a Stage A [`AirBodyView`].
///
/// Automatically seeds [`Taint::Secret`] for every local whose type is or contains
/// [`PortableTy::Secret`], plus any explicit `extra_secret_locals`.
pub fn verify_secret_ct_air(
    body: AirBodyView<'_>,
    extra_secret_locals: &[Local],
) -> Result<SecretCtProof, SecretCtViolation>
using alloc: Alloc<'_> {
    let num_blocks = body.blocks.len();
    let num_locals = body.locals.len();
    if num_blocks == 0 {
        return Ok(SecretCtProof {
            secret_values_tracked: 0,
            instructions_checked: 0,
            zeroize_barriers: 0,
        });
    }

    // 1. BFS reachability from entry block 0.
    let mut reachable = guard_vec(Vec::from_elem(false, num_blocks), alloc);
    let mut queue = guard_vec(Vec::with_capacity(num_blocks), alloc);
    reachable[0] = true;
    queue.push(0u32);
    let mut q_head = 0usize;
    while q_head < queue.len() {
        let b = queue[q_head] as usize;
        q_head += 1;
        let stmts = body.blocks[b].stmts.range();
        if let Some(last) = stmts.end.checked_sub(1) {
            if let Some(stmt) = body.statements.get(last) {
                air_stmt_succs(body, stmt.kind, |succ| {
                    let si = succ as usize;
                    if si < num_blocks && !reachable[si] {
                        reachable[si] = true;
                        queue.push(succ);
                    }
                });
            }
        }
    }

    // 2. Seed taint from `PortableTy::Secret` declarations + explicit caller locals.
    let mut local_taint = guard_vec(Vec::from_elem(Taint::Public, num_locals), alloc);
    let mut local_pts_secret = guard_vec(Vec::from_elem(false, num_locals), alloc);
    for (idx, decl) in body.locals.iter().enumerate() {
        if ty_directly_secret(body.tys, decl.ty) {
            local_taint[idx] = Taint::Secret;
        } else if let Some(
            PortableTy::SharedRef(inner)
            | PortableTy::MutRef(inner)
            | PortableTy::RawConst(inner)
            | PortableTy::RawMut(inner)
            | PortableTy::OutRef(inner),
        ) = body.tys.get(decl.ty)
        {
            if ty_directly_secret(body.tys, inner) {
                local_pts_secret[idx] = true;
            }
        }
    }
    for &local in extra_secret_locals {
        if local.index() < num_locals {
            local_taint[local.index()] = Taint::Secret;
        }
    }

    // 3. Monotone forward propagation to fixpoint.
    loop {
        let mut changed = false;
        for b_idx in 0..num_blocks {
            if !reachable[b_idx] {
                continue;
            }
            for stmt_idx in body.blocks[b_idx].stmts.range() {
                let Some(stmt) = body.statements.get(stmt_idx) else {
                    continue;
                };
                match stmt.kind {
                    StmtKind::Assign { dest, value } => {
                        let t = air_value_taint(body, value, &local_taint, &local_pts_secret);
                        if let Some(dp) = body.places.get(dest.index()) {
                            changed |= set_taint(&mut local_taint[dp.local.index()], t);
                            match value {
                                AirValue::RawAddress { place, .. } => {
                                    if air_place_taint(body, place, &local_taint, &local_pts_secret)
                                        .is_secret()
                                    {
                                        changed |=
                                            set_bool(&mut local_pts_secret[dp.local.index()], true);
                                    }
                                }
                                AirValue::Use(Operand::Copy(p) | Operand::Move(p))
                                | AirValue::Cast {
                                    operand: Operand::Copy(p) | Operand::Move(p),
                                    ..
                                } => {
                                    if let Some(sp) = body.places.get(p.index()) {
                                        if local_pts_secret[sp.local.index()] {
                                            changed |= set_bool(
                                                &mut local_pts_secret[dp.local.index()],
                                                true,
                                            );
                                        }
                                    }
                                }
                                AirValue::Use(Operand::Const(_))
                                | AirValue::Cast { operand: Operand::Const(_), .. }
                                | AirValue::Binary { .. }
                                | AirValue::CheckedBinary { .. }
                                | AirValue::Unary { .. }
                                | AirValue::Aggregate { .. }
                                | AirValue::Repeat { .. }
                                | AirValue::Len(_)
                                | AirValue::Discriminant(_)
                                | AirValue::SizeOf(_)
                                | AirValue::AlignOf(_)
                                | AirValue::ThreadLocalAddr(_)
                                | AirValue::OffsetOf { .. }
                                | AirValue::FormatArgs { .. } => {}
                            }
                        }
                    }
                    StmtKind::BorrowPlace { dest, place, .. } => {
                        let src_secret =
                            air_place_taint(body, place, &local_taint, &local_pts_secret)
                                .is_secret();
                        if src_secret {
                            if let Some(dp) = body.places.get(dest.index()) {
                                changed |= set_bool(&mut local_pts_secret[dp.local.index()], true);
                            }
                        }
                    }
                    StmtKind::LoadPlace { dest, place } | StmtKind::MovePlace { dest, place } => {
                        let t = air_place_taint(body, place, &local_taint, &local_pts_secret);
                        if let Some(dp) = body.places.get(dest.index()) {
                            changed |= set_taint(&mut local_taint[dp.local.index()], t);
                        }
                    }
                    StmtKind::StorePlace { place, value } => {
                        let t = air_operand_taint(body, value, &local_taint, &local_pts_secret);
                        if let Some(dp) = body.places.get(place.index()) {
                            changed |= set_taint(&mut local_taint[dp.local.index()], t);
                        }
                    }
                    StmtKind::CallPoly { witness_args, using_args, args, dest, .. } => {
                        let mut t = Taint::Public;
                        for range in [witness_args, using_args, args] {
                            for &op in body.operands.get(range.range()).unwrap_or(&[]) {
                                t = t.join(air_operand_taint(
                                    body,
                                    op,
                                    &local_taint,
                                    &local_pts_secret,
                                ));
                                if let Operand::Copy(p) | Operand::Move(p) = op {
                                    if let Some(pl) = body.places.get(p.index()) {
                                        if local_pts_secret[pl.local.index()] {
                                            t = Taint::Secret;
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(dest_place) = dest {
                            if let Some(dp) = body.places.get(dest_place.index()) {
                                changed |= set_taint(&mut local_taint[dp.local.index()], t);
                            }
                        }
                    }
                    StmtKind::Intrinsic { args, dest, .. } => {
                        let mut t = Taint::Public;
                        for &op in body.operands.get(args.range()).unwrap_or(&[]) {
                            t = t.join(air_operand_taint(body, op, &local_taint, &local_pts_secret));
                        }
                        if let Some(dest_place) = dest {
                            if let Some(dp) = body.places.get(dest_place.index()) {
                                changed |= set_taint(&mut local_taint[dp.local.index()], t);
                            }
                        }
                    }
                    StmtKind::MakeClosure { dest, captures, .. } => {
                        let mut t = Taint::Public;
                        for &op in body.operands.get(captures.range()).unwrap_or(&[]) {
                            t = t.join(air_operand_taint(body, op, &local_taint, &local_pts_secret));
                        }
                        if let Some(dp) = body.places.get(dest.index()) {
                            changed |= set_taint(&mut local_taint[dp.local.index()], t);
                        }
                    }
                    StmtKind::Suspend { kind, .. } => {
                        if let crate::tys::SuspendKind::Do { operand, dest } = kind {
                            let t =
                                air_operand_taint(body, operand, &local_taint, &local_pts_secret);
                            if let Some(dp) = body.places.get(dest.index()) {
                                changed |= set_taint(&mut local_taint[dp.local.index()], t);
                            }
                        }
                    }
                    StmtKind::InlineAsm { operands, outputs, .. } => {
                        let mut t = Taint::Public;
                        for &op in body.operands.get(operands.range()).unwrap_or(&[]) {
                            t = t.join(air_operand_taint(body, op, &local_taint, &local_pts_secret));
                        }
                        if t.is_secret() {
                            for out in body.asm_outputs.get(outputs.range()).unwrap_or(&[]) {
                                if let Some(pid) = *out {
                                    if let Some(dp) = body.places.get(pid.index()) {
                                        changed |=
                                            set_taint(&mut local_taint[dp.local.index()], t);
                                    }
                                }
                            }
                        }
                    }
                    StmtKind::Nop
                    | StmtKind::TwoPhaseActivate(_)
                    | StmtKind::DropPlace { .. }
                    | StmtKind::DropWith { .. }
                    | StmtKind::StorageLive(_)
                    | StmtKind::StorageDead(_)
                    | StmtKind::SwitchInt { .. }
                    | StmtKind::Goto(_)
                    | StmtKind::Return
                    | StmtKind::Resume
                    | StmtKind::Unreachable
                    | StmtKind::Assert { .. }
                    | StmtKind::Assume(_)
                    | StmtKind::RefineCheck { .. }
                    | StmtKind::SetDiscriminant { .. }
                    | StmtKind::Cancelled
                    | StmtKind::Terminate
                    | StmtKind::FakeRead(_)
                    | StmtKind::Deinit(_)
                    | StmtKind::Defer(_)
                    | StmtKind::TailCall { .. } => {}
                }
            }
        }
        if !changed {
            break;
        }
    }

    // 4. Check all reachable statements for timing leaks.
    let mut instructions_checked = 0u32;
    let mut zeroize_barriers = 0u32;
    for b_idx in 0..num_blocks {
        if !reachable[b_idx] {
            continue;
        }
        for stmt_idx in body.blocks[b_idx].stmts.range() {
            let Some(stmt) = body.statements.get(stmt_idx) else {
                continue;
            };
            instructions_checked = instructions_checked.saturating_add(1);
            if is_non_eliminable_zeroize_air_stmt(body, stmt.kind) {
                zeroize_barriers = zeroize_barriers.saturating_add(1);
            }
            let violation = match stmt.kind {
                StmtKind::SwitchInt { on, .. } => {
                    if air_operand_has_secret_index(body, on, &local_taint) {
                        Some(SecretCtViolationKind::SecretIndex)
                    } else if air_operand_taint(body, on, &local_taint, &local_pts_secret)
                        .is_secret()
                    {
                        Some(SecretCtViolationKind::SecretBranch)
                    } else {
                        None
                    }
                }
                StmtKind::Assert { cond, .. } | StmtKind::RefineCheck { cond, .. } => {
                    if air_operand_has_secret_index(body, cond, &local_taint) {
                        Some(SecretCtViolationKind::SecretIndex)
                    } else if air_operand_taint(body, cond, &local_taint, &local_pts_secret)
                        .is_secret()
                    {
                        Some(SecretCtViolationKind::SecretBranch)
                    } else {
                        None
                    }
                }
                StmtKind::Assign { dest, value } => {
                    if air_place_has_secret_index(body, dest, &local_taint) {
                        Some(SecretCtViolationKind::SecretIndex)
                    } else {
                        check_air_value_leak(body, value, &local_taint, &local_pts_secret)
                    }
                }
                StmtKind::LoadPlace { dest, place }
                | StmtKind::MovePlace { dest, place }
                | StmtKind::BorrowPlace { dest, place, .. } => {
                    (air_place_has_secret_index(body, dest, &local_taint)
                        || air_place_has_secret_index(body, place, &local_taint))
                    .then_some(SecretCtViolationKind::SecretIndex)
                }
                StmtKind::StorePlace { place, value } => {
                    (air_place_has_secret_index(body, place, &local_taint)
                        || air_operand_has_secret_index(body, value, &local_taint))
                    .then_some(SecretCtViolationKind::SecretIndex)
                }
                StmtKind::DropPlace { place, .. }
                | StmtKind::DropWith { place, .. }
                | StmtKind::SetDiscriminant { place, .. }
                | StmtKind::FakeRead(place)
                | StmtKind::Deinit(place) => air_place_has_secret_index(body, place, &local_taint)
                    .then_some(SecretCtViolationKind::SecretIndex),
                StmtKind::CallPoly { witness_args, using_args, args, dest, .. } => {
                    let bad_arg = [witness_args, using_args, args].into_iter().any(|r| {
                        body.operands
                            .get(r.range())
                            .unwrap_or(&[])
                            .iter()
                            .any(|&op| air_operand_has_secret_index(body, op, &local_taint))
                    });
                    let bad_dest =
                        dest.is_some_and(|p| air_place_has_secret_index(body, p, &local_taint));
                    (bad_arg || bad_dest).then_some(SecretCtViolationKind::SecretIndex)
                }
                StmtKind::Intrinsic { args, dest, .. } => {
                    let bad_arg = body
                        .operands
                        .get(args.range())
                        .unwrap_or(&[])
                        .iter()
                        .any(|&op| air_operand_has_secret_index(body, op, &local_taint));
                    let bad_dest =
                        dest.is_some_and(|p| air_place_has_secret_index(body, p, &local_taint));
                    (bad_arg || bad_dest).then_some(SecretCtViolationKind::SecretIndex)
                }
                StmtKind::MakeClosure { dest, captures, .. } => {
                    let bad_cap = body
                        .operands
                        .get(captures.range())
                        .unwrap_or(&[])
                        .iter()
                        .any(|&op| air_operand_has_secret_index(body, op, &local_taint));
                    (bad_cap || air_place_has_secret_index(body, dest, &local_taint))
                        .then_some(SecretCtViolationKind::SecretIndex)
                }
                StmtKind::TailCall { args, .. } => body
                    .operands
                    .get(args.range())
                    .unwrap_or(&[])
                    .iter()
                    .any(|&op| air_operand_has_secret_index(body, op, &local_taint))
                    .then_some(SecretCtViolationKind::SecretIndex),
                StmtKind::Suspend { kind, .. } => match kind {
                    crate::tys::SuspendKind::Await => None,
                    crate::tys::SuspendKind::Do { operand, dest } => {
                        (air_operand_has_secret_index(body, operand, &local_taint)
                            || air_place_has_secret_index(body, dest, &local_taint))
                        .then_some(SecretCtViolationKind::SecretIndex)
                    }
                },
                StmtKind::InlineAsm { operands, outputs, .. } => {
                    let bad_in = body
                        .operands
                        .get(operands.range())
                        .unwrap_or(&[])
                        .iter()
                        .any(|&op| air_operand_has_secret_index(body, op, &local_taint));
                    let bad_out = body
                        .asm_outputs
                        .get(outputs.range())
                        .unwrap_or(&[])
                        .iter()
                        .any(|out| {
                            out.is_some_and(|p| air_place_has_secret_index(body, p, &local_taint))
                        });
                    (bad_in || bad_out).then_some(SecretCtViolationKind::SecretIndex)
                }
                StmtKind::Assume(cond) => air_operand_has_secret_index(body, cond, &local_taint)
                    .then_some(SecretCtViolationKind::SecretIndex),
                StmtKind::Nop
                | StmtKind::TwoPhaseActivate(_)
                | StmtKind::StorageLive(_)
                | StmtKind::StorageDead(_)
                | StmtKind::Goto(_)
                | StmtKind::Return
                | StmtKind::Resume
                | StmtKind::Unreachable
                | StmtKind::Cancelled
                | StmtKind::Terminate
                | StmtKind::Defer(_) => None,
            };
            if let Some(kind) = violation {
                return Err(SecretCtViolation {
                    block: b_idx as u32,
                    inst: stmt_idx as u32,
                    kind,
                });
            }
        }
    }

    let secret_values_tracked = local_taint.iter().filter(|t| t.is_secret()).count() as u32;
    Ok(SecretCtProof { secret_values_tracked, instructions_checked, zeroize_barriers })
}

fn check_air_value_leak(
    body: AirBodyView<'_>,
    value: AirValue,
    local_taint: &[Taint],
    local_pts_secret: &[bool],
) -> Option<SecretCtViolationKind> {
    match value {
        AirValue::Use(op)
        | AirValue::Unary { operand: op, .. }
        | AirValue::Cast { operand: op, .. }
        | AirValue::Repeat { operand: op, .. } => {
            air_operand_has_secret_index(body, op, local_taint)
                .then_some(SecretCtViolationKind::SecretIndex)
        }
        AirValue::Binary { op, lhs, rhs } | AirValue::CheckedBinary { op, lhs, rhs } => {
            if air_operand_has_secret_index(body, lhs, local_taint)
                || air_operand_has_secret_index(body, rhs, local_taint)
            {
                return Some(SecretCtViolationKind::SecretIndex);
            }
            let lt = air_operand_taint(body, lhs, local_taint, local_pts_secret);
            let rt = air_operand_taint(body, rhs, local_taint, local_pts_secret);
            match op {
                BinOp::Div | BinOp::Rem => (lt.is_secret() || rt.is_secret())
                    .then_some(SecretCtViolationKind::SecretVarTimeDivRem),
                BinOp::Offset => rt.is_secret().then_some(SecretCtViolationKind::SecretIndex),
                BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::BitXor
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::Shl
                | BinOp::Shr
                | BinOp::Eq
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Ne
                | BinOp::Ge
                | BinOp::Gt
                | BinOp::Cmp => None,
            }
        }
        AirValue::RawAddress { place, .. } | AirValue::Len(place) | AirValue::Discriminant(place) => {
            air_place_has_secret_index(body, place, local_taint)
                .then_some(SecretCtViolationKind::SecretIndex)
        }
        AirValue::Aggregate { operands, .. } | AirValue::FormatArgs { args: operands, .. } => body
            .operands
            .get(operands.range())
            .unwrap_or(&[])
            .iter()
            .any(|&op| air_operand_has_secret_index(body, op, local_taint))
            .then_some(SecretCtViolationKind::SecretIndex),
        AirValue::SizeOf(_)
        | AirValue::AlignOf(_)
        | AirValue::ThreadLocalAddr(_)
        | AirValue::OffsetOf { .. } => None,
    }
}

#[cfg(test)]
mod tests {
    use blaze_lir::builder::{Builder, MemAttrs, Param, Variadic};
    use blaze_lir::flags::Ordering;
    use blaze_lir::func::{BlockKind, Conv, SlotKind};
    use blaze_lir::{Flags, IntCond, Op, Ty};
    use blaze_own::testing::heap;
    use blaze_own::{DropWith, LinearGuard};

    use super::*;
    use crate::tys::{
        AirBody, AirBodyBuilder, BlockDecl, BlockKind as AirBlockKind, LocalDecl, LocalKind, Place,
        PortableTys, Range, Span, Statement, SwitchCase,
    };

    #[test]
    fn lir_constant_time_xor_and_select_pass_with_zeroize_barrier() {
        let alloc = heap().alloc();
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let slot = b.slot(8, 3, SlotKind::Named);

        b.begin(entry);
        let secret_a = b.param(Ty::I64);
        let secret_b = b.param(Ty::I64);
        let mask = b.param(Ty::I64);
        let diff = b.binary(Op::Xor, Flags::NONE, secret_a, secret_b);
        let kept = b.binary(Op::And, Flags::NONE, diff, mask);
        let inv_mask = b.unary(Op::Not, Flags::NONE, mask);
        let alt = b.binary(Op::And, Flags::NONE, secret_b, inv_mask);
        let selected = b.binary(Op::Or, Flags::NONE, kept, alt);
        let cond = b.icmp(IntCond::Eq, diff, kept);
        let cmov = b.select(Flags::NONE, cond, selected, secret_a);
        // Volatile zeroize of stack slot + SeqCst compiler fence.
        let saddr = b.slot_addr(slot);
        let zero = b.iconst(Ty::I64, 0);
        b.store(Flags::VOLATILE, zero, saddr, 0, MemAttrs::aligned(3));
        b.fence(Flags::SINGLE_THREAD.with_ordering(Ordering::SeqCst));
        b.ret(&[cmov]);

        let func = b.finish_verified().expect("valid CT LIR").into_func();
        with alloc = alloc {
            let proof = verify_secret_ct_lir(
                func.view(),
                SecretCtConfig::from_secret_params(&[0, 1]),
            )
            .expect("branchless XOR + select must pass CT verifier");
            assert!(proof.secret_values_tracked() >= 6);
            assert_eq!(proof.zeroize_barriers(), 2);
        }

        // Verify `is_non_eliminable_zeroize` directly.
        assert!(is_non_eliminable_zeroize(Op::Store, Flags::VOLATILE));
        assert!(is_non_eliminable_zeroize(Op::Memset, Flags::VOLATILE));
        assert!(is_non_eliminable_zeroize(Op::AtomicStore, Flags::NONE));
        assert!(is_non_eliminable_zeroize(Op::Fence, Flags::SINGLE_THREAD));
        assert!(!is_non_eliminable_zeroize(Op::Store, Flags::NONE));
        assert!(!is_non_eliminable_zeroize(Op::Xor, Flags::NONE));
    }

    #[test]
    fn lir_catches_secret_branch_through_arithmetic_and_phi() {
        let alloc = heap().alloc();
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let join = b.create_block(BlockKind::Normal);
        let yes = b.create_block(BlockKind::Normal);
        let no = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let secret = b.param(Ty::I64);
        let pub_x = b.param(Ty::I64);
        let mixed = b.binary(Op::Xor, Flags::NONE, secret, pub_x);
        b.jump((join, &[mixed]));

        b.begin(join);
        let phi_secret = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let is_zero = b.icmp(IntCond::Eq, phi_secret, zero);
        b.br(Flags::NONE, is_zero, (yes, &[]), (no, &[]));

        b.begin(yes);
        let one = b.iconst(Ty::I64, 1);
        b.ret(&[one]);

        b.begin(no);
        let two = b.iconst(Ty::I64, 2);
        b.ret(&[two]);

        let func = b.finish_verified().expect("valid LIR").into_func();
        with alloc = alloc {
            let err = verify_secret_ct_lir(
                func.view(),
                SecretCtConfig::from_secret_params(&[0]),
            )
            .expect_err("secret-dependent branch must fail CT check");
            assert_eq!(err.block, 1);
            assert_eq!(err.kind, SecretCtViolationKind::SecretBranch);
        }
    }

    #[test]
    fn lir_catches_secret_index_and_secret_div_rem() {
        let alloc = heap().alloc();

        // 1. Secret table index via `PtrAdd`.
        {
            let mut b = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let table = b.param(Ty::PTR);
            let secret_idx = b.param(Ty::I64);
            let eight = b.iconst(Ty::I64, 8);
            let off = b.binary(Op::Mul, Flags::NONE, secret_idx, eight);
            let elem_ptr = b.ptr_add(Flags::NONE, table, off);
            let val = b.load(Ty::I64, Flags::NONE, elem_ptr, 0, MemAttrs::aligned(3));
            b.ret(&[val]);

            let func = b.finish_verified().expect("valid LIR").into_func();
            with alloc = alloc {
                let err = verify_secret_ct_lir(
                    func.view(),
                    SecretCtConfig::from_secret_params(&[1]),
                )
                .expect_err("secret-indexed table lookup must fail CT check");
                assert_eq!(err.block, 0);
                assert_eq!(err.kind, SecretCtViolationKind::SecretIndex);
            }
        }

        // 2. Variable-time division on a secret operand loaded from a secret stack slot.
        {
            let mut b = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let slot = b.slot(8, 3, SlotKind::Named);

            b.begin(entry);
            let secret = b.param(Ty::I64);
            let divisor = b.param(Ty::I64);
            let addr = b.slot_addr(slot);
            b.store(Flags::NONE, secret, addr, 0, MemAttrs::aligned(3));
            let reloaded = b.load(Ty::I64, Flags::NONE, addr, 0, MemAttrs::aligned(3));
            let quot = b.binary(Op::Udiv, Flags::NONZERO, reloaded, divisor);
            b.ret(&[quot]);

            let func = b.finish_verified().expect("valid LIR").into_func();
            with alloc = alloc {
                let err = verify_secret_ct_lir(
                    func.view(),
                    SecretCtConfig::from_secret_params(&[0]),
                )
                .expect_err("secret Udiv must fail CT check");
                assert_eq!(err.block, 0);
                assert_eq!(err.kind, SecretCtViolationKind::SecretVarTimeDivRem);
            }
        }
    }

    #[test]
    fn lir_accepts_ct_eq_loop_over_secret_buffer_pointers() {
        let alloc = heap().alloc();
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I8)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let header = b.create_block(BlockKind::Normal);
        let body = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let pa = b.param(Ty::PTR);
        let pb = b.param(Ty::PTR);
        let len = b.param(Ty::I64);
        let zero64 = b.iconst(Ty::I64, 0);
        let zero8 = b.iconst(Ty::I8, 0);
        b.jump((header, &[zero64, zero8]));

        b.begin(header);
        let iv = b.param(Ty::I64);
        let acc = b.param(Ty::I8);
        let cont = b.icmp(IntCond::Ult, iv, len);
        b.br(Flags::NONE, cont, (body, &[]), (exit, &[acc]));

        b.begin(body);
        let elem_a = b.ptr_add(Flags::NONE, pa, iv);
        let elem_b = b.ptr_add(Flags::NONE, pb, iv);
        let xa = b.load(Ty::I8, Flags::NONE, elem_a, 0, MemAttrs::aligned(0));
        let xb = b.load(Ty::I8, Flags::NONE, elem_b, 0, MemAttrs::aligned(0));
        let x = b.binary(Op::Xor, Flags::NONE, xa, xb);
        let next_acc = b.binary(Op::Or, Flags::NONE, acc, x);
        let one = b.iconst(Ty::I64, 1);
        let next_iv = b.binary(Op::Add, Flags::NONE, iv, one);
        b.jump((header, &[next_iv, next_acc]));

        b.begin(exit);
        let final_acc = b.param(Ty::I8);
        b.ret(&[final_acc]);

        let func = b.finish_verified().expect("valid ct_eq loop").into_func();
        with alloc = alloc {
            let proof = verify_secret_ct_lir(
                func.view(),
                SecretCtConfig::from_secret_ptrs(&[0, 1]),
            )
            .expect("constant-time byte comparison loop must pass");
            assert!(proof.secret_values_tracked() >= 5);
        }
    }

    #[test]
    fn air_stage_a_auto_seeds_portable_ty_secret_and_catches_switch_int() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let u64_ty = types.push(PortableTy::U64);
            let secret_u64 = types.push(PortableTy::Secret(u64_ty));
            let mut builder = AirBodyBuilder::new(types);
            // Local 0: return u64
            builder.locals.push(LocalDecl {
                ty: u64_ty,
                kind: LocalKind::Return,
                mutable: true,
                drop_context: None,
                region_alloc: false,
            });
            // Local 1: param Secret<u64>
            builder.locals.push(LocalDecl {
                ty: secret_u64,
                kind: LocalKind::Param(0),
                mutable: false,
                drop_context: None,
                region_alloc: false,
            });
            builder.places.push(Place {
                local: Local(0),
                parent: None,
                projection: None,
                ty: u64_ty,
            });
            builder.places.push(Place {
                local: Local(1),
                parent: None,
                projection: None,
                ty: secret_u64,
            });
            builder.cases.push(SwitchCase { value: 0, target: crate::tys::Block(1) });
            builder.statements.push(Statement {
                kind: StmtKind::SwitchInt {
                    on: Operand::Copy(PlaceId(1)),
                    cases: Range { start: 0, end: 1 },
                    otherwise: crate::tys::Block(1),
                },
                span: Span::default(),
            });
            builder.statements.push(Statement { kind: StmtKind::Return, span: Span::default() });
            builder.blocks.push(BlockDecl {
                stmts: Range { start: 0, end: 1 },
                kind: AirBlockKind::Normal,
            });
            builder.blocks.push(BlockDecl {
                stmts: Range { start: 1, end: 2 },
                kind: AirBlockKind::Normal,
            });

            let body = LinearGuard::new(builder.finish(), |b: AirBody| b.drop_with(alloc));
            let verified = body.verify().expect("valid Stage A body");
            let err = verify_secret_ct_air(verified.view(), &[])
                .expect_err("SwitchInt on PortableTy::Secret must be rejected");
            assert_eq!(err.block, 0);
            assert_eq!(err.inst, 0);
            assert_eq!(err.kind, SecretCtViolationKind::SecretBranch);
        }
    }
}

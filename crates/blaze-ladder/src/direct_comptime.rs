//! Direct LIR Native Execution for Comptime (Tier 0 — Zero Wasm, Zero Subprocess, Zero `libc`).
//!
//! Compiles a pure Blaze LIR function (`blaze_lir::View`) straight through Blaze's own native
//! optimizing tier (`blaze_emit::Optimizer`: SROA + Aegraph + Strength Reduction + LICM + DCE
//! + frameless AArch64 codegen), seals and places it with `blaze_tier::record::{seal, place}`
//! into Blaze's own W^X [`blaze_launch_rt::exec::Executable`] (never RWX, never raw
//! `libc::mmap`, never `MAP_JIT`), and executes it directly in-process at native CPU speed.
//!
//! Together with `bstd::procs::hermetic` (Tier 1: macOS Seatbelt / Linux Landlock + seccomp for
//! heavy ecosystem proc macros & C build scripts), this eliminates WebAssembly completely from
//! Blaze's long-term compile-time execution architecture.

#![blaze::host_glue]

use core::time::Duration;

use blaze_code::image::ImageError;
use blaze_code::place::{At, PlaceError, Words};
use blaze_code::record::{Symbol, Target};
use blaze_core::wait::Clock;
use blaze_emit::Optimizer;
use blaze_launch_rt::exec::Executable;
use blaze_lir::{VerifyError, func::View, verify};
#[cfg(any(test, all(target_arch = "aarch64", unix)))]
use blaze_lir::{Ty, func::{Conv, Ext, FnAttrs, ParamKind, Sig, SigId}};
use blaze_own::Alloc;
use blaze_tier::{
    Arch, Machine, Names, Os, Outside, RoutinePlaces, Tier, TierError,
    record::{FormError, encode, place, read, seal},
};

/// Result of compiling and directly executing a pure LIR comptime function natively.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DirectExecResult {
    /// Raw 64-bit return value in `x0`.
    pub value: u64,
    /// Native code size emitted by `Optimizer` (bytes).
    pub code_bytes: usize,
    /// Wall time spent optimizing + emitting + placing native machine code.
    pub compile_time: Duration,
    /// Wall time spent executing the native machine code.
    pub exec_time: Duration,
}

/// Errors from direct native LIR comptime execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DirectExecError {
    /// Current host architecture does not yet support direct in-process `Optimizer` execution.
    UnsupportedHost,
    /// The LIR function failed verification, so it is outside the direct pure-comptime subset
    /// (route to Tier 1 `bstd::procs::hermetic` instead).
    Verify(VerifyError),
    /// A well-formed instruction is unsafe for unrestricted in-process execution.
    UnsafeComptimeOp { op: blaze_lir::Op, at: usize },
    /// A function carries state outside the pure leaf subset.
    UnsafeComptimeMetadata(&'static str),
    /// The entry is outside the fixed C ABI supported by the native call sites.
    UnsupportedSignature,
    /// The requested call does not match the verified entry.
    ArityMismatch { expected: usize, supplied: usize },
    /// `Optimizer` made no code for the function (e.g., external symbols / syscalls).
    Emit(TierError),
    /// The emitted code was not sealed into a record.
    Seal(FormError),
    /// The sealed record did not read back.
    Read(FormError),
    /// The record was not placed into the code page.
    Place(PlaceError),
    /// Blaze's W^X `Executable` allocator failed to make the code page.
    Exec(blaze_launch_rt::sys::SysError),
}

impl core::fmt::Display for DirectExecError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::UnsupportedHost => write!(f, "direct LIR JIT comptime requires an aarch64 host"),
            Self::Verify(e) => write!(f, "LIR function requires Tier 1 hermetic execution: LIR verify failed: {e:?}"),
            Self::UnsafeComptimeOp { op, at } => write!(f, "direct comptime cannot prove {op:?} safe at instruction {at}"),
            Self::UnsafeComptimeMetadata(reason) => write!(f, "direct comptime rejects {reason}"),
            Self::UnsupportedSignature => write!(f, "direct comptime requires a fixed C entry with 0–2 plain i64 arguments and one i64 result"),
            Self::ArityMismatch { expected, supplied } => write!(f, "direct comptime expected {expected} arguments, received {supplied}"),
            Self::Emit(e) => write!(f, "LIR function requires Tier 1 hermetic execution: {e:?}"),
            Self::Seal(e) => write!(f, "LIR function requires Tier 1 hermetic execution: seal failed: {e:?}"),
            Self::Place(e) => write!(f, "LIR function requires Tier 1 hermetic execution: place failed: {e:?}"),
            Self::Read(e) => write!(f, "blaze-launch-rt Executable failed: record read failed: {e:?}"),
            Self::Exec(e) => write!(f, "blaze-launch-rt Executable failed: {e}"),
        }
    }
}

impl std::error::Error for DirectExecError {}

struct PureNoNames;
impl Names for PureNoNames {
    fn name(&self, _of: Outside) -> Option<blaze_tier::Named<'_>> {
        None
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

struct PureLeafWords;
impl Words for PureLeafWords {
    fn word(&mut self, target: Target, _call: bool) -> Result<u64, ImageError> {
        Err(ImageError::Unbound { target })
    }

    fn value(&mut self, target: Target) -> Result<u64, ImageError> {
        let _ = target;
        Err(ImageError::Unbound { target })
    }
}

/// The only admitted entries are fixed C functions over unrestricted 64-bit words.
#[cfg(any(test, all(target_arch = "aarch64", unix)))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ComptimeSig {
    Nullary,
    Unary,
    Binary,
}

#[cfg(any(test, all(target_arch = "aarch64", unix)))]
impl ComptimeSig {
    fn entry(verified: blaze_lir::Verified<'_>) -> Result<Self, DirectExecError> {
        let view = verified.view();
        if view.head.ptr_bits != 64 || view.head.attrs & (FnAttrs::NAKED | FnAttrs::NORETURN) != 0 {
            return Err(DirectExecError::UnsupportedSignature);
        }
        Self::check(view.sig(SigId(view.head.sig)))
    }

    fn check(sig: Sig<'_>) -> Result<Self, DirectExecError> {
        // Even a scalar with range facts need not accept arbitrary u64 inputs.
        let [word] = sig.rets else {
            return Err(DirectExecError::UnsupportedSignature);
        };
        if Conv::from_byte(sig.conv) != Some(Conv::C)
            || sig.bits != 0
            || word.ty != Ty::I64.0
            || ParamKind::from_byte(word.kind) != Some(ParamKind::Value)
            || Ext::from_byte(word.ext) != Some(Ext::None)
            || word.facts != 0
        {
            return Err(DirectExecError::UnsupportedSignature);
        }
        match sig.params {
            [] => Ok(Self::Nullary),
            [a] if a == word => Ok(Self::Unary),
            [a, b] if a == word && b == word => Ok(Self::Binary),
            [..] => Err(DirectExecError::UnsupportedSignature),
        }
    }

    fn arity(self) -> usize {
        match self {
            Self::Nullary => 0,
            Self::Unary => 1,
            Self::Binary => 2,
        }
    }

    fn require(self, requested: Self) -> Result<(), DirectExecError> {
        if self != requested {
            return Err(DirectExecError::ArityMismatch { expected: self.arity(), supplied: requested.arity() });
        }
        Ok(())
    }
}

/// LIR verification establishes types and SSA. Native execution also requires every
/// instruction to be free of effects, traps and unproved promises, even in dead blocks.
#[cfg(any(test, all(target_arch = "aarch64", unix)))]
fn verify_pure_comptime_lir(verified: blaze_lir::Verified<'_>) -> Result<(), DirectExecError> {
    use blaze_lir::{BlockKind, FlagKind, Op};

    let view = verified.view();
    for at in 0..view.len() {
        let op = view.op(at);
        let safe = match op {
            Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst
            | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::And | Op::Or | Op::Xor | Op::Not
            | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi
            | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax
            | Op::Smin | Op::Smax | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow
            | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow | Op::Clz | Op::Ctz
            | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Icmp | Op::Fcmp | Op::Select
            | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::FptoUi
            | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub
            | Op::Fmul | Op::Fdiv | Op::FminNum | Op::FmaxNum | Op::Fminimum
            | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor
            | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd
            | Op::Freeze | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle
            | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor
            | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax
            | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask
            | Op::Project | Op::Jump | Op::Br | Op::Switch | Op::Return => true,
            Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem => {
                let mut operands = view.operands(at);
                let _dividend = operands.value();
                let divisor = operands.value();
                let ty = view.ty(divisor);
                let def = divisor.index();
                if !ty.is_scalar() || !ty.is_int() {
                    false
                } else if view.op(def) == Op::IconstWide {
                    // Verification requires a wide integer not to fit signed i32.
                    // Both zero and minus one fit, so neither can occur here.
                    true
                } else if view.op(def) == Op::Iconst {
                    // Narrow immediates are zero-padded. Above 32 bits the immediate
                    // is sign-extended, so -1 still has all 32 stored bits set.
                    let &word = view.data.get(def).ok_or(DirectExecError::UnsafeComptimeOp { op, at })?;
                    let width = ty.bits(view.head.ptr_bits).min(32);
                    let minus_one = u32::MAX >> (32 - width);
                    word != 0 && (matches!(op, Op::Udiv | Op::Urem) || word != minus_one)
                } else {
                    false
                }
            }
            // AArch64 lowers floating remainder to an external fmod or fmodf call.
            Op::Frem => false,
            Op::Trap | Op::Unreachable | Op::Resume | Op::Assume | Op::Null | Op::Uninit
            | Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp
            | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence
            | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter | Op::PtrAdd
            | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr
            | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::SlotLive | Op::SlotDead
            | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer | Op::DynAlloca
            | Op::StackSave | Op::StackRestore | Op::AddrSpaceCast | Op::Call | Op::CallIndirect
            | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect
            | Op::TargetIntrinsic | Op::Asm | Op::AsmBr | Op::Suspend | Op::Cancelled
            | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv
            | Op::TexSample | Op::RayQuery => false,
        };
        // Bits are reused between classes. Only the operation's own hints are harmless.
        if !safe || view.flags(at).0 & !op.info().flags.of_kind(FlagKind::Hint).0 != 0 {
            return Err(DirectExecError::UnsafeComptimeOp { op, at });
        }
    }
    if view.block_kinds.iter().any(|&kind| BlockKind::from_byte(kind) != Some(BlockKind::Normal)) {
        return Err(DirectExecError::UnsafeComptimeMetadata("non-normal blocks"));
    }
    if !view.slots.is_empty() || !view.refs.is_empty() || !view.asms.is_empty() || !view.intrinsics.is_empty() {
        return Err(DirectExecError::UnsafeComptimeMetadata("stack slots, references, assembly or intrinsics"));
    }
    Ok(())
}

/// A compiled, executable native LIR comptime kernel backed by [`blaze_launch_rt::exec::Executable`]
/// (strict W^X sealed RX memory, zero `libc`).
#[cfg(all(target_arch = "aarch64", unix))]
pub struct CompiledComptime {
    exec: Executable,
    sig: ComptimeSig,
    code_bytes: usize,
    compile_time: Duration,
}

#[cfg(all(target_arch = "aarch64", unix))]
impl CompiledComptime {
    /// Compiles and places a pure `blaze_lir::View` through `Optimizer` into a sealed W^X [`Executable`],
    /// timing the compile on `clock`; the emitted code and its record live in `alloc` until placed.
    pub fn compile(view: View<'_>, clock: &dyn Clock, alloc: Alloc<'_>) -> Result<Self, DirectExecError> {
        let start = clock.now();
        let os = if cfg!(target_os = "macos") { Os::MacOs } else { Os::Linux };
        let machine = Machine { arch: Arch::Arm64, os, features: Machine::LSE };
        let verified = verify(view).map_err(DirectExecError::Verify)?;
        let sig = ComptimeSig::entry(verified)?;
        verify_pure_comptime_lir(verified)?;
        let emitted = Optimizer::standalone().emit(verified, &PureNoNames, machine, alloc).map_err(DirectExecError::Emit)?;

        let sealed = seal(emitted).map_err(DirectExecError::Seal)?;
        // blaze_tier::record::encode writes directly into an allocator-bearing byte buffer.
        let mut bytes = crate::code_records::EncodedRecord::new_in(alloc);
        encode(&sealed, &mut bytes);
        let rec_view = read(&bytes).map_err(DirectExecError::Read)?;
        let code_bytes = rec_view.code().len();
        let relro_len = rec_view.relro().len();
        // The record reader checked the exponent against MOST_PART_ALIGN
        // (12). Even a maximal slice plus this padding fits usize on AArch64.
        let align = 1usize << rec_view.relro_align();
        let sym = Symbol::of_name("blaze direct comptime");

        let mut place_res: Result<(), PlaceError> = Ok(());
        let exec = Executable::written(code_bytes, relro_len + align - 1, |code, data| {
            // written supplies exactly the requested data length, and the
            // distance to the first aligned byte is at most align - 1.
            let skip = (align - data.as_ptr().addr() % align) % align;
            let got = data.len().saturating_sub(skip);
            let Some(relro) = data.get_mut(skip..skip + relro_len) else {
                place_res = Err(PlaceError::Size { symbol: sym, what: "relro", want: relro_len, got });
                return;
            };
            let at = At {
                code: blaze_own::Int::widen_to::<u64>(code.as_ptr().expose_provenance()),
                relro: blaze_own::Int::widen_to::<u64>(relro.as_ptr().expose_provenance()),
            };
            let mut words = PureLeafWords;
            place_res = place(&rec_view, sym, at, &mut words, code, relro);
        })
        .map_err(DirectExecError::Exec)?;

        place_res.map_err(DirectExecError::Place)?;

        Ok(Self {
            exec,
            sig,
            code_bytes,
            compile_time: clock.now().saturating_sub(start),
        })
    }

    pub fn code_bytes(&self) -> usize {
        self.code_bytes
    }

    pub fn compile_time(&self) -> Duration {
        self.compile_time
    }

    /// Invokes a 0-argument `() -> u64` pure comptime LIR function.
    pub fn call0(&self) -> Result<u64, DirectExecError> {
        self.sig.require(ComptimeSig::Nullary)?;
        // SAFETY: the borrowed mapping owns the checked C () -> i64 entry.
        let f: extern "C" fn() -> u64 = unsafe { self.exec.as_fn() };
        Ok(f())
    }

    /// Invokes a 1-argument `(u64) -> u64` pure comptime LIR function.
    pub fn call1(&self, a0: u64) -> Result<u64, DirectExecError> {
        self.sig.require(ComptimeSig::Unary)?;
        // SAFETY: the borrowed mapping owns the checked C (i64) -> i64 entry.
        let f: extern "C" fn(u64) -> u64 = unsafe { self.exec.as_fn() };
        Ok(f(a0))
    }

    /// Invokes a 2-argument `(u64, u64) -> u64` pure comptime LIR function.
    pub fn call2(&self, a0: u64, a1: u64) -> Result<u64, DirectExecError> {
        self.sig.require(ComptimeSig::Binary)?;
        // SAFETY: the borrowed mapping owns the checked C (i64, i64) -> i64 entry.
        let f: extern "C" fn(u64, u64) -> u64 = unsafe { self.exec.as_fn() };
        Ok(f(a0, a1))
    }
}

/// Compiles and executes a 1-argument pure LIR comptime kernel in one shot (zero Wasm, zero `libc`!),
/// timing both on `clock`.
pub fn exec_lir_u64_1(view: View<'_>, arg0: u64, clock: &dyn Clock, alloc: Alloc<'_>) -> Result<DirectExecResult, DirectExecError> {
    #[cfg(all(target_arch = "aarch64", unix))]
    {
        let compiled = CompiledComptime::compile(view, clock, alloc)?;
        let exec_start = clock.now();
        let value = compiled.call1(arg0)?;
        let exec_time = clock.now().saturating_sub(exec_start);
        Ok(DirectExecResult {
            value,
            code_bytes: compiled.code_bytes(),
            compile_time: compiled.compile_time(),
            exec_time,
        })
    }
    #[cfg(not(all(target_arch = "aarch64", unix)))]
    {
        let _ = (view, arg0, clock, alloc);
        Err(DirectExecError::UnsupportedHost)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ComptimeSig, Conv, DirectExecError, Ext, ParamKind, Sig, Ty, verify, verify_pure_comptime_lir,
    };
    #[cfg(all(target_arch = "aarch64", unix))]
    use super::{Alloc, CompiledComptime, View, exec_lir_u64_1};
    use blaze_lir::{
        Flags, IntCond, Op,
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        func::{BlockKind, ParamRec, RefKind, SigRec},
    };

    #[test]
    fn rejects_trapping_terminators_before_emission() {
        for op in [Op::Trap, Op::Unreachable] {
            let mut b = Builder::<_, Full>::new_in(64, blaze_own::testing::heap().alloc());
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            if op == Op::Trap {
                b.trap(1);
            } else {
                b.unreachable();
            }
            let func = crate::must_ok(b.finish_verified(), "valid trapping terminator");
            assert_eq!(verify_pure_comptime_lir(func.verified()), Err(DirectExecError::UnsafeComptimeOp { op, at: 0 }));
        }
    }

    #[test]
    fn rejects_non_normal_blocks_and_unused_references() {
        for kind in [BlockKind::Cold, BlockKind::Normal] {
            let mut b = Builder::<_, Full>::new_in(64, blaze_own::testing::heap().alloc());
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            if kind == BlockKind::Normal {
                let _unused = b.reference(RefKind::Func, 0);
            }
            let entry = b.create_block(kind);
            b.begin(entry);
            let zero = b.iconst(Ty::I64, 0);
            b.ret(&[zero]);
            let func = crate::must_ok(b.finish_verified(), "valid constant function");
            assert!(matches!(verify_pure_comptime_lir(func.verified()), Err(DirectExecError::UnsafeComptimeMetadata(_))));
        }
    }

    #[test]
    fn rejects_load_and_both_call_forms_independently_of_entry_abi() {
        for op in [Op::Load, Op::Call, Op::CallIndirect] {
            let mut b = Builder::<_, Full>::new_in(64, blaze_own::testing::heap().alloc());
            let word = Param::of(Ty::I64);
            let callee = b.sig(Conv::C, Variadic::No, &[], &[word]);
            let own = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[word]);
            b.set_signature(own);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let ptr = b.param(Ty::PTR);
            let value = if op == Op::Load {
                b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default())
            } else if op == Op::Call {
                let target = b.reference(RefKind::Func, 0);
                b.call(Flags::NONE, target, callee, &[])
            } else {
                b.call_indirect(Flags::NONE, ptr, callee, &[])
            };
            b.ret(&[value]);
            let func = crate::must_ok(b.finish_verified(), "valid load or call");
            assert_eq!(verify_pure_comptime_lir(func.verified()), Err(DirectExecError::UnsafeComptimeOp { op, at: 1 }));
        }
    }

    fn binary_policy(ty: Ty, op: Op, flags: Flags, rhs: Option<u128>) -> Result<(), DirectExecError> {
        let mut b = Builder::<_, Full>::new_in(64, blaze_own::testing::heap().alloc());
        let arg = Param::of(ty);
        let sig = b.sig(Conv::C, Variadic::No, &[arg], &[arg]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(ty);
        let y = match rhs {
            Some(bits) => b.iconst(ty, bits),
            None => x,
        };
        let result = b.binary(op, flags, x, y);
        b.ret(&[result]);
        let func = crate::must_ok(b.finish_verified(), "valid binary operation");
        verify_pure_comptime_lir(func.verified())
    }

    #[test]
    fn rejects_floating_remainder_before_emission() {
        for ty in [Ty::F32, Ty::F64] {
            assert_eq!(
                binary_policy(ty, Op::Frem, Flags::NONE, None),
                Err(DirectExecError::UnsafeComptimeOp { op: Op::Frem, at: 1 })
            );
        }
    }

    #[test]
    fn division_requires_a_proven_safe_scalar_divisor() {
        let vector = crate::must_some(Ty::vector(Ty::I32.elem(), 4), "four i32 lanes");
        for op in [Op::Udiv, Op::Urem, Op::Sdiv, Op::Srem] {
            assert_eq!(binary_policy(vector, op, Flags::NONE, None), Err(DirectExecError::UnsafeComptimeOp { op, at: 1 }));
            for ty in [Ty::I8, Ty::I16, Ty::I32, Ty::I64, Ty::I128] {
                assert_eq!(binary_policy(ty, op, Flags::NONE, None), Err(DirectExecError::UnsafeComptimeOp { op, at: 1 }));
                assert_eq!(binary_policy(ty, op, Flags::NONE, Some(0)), Err(DirectExecError::UnsafeComptimeOp { op, at: 2 }));
                for rhs in [3, u128::from_ne_bytes((-2i128).to_ne_bytes())] {
                    assert_eq!(binary_policy(ty, op, Flags::NONE, Some(rhs)), Ok(()));
                }
                let result = binary_policy(ty, op, Flags::NONE, Some(u128::MAX));
                if matches!(op, Op::Sdiv | Op::Srem) {
                    assert_eq!(result, Err(DirectExecError::UnsafeComptimeOp { op, at: 2 }));
                } else {
                    assert_eq!(result, Ok(()));
                }
            }
            for ty in [Ty::I32, Ty::I64, Ty::I128] {
                assert_eq!(binary_policy(ty, op, Flags::NONE, Some(u128::from_ne_bytes(i128::from(i32::MIN).to_ne_bytes()))), Ok(()));
            }
            for ty in [Ty::I64, Ty::I128] {
                for rhs in [0xffff_ffffu128, 1u128 << 40] {
                    assert_eq!(binary_policy(ty, op, Flags::NONE, Some(rhs)), Ok(()));
                }
            }
            for rhs in [1u128 << 64, (1u128 << 64) | u128::from(u64::MAX)] {
                assert_eq!(binary_policy(Ty::I128, op, Flags::NONE, Some(rhs)), Ok(()));
            }
        }
    }

    #[test]
    fn rejects_unproved_arithmetic_promises() {
        for (op, flags) in [
            (Op::Add, Flags::NSW), (Op::Sub, Flags::NUW), (Op::Shl, Flags::IN_RANGE),
            (Op::Lshr, Flags::EXACT), (Op::Or, Flags::DISJOINT), (Op::Udiv, Flags::NONZERO),
        ] {
            assert_eq!(
                binary_policy(Ty::I64, op, flags, Some(3)),
                Err(DirectExecError::UnsafeComptimeOp { op, at: 2 })
            );
        }
    }

    #[test]
    fn rejects_non_word_and_non_c_signatures() {
        fn byte<T: PartialEq>(value: T, decode: fn(u8) -> Option<T>) -> u8 {
            crate::must_some((0..=u8::MAX).find(|&b| decode(b).as_ref() == Some(&value)), "LIR wire byte")
        }

        let word = ParamRec { ty: Ty::I64.0, ..ParamRec::default() };
        let base = Sig { conv: byte(Conv::C, Conv::from_byte), bits: 0, params: &[word], rets: &[word] };
        assert_eq!(ComptimeSig::check(Sig { params: &[], ..base }), Ok(ComptimeSig::Nullary));
        assert_eq!(ComptimeSig::check(Sig { params: &[word, word], ..base }), Ok(ComptimeSig::Binary));
        for sig in [
            Sig { conv: byte(Conv::BlazeResult, Conv::from_byte), ..base },
            Sig { bits: SigRec::VARIADIC, ..base },
            Sig { params: &[word, word, word], ..base },
            Sig { rets: &[], ..base },
            Sig { rets: &[word, word], ..base },
        ] {
            assert_eq!(ComptimeSig::check(sig), Err(DirectExecError::UnsupportedSignature));
        }
        for bad in [
            ParamRec { ty: Ty::F64.0, ..word },
            ParamRec { ty: Ty::I32.0, ..word },
            ParamRec { kind: byte(ParamKind::Sret, ParamKind::from_byte), ..word },
            ParamRec { kind: byte(ParamKind::Byval, ParamKind::from_byte), ..word },
            ParamRec { ext: byte(Ext::Zext, Ext::from_byte), ..word },
            ParamRec { facts: 1, ..word },
        ] {
            assert_eq!(ComptimeSig::check(Sig { params: &[word, bad], ..base }), Err(DirectExecError::UnsupportedSignature));
            assert_eq!(ComptimeSig::check(Sig { rets: &[bad], ..base }), Err(DirectExecError::UnsupportedSignature));
        }
    }

    #[test]
    fn only_the_actual_entry_arity_is_callable() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let word = Param::of(Ty::I64);
        // An unrelated first signature must not determine the entry's ABI.
        let _other = b.sig(Conv::C, Variadic::No, &[], &[word]);
        let own = b.sig(Conv::C, Variadic::No, &[word], &[word]);
        b.set_signature(own);
        let block = b.create_block(BlockKind::Normal);
        b.begin(block);
        let arg = b.param(Ty::I64);
        b.ret(&[arg]);
        let func = crate::must_ok(b.finish_checked(), "identity LIR");
        let verified = crate::must_ok(verify(func.view()), "verified identity");
        let sig = crate::must_ok(ComptimeSig::entry(verified), "word ABI");
        assert_eq!(sig.require(ComptimeSig::Unary), Ok(()));
        let zero = Err(DirectExecError::ArityMismatch { expected: 1, supplied: 0 });
        let two = Err(DirectExecError::ArityMismatch { expected: 1, supplied: 2 });
        assert_eq!(sig.require(ComptimeSig::Nullary), zero);
        assert_eq!(sig.require(ComptimeSig::Binary), two);
        #[cfg(all(target_arch = "aarch64", unix))]
        {
            let clock = blaze_core::wait::Monotonic::new();
            let compiled = crate::must_ok(CompiledComptime::compile(func.view(), &clock, alloc), "compile identity");
            assert_eq!(compiled.call0(), Err(DirectExecError::ArityMismatch { expected: 1, supplied: 0 }));
            assert_eq!(compiled.call2(1, 2), Err(DirectExecError::ArityMismatch { expected: 1, supplied: 2 }));
            assert_eq!(compiled.call1(u64::MAX), Ok(u64::MAX));
        }
    }

    #[test]
    fn direct_lir_comptime_executes_loop_natively_without_wasm() {
        // Pure comptime kernel: sum(i * 8 + (n * 3)) for i in 0..n
        // Exercises SROA + Aegraph strength reduction (`* 8 -> shl 3`) + LICM (`n * 3` hoisted!)
        // + frameless AArch64 execution through `blaze_launch_rt::exec::Executable` (zero Wasm, zero libc!).
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let hdr = b.create_block(BlockKind::Normal);
        let body = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let n = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        b.jump((hdr, &[z, z]));

        b.begin(hdr);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let cond = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::EXPECT_TRUE, cond, (body, &[]), (exit, &[acc]));

        b.begin(body);
        let c8 = b.iconst(Ty::I64, 8);
        let c3 = b.iconst(Ty::I64, 3);
        let one = b.iconst(Ty::I64, 1);
        let scaled = b.binary(Op::Mul, Flags::NONE, i, c8);
        let inv = b.binary(Op::Mul, Flags::NONE, n, c3);
        let term = b.binary(Op::Add, Flags::NONE, scaled, inv);
        let next_acc = b.binary(Op::Add, Flags::NONE, acc, term);
        let next_i = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((hdr, &[next_i, next_acc]));

        b.begin(exit);
        let ret_val = b.param(Ty::I64);
        b.ret(&[ret_val]);

        let func = crate::must_ok(b.finish_verified(), "valid LIR");
        assert_eq!(verify_pure_comptime_lir(func.verified()), Ok(()));
        #[cfg(all(target_arch = "aarch64", unix))]
        execute_loop(func.view(), alloc);
    }

    #[cfg(all(target_arch = "aarch64", unix))]
    fn execute_loop(view: View<'_>, alloc: Alloc<'_>) {
        let n_val: u64 = 10_000;
        let expected: u64 = (0..n_val).map(|k| k * 8 + n_val * 3).sum();
        let clock = blaze_core::wait::Monotonic::new();
        let res = crate::must_ok(exec_lir_u64_1(view, n_val, &clock, alloc), "direct LIR Optimizer execution");
        assert_eq!(res.value, expected);
        assert!(
            res.code_bytes <= 256,
            "expected compact frameless AArch64 (scalar or vectorized/unrolled), got {} B",
            res.code_bytes
        );
        eprintln!(
            "direct LIR Optimizer comptime (10k iters, zero Wasm, zero libc): value={} code={}B compile={:?} exec={:?}",
            res.value, res.code_bytes, res.compile_time, res.exec_time
        );
    }
}

//! LIR, blaze's low-level IR (docs/plan/design/lir.md): one monomorphized function after
//! layout, the calling convention, drop elaboration and the UB checks, before instruction
//! selection. It is the one input of code generation: the baseline/Optimizer emitters, copy-and-patch
//! stencils and LLVM each read it, and none of them needs the front end.
//!
//! # Encoding
//!
//! A function ([`Func`]) is columns, Zig's tag plus one word ([docs/plan/design/bottom.md] section 13):
//! per instruction an [`Op`] (`ops`, a byte), its [`Flags`] (`flags`, a byte), its result
//! type ([`Ty`], `tys`, two bytes) and one word (`data`): an operand, an immediate, or where
//! its operands start in `extra`. Cold per-instruction columns sit apart: the memory-attribute
//! row (`attrs`) and the source location (`locs`). Signatures, slots, references, data, asm
//! and debug tables are columns too, lists in CSR.
//!
//! **A value is the index of the instruction that makes it.** A block's parameters are its
//! leading [`Op::Param`] instructions, so values are numbered in layout order (each block's
//! parameters, then each instruction's result) and two builds of one function are the same
//! bytes with no renumbering pass. The type of any operand is `tys[v]`, with no table beside.
//! Blocks are numbered in layout order too: block `b` is `ops[block_starts[b]..]` up to the
//! next block's start.
//!
//! # Semantics
//!
//! Every operation without flags is defined, as Cranelift's are: a shift masks its amount,
//! division by zero traps, `fpto*i` saturates, a load reads the bytes there. A flag is one of
//! three kinds ([`FlagKind`]): a *promise* is opt-in UB a consumer may drop (`nsw`,
//! `inbounds`, a load's range), a *meaning* must be honoured or strengthened (`volatile`, an
//! atomic ordering, a fence's scope), a *hint* may be dropped (`cold`, `expect_true`). The
//! facts are exactly those rustc's LLVM backend gives LLVM, no TBAA.
//!
//! # Parts
//!
//! - [`ty`], [`op`] and [`flags`]: the vocabulary, with [`Op::info`] saying each
//!   operation's operands, result, flags and whether it ends a block.
//! - [`func`]: the columns ([`Func`], owned in an allocator; [`View`], borrowed, of a
//!   `Func` or of a record read in place) and the rows of its tables.
//! - [`builder`]: [`Builder`], what the MIR lowering calls, with a full sink and a
//!   requests-only one (the reference walk).
//! - [`verify`]: the structure every reader relies on, then types, flags and dominance.
//! - [`print`] and [`parse`]: the text form, which round-trips byte for byte.
//! - [`persist`]: the blaze-format record, the columns as one buffer read in place.
//! - [`pack_wire`]: the compressed BZLP01 record decoded into owned columns.
//! - [`coroutine`]: the pass that splits a coroutine body, the one place `suspend` and
//!   `cancelled` are taken.
//!
//! The crate is a sans-IO core: it reads no clock, file or thread.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

extern crate alloc;

use blaze_own::{Alloc, cap, replace_linear};

/// Zero-extend a LIR word to a host index.
#[inline]
const fn index(word: u32) -> usize {
    #[cfg(target_pointer_width = "32")]
    {
        usize::from_le_bytes(word.to_le_bytes())
    }
    #[cfg(target_pointer_width = "64")]
    {
        let [a, b, c, d] = word.to_le_bytes();
        usize::from_le_bytes([a, b, c, d, 0, 0, 0, 0])
    }
}

/// Keep the low word of a host index, truncating any high bits.
#[inline]
const fn low32(value: usize) -> u32 {
    let [a, b, c, d, ..] = value.to_le_bytes();
    u32::from_le_bytes([a, b, c, d])
}

/// Zero-extend a host size to a 64-bit field.
#[inline]
const fn size64(value: usize) -> u64 {
    #[cfg(target_pointer_width = "32")]
    {
        let [a, b, c, d] = value.to_le_bytes();
        u64::from_le_bytes([a, b, c, d, 0, 0, 0, 0])
    }
    #[cfg(target_pointer_width = "64")]
    {
        u64::from_le_bytes(value.to_le_bytes())
    }
}

/// Release scratch columns on every exit, including failed verification.
struct GuardedVec<'a, T>(cap::Vec<T>, Alloc<'a>);

fn guard_vec<'a, T>(#[blaze::consumes] v: cap::Vec<T>, alloc: Alloc<'a>) -> GuardedVec<'a, T> {
    GuardedVec(v, alloc)
}

fn guard_filled<'a, T: Clone>(len: usize, value: T, alloc: Alloc<'a>) -> GuardedVec<'a, T> {
    guard_vec(with alloc = alloc { cap::Vec::from_elem(value, len) }, alloc)
}

fn scratch_vec<T>(capacity: usize, alloc: Alloc<'_>) -> GuardedVec<'_, T> {
    guard_vec(with alloc = alloc { cap::Vec::with_capacity(capacity) }, alloc)
}

impl<T> core::ops::Deref for GuardedVec<'_, T> {
    type Target = cap::Vec<T>;

    fn deref(&self) -> &cap::Vec<T> {
        &self.0
    }
}

impl<T> core::ops::DerefMut for GuardedVec<'_, T> {
    fn deref_mut(&mut self) -> &mut cap::Vec<T> {
        &mut self.0
    }
}

impl<T> GuardedVec<'_, T> {
    fn try_reserve(&mut self, additional: usize) -> Result<(), blaze_own::AllocFailure> {
        with alloc = self.1 { self.0.try_reserve(additional) }
    }

    fn try_reserve_exact(&mut self, additional: usize) -> Result<(), blaze_own::AllocFailure> {
        with alloc = self.1 { self.0.try_reserve_exact(additional) }
    }

    fn try_push(&mut self, #[blaze::consumes] value: T) -> Result<(), blaze_own::Refused<T>> {
        with alloc = self.1 { self.0.try_push(value) }
    }

    fn push(&mut self, #[blaze::consumes] value: T) {
        with alloc = self.1 { self.0.push(value) }
    }

    fn extend_from_slice(&mut self, other: &[T])
    where
        T: Clone,
    {
        with alloc = self.1 { self.0.extend_from_slice(other) }
    }

    fn extend_from_iter(&mut self, iter: impl IntoIterator<Item = T>) {
        with alloc = self.1 { self.0.extend_from_iter(iter) }
    }

    fn resize(&mut self, len: usize, value: T)
    where
        T: Clone,
    {
        with alloc = self.1 { self.0.resize(len, value) }
    }

    #[blaze::consumes]
    fn into_inner(mut self) -> cap::Vec<T> {
        replace_linear(&mut self.0, cap::Vec::new())
    }

    /// Release scratch storage before the next phase starts.
    #[blaze::consumes]
    fn free(self) {
        let alloc = self.1;
        with alloc = alloc { self.into_inner().free() }
    }
}

impl<T> Drop for GuardedVec<'_, T> {
    fn drop(&mut self) {
        with alloc = self.1 { self.0.clear_and_free() }
    }
}

/// LIR's integer arithmetic, one home: what the evaluator runs and the simplify stage folds by.
mod arith;
/// Bodies by identity and what a direct call reaches: the evaluator's and the inliner's seam.
pub mod body;
pub mod builder;
/// Canonical flat deduplicated CSR CFG, Cooper-Harvey-Kennedy dominator tree, post-dominators,
/// and loop analysis.
pub mod cfg;
/// The coroutine pass (decision D73): a body with `suspend`s to its `poll`, its state's drop
/// glue and the state's layout.
pub mod coroutine;
/// The zero-`Pin` sans-IO Machine ABI lowering and verification pass for one-shot lexical `.do`
/// coroutines (docs/plan/design/sans-io-machines.md).
pub mod coroutine_machine;
/// Whole-program defunctionalization of closed indirect-call sets into direct `Call` / dense `Switch`.
pub mod defunc;
/// The reference evaluator backends are tested against: in this crate's tests, and for a
/// backend's tests through the `eval` feature. Never in a build.
#[cfg(any(test, feature = "eval"))]
pub mod eval;
/// Outline frame-requiring paths after module inlining.
pub mod fastpath;
pub mod flags;
/// Deterministic fuel-accounting and cooperative-preemption pass for multi-tenant serverless LIR.
pub mod fuel;
pub mod func;
/// The one generator of random LIR functions for tests (rule 30): the tier fuzzer's flat
/// programs and the simplify passes' structured inputs, each drawn from a `blaze_sim` tape.
/// In this crate's tests, and for a backend's tests through the `random` feature. Never in a
/// build. (Not `gen`: a reserved word in edition 2024.)
#[cfg(any(test, feature = "random"))]
pub mod random;
/// The trivial inliner (D98's first point): small loop-free bodies and `#[inline(always)]`
/// spliced in front of the fast tier.
pub mod inline;
/// In-process execution of verified LIR with isolated memory and explicit fuel.
pub mod interp;
/// Legalize (INTRINSICS.md 3.2, 3.5): vectors to scalars, `f16` widened, `f128` to
/// compiler_builtins calls, in front of the Reference and Fast tiers only.
pub mod legalize;
pub mod loop_entry;
/// Cross-function bottom-up Tarjan SCC ThinLTO and JIT tier-up planning.
pub mod lto;
/// Numeric contract lowering, promise-drop refinement, and float-flag verification.
pub mod numeric;
pub mod op;
pub mod pack_wire;
pub mod parse;
pub mod persist;
/// PGO site and body weight tables for guided inlining, LTO, and JIT tier-up.
pub mod pgo;
pub mod polyhedral;
/// Portable, content-addressed, join-semilattice `.blzpgo` (`BLZPGO01`) profile format.
pub use blaze_portable_pgo as portable_pgo;
/// GVN-PRE / Knoop-Rüthing-Steffen Lazy Code Motion over pure non-trapping LIR expressions.
pub mod pre;
pub mod print;
/// The linear simplify stage in front of the Fast tier (backend-next.md D100 point 1): scalar
/// replacement of slots that do not escape, then (S2) propagation and dead code.
pub mod simplify;
/// ThinLTO function summaries for cost-model inlining and incremental early cutoff.
pub mod summary;
/// Proof-Carrying Native Serverless isolation gate (`TenantCert`, fuel cycle coverage, SLH).
pub mod tenant_cert;
pub mod ty;
pub mod verify;

pub use builder::{
    BuildError, Builder, DataPosition, DefaultSink, Full, FuncSink, LirSink, Requests,
    RequestsOnly, RequestsSink, Sink,
};
pub use func::PositionField;
pub use flags::{AlgebraicLaws, AtomicRmw, FlagClass, FlagKind, Flags, FloatCond, IntCond, Ordering};
pub use func::{Block, BlockKind, Func, Head, LirTables, LirTablesView, Value, View};
pub use op::{
    ALL_OPS, ConversionOp, End, Field, GpuBuiltinKind, GpuDerivKind, Info, Layout, LegalOp, NonCpuOp,
    Op, Operands, RayQueryKind, Res, SubgroupKind, TexSampleKind, gpu_barrier,
};
pub use parse::{ParseError, parse, parse_in};
pub use print::print;
#[cfg(any(test, feature = "cert"))]
pub use simplify::{
    BvTranslationCert, BvTranslationVerdict, CertifiedParamProof, RewriteRuleReport,
    cert_validate, certified_opt, validate_pass_bv_lrat, verify_optimizer_rewrite_suite,
};
pub use simplify::{
    ALGEBRAIC_LAW_CERT_DOMAIN, AlgebraicLawTable, CallAlgebraicSpec, algebraic_law_cert_digest,
    ParamProof, SemProofOutput, SemProofStats,
    VtableMethodOffset, VtableSlotOffset,
    aegraph, amac, apply_semantic_proofs, apply_semantic_proofs_auto, bce, bce_hoist,
    coldsplit, coro_opt, devirt, escape, find_vtable_load_slot, gemm,
    ifconv, jump_thread, licm, loopnest, mach_egraph, modulo_sched, prefetch, reg_budget,
    rvsdg, sched, semproof, simd_idioms, slp, soa, stream_fusion, superopt, taildup, thread_jumps,
    unroll, unswitch, vectorize,
};
#[cfg(any(test, feature = "eval"))]
pub use simplify::validate;
pub use ty::{AddrSpace, Scalar, Ty};
pub use verify::{StreamVerifier, Verified, VerifiedFunc, VerifyError, verify, verify_in};

/// The version of what LIR's bytes mean: its operations, their operands and flags, its types
/// and tables. Part of the record's schema ([`persist::SCHEMA`]) and of every key of a LIR, so
/// a change to any of them is a new version. 3: data rows hold source positions
/// (`DataRec::positions_first`/`positions_len`, the `data_positions` column), filled when the
/// program is placed (rule 71); 2 had none. 4: GPU zero-growth core (`AddrSpace`, opaque GPU
/// resource scalars, `Conv::Gpu*`, `FnAttrs::GPU_CONVERGENT`, `SlotKind::WorkgroupShared`, and
/// GPU ops `148..=155`). 5: verified `#[blaze::pure]` function attribute (`FnAttrs::PURE`) and
/// call-site purity promise flag (`Flags::PURE`).
pub const VERSION: u64 = 5;

#[cfg(test)]
mod coroutine_tests;
#[cfg(test)]
mod gpu_tests;
#[cfg(test)]
mod inline_tests;
#[cfg(test)]
mod loop_entry_tests;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tiers;

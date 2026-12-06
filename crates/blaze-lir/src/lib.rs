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

/// A test's expected returned values in the test heap: `vals![a, b]` is `[a, b]` as the
/// `Vec<Val, TestHeap>` an `Outcome::Returned` of a run in `TestHeap` holds.
#[cfg(test)]
macro_rules! vals {
    ($($value:expr),* $(,)?) => {
        [$($value),*].to_vec_in(blaze_own::testing::TestHeap)
    };
}

/// LIR's integer arithmetic, one home: what the evaluator runs and the simplify stage folds by.
mod arith;
/// Bodies by identity and what a direct call reaches: the evaluator's and the inliner's seam.
pub mod body;
pub mod builder;
/// Canonical flat deduplicated CSR CFG, Cooper-Harvey-Kennedy dominator tree, post-dominators,
/// and loop analysis.
pub mod cfg;
/// SSA constant-time information-flow verifier (docs/plan/design/constant-time.md).
pub mod const_time;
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
pub mod flags;
/// Hopcroft `O(n log n)` Myhill-Nerode state-machine minimization and canonical `Switch` emission.
pub mod fsm_min;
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
/// Legalize (INTRINSICS.md 3.2, 3.5): vectors to scalars, `f16` widened, `f128` to
/// compiler_builtins calls, in front of the Reference and Fast tiers only.
pub mod legalize;
pub mod loop_entry;
/// Cross-function bottom-up Tarjan SCC ThinLTO and JIT tier-up planning.
pub mod lto;
/// Numeric contract lowering, promise-drop refinement, and float-flag verification.
pub mod numeric;
pub mod op;
pub mod parse;
pub mod persist;
/// PGO site and body weight tables for guided inlining, LTO, and JIT tier-up.
pub mod pgo;
/// Portable, content-addressed, join-semilattice `.blzpgo` (`BLZPGO01`) profile format.
pub mod portable_pgo;
/// GVN-PRE / Knoop-Rüthing-Steffen Lazy Code Motion over pure non-trapping LIR expressions.
pub mod pre;
pub mod print;
/// Sub-byte & quantized numerics lowering, bit-exact IEEE/OCP FP8 oracles, and NEON helpers.
pub mod quant;
/// The linear simplify stage in front of the Fast tier (backend-next.md D100 point 1): scalar
/// replacement of slots that do not escape, then (S2) propagation and dead code.
pub mod simplify;
/// `.do` coroutine frame layout onto `TenantMemorySlice` and `fn main() using ...` capability manifest.
pub mod slice_frame;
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
pub use flags::{AtomicRmw, FlagClass, FlagKind, Flags, FloatCond, IntCond, Ordering};
pub use func::{Block, BlockKind, Func, Head, LirTables, LirTablesView, Value, View};
pub use op::{
    End, Field, GpuBuiltinKind, GpuDerivKind, Info, Layout, Op, Operands, RayQueryKind, Res, SubgroupKind,
    TexSampleKind, gpu_barrier,
};
pub use parse::{ParseError, parse, parse_in};
pub use print::print;
pub use simplify::{
    BvTranslationCert, BvTranslationVerdict, CertifiedOptResult, CertifiedOptVerdict,
    CertifiedParamProof, CertifiedSemProofOutput, ParamProof, RewriteRuleReport, SemProofOutput,
    SemProofStats, amac, apply_certified_semantic_proofs, apply_semantic_proofs,
    apply_semantic_proofs_auto, bce, bce_hoist,
    cert_validate, certified_opt, coldsplit, coro_opt, devirt, egraph, escape, gemm, ifconv,
    jump_thread, loopnest, mach_egraph, memopt, modulo_sched, optimize_and_certify, prefetch,
    rvsdg, sched, semproof, simd_idioms, slp, soa, speculate, stream_fusion, superopt, taildup,
    thread_jumps, unroll, unswitch, validate_pass_bv_lrat, vectorize,
    verify_optimizer_rewrite_suite,
};
#[cfg(any(test, feature = "eval"))]
pub use simplify::validate;
pub use ty::{AddrSpace, Scalar, Ty};
pub use verify::{Verified, VerifiedFunc, VerifyError, verify, verify_in};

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

//! [`LlvmTier`]: implements `blaze_tier::Tier` over a caller-owned confined `blaze-opt` [`Worker`].
//!
//! Strictly one-way: `Verified<'_>` LIR -> `.ll` (`lower.rs`) -> `Worker::compile` ->
//! `ingest_object` (`ingest.rs`) -> `Emitted<'a>` (ready for `blaze_tier::record::seal`).
//! Zero silent fallback on any failure (Rule 3).

use blaze_lir::Verified;
use blaze_own::{AVec, Alloc, Vec};
use blaze_tier::{Emitted, Machine, Names, Tier, TierError, TierName};

use crate::{
    PIPELINE_GPU_V1, PIPELINE_V1,
    driver::{DriverError, Worker},
    ingest::{CompileOutput, IngestError, ingest_object},
    lower::{CompileInput, LowerError, lower_to_ir, target_triple},
    wire::{CompileRequest, CompileResponse, DoneStatus, OfferedBc, OptLevel},
};

/// Configuration for [`LlvmTier`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OptConfig<'c> {
    /// Explicit LLVM target CPU (e.g. `"apple-m1"`, `"generic"`, `"x86-64-v3"` — NEVER `"native"`).
    pub cpu: &'c str,
    /// Named LLVM pipeline (`PIPELINE_V1 = "blaze-opt-v1"`).
    pub pipeline: &'c str,
    /// Optimization level passed to `blaze-opt`.
    pub opt_level: OptLevel,
    /// Emit post-simplification LLVM bitcode for downstream offer sets.
    pub emit_bitcode: bool,
    /// Per-job deadline on the driver's clock, in nanoseconds.
    pub deadline_ns: u64,
}

impl<'c> OptConfig<'c> {
    /// Default M1 configuration targeting `cpu` with `blaze-opt-v1` at `-O2`.
    pub const fn standard(cpu: &'c str, deadline_ns: u64) -> OptConfig<'c> {
        OptConfig {
            cpu,
            pipeline: PIPELINE_V1,
            opt_level: OptLevel::O2,
            emit_bitcode: false,
            deadline_ns,
        }
    }

    /// Default GPU configuration targeting `cpu` (e.g. `"sm_80"` or `"gfx1100"`) with
    /// `blaze-gpu-opt-v1` at `-O3`.
    pub const fn gpu(cpu: &'c str, deadline_ns: u64) -> OptConfig<'c> {
        OptConfig {
            cpu,
            pipeline: PIPELINE_GPU_V1,
            opt_level: OptLevel::O3,
            emit_bitcode: false,
            deadline_ns,
        }
    }
}

/// The LLVM optimizing tier backed by a confined `blaze-opt` [`Worker`].
pub struct LlvmTier<'w, 'c, W: Worker> {
    worker: &'w W,
    config: OptConfig<'c>,
}

impl<'w, 'c, W: Worker> LlvmTier<'w, 'c, W> {
    pub const fn new(worker: &'w W, config: OptConfig<'c>) -> LlvmTier<'w, 'c, W> {
        LlvmTier { worker, config }
    }

    /// Compiles a full [`CompileInput`] (with optional offer set, `CalleeFacts`, and trap sources).
    pub fn compile_input<'a>(
        &self,
        input: &CompileInput<'_>,
        alloc: Alloc<'a>,
    ) -> Result<CompileOutput<'a>, TierError> {
        let mut ir_bytes: AVec<'a, u8> = Vec::new_in(alloc);
        let lower_map = lower_to_ir(input, &mut ir_bytes, alloc).map_err(map_lower_err)?;

        let features = core::str::from_utf8(input.func.view().features)
            .map_err(|_| TierError::Refused { tier: Self::NAME, inst: None, what: "non-UTF-8 target features" })?;

        let mut offered_bc: AVec<'a, OfferedBc<'_>> = Vec::with_capacity_in(input.offer.len(), alloc);
        for item in input.offer {
            offered_bc.push(OfferedBc { symbol: item.symbol, bitcode: item.bitcode });
        }

        let req = CompileRequest {
            job_id: 0, // assigned monotonically by the worker session
            opt_level: self.config.opt_level,
            emit_bitcode: self.config.emit_bitcode,
            triple: target_triple(input.machine),
            cpu: self.config.cpu,
            features,
            pipeline: self.config.pipeline,
            root_sym: lower_map.root_symbol,
            ir_bytes: ir_bytes.as_slice(),
            offered_bc: offered_bc.as_slice(),
        };

        let resp = self
            .worker
            .compile(&req, self.config.deadline_ns, alloc)
            .map_err(map_driver_err)?;

        match resp.status {
            DoneStatus::Ok => {}
            DoneStatus::VerifyErr => {
                return Err(TierError::Refused {
                    tier: Self::NAME,
                    inst: None,
                    what: "blaze-opt rejected LLVM IR verification (or musttail ABI)",
                });
            }
            DoneStatus::PipelineErr => {
                return Err(TierError::Refused {
                    tier: Self::NAME,
                    inst: None,
                    what: "blaze-opt optimization pipeline failed",
                });
            }
            DoneStatus::CodegenErr => {
                return Err(TierError::Refused {
                    tier: Self::NAME,
                    inst: None,
                    what: "blaze-opt native codegen failed",
                });
            }
        }

        ingest_object(
            input.machine,
            resp.object.as_slice(),
            resp.remarks.as_slice(),
            resp.bitcode.as_slice(),
            &lower_map,
            input.names,
            alloc,
        )
        .map_err(|e| map_ingest_err(e, input.machine))
    }

    /// Compiles a GPU `Verified<'_>` LIR function (`Arch::Nvptx64` or `Arch::Amdgpu`) through the
    /// confined `blaze-opt` worker, returning the raw response (`.ptx` text in `resp.assembly` for
    /// NVPTX, or HSACO/ELF object in `resp.object` for AMDGPU).
    pub fn compile_gpu_input<'a>(
        &self,
        input: &CompileInput<'_>,
        alloc: Alloc<'a>,
    ) -> Result<CompileResponse<'a>, TierError> {
        if !input.machine.arch.is_gpu() {
            return Err(TierError::Machine { tier: Self::NAME, machine: input.machine });
        }
        let mut ir_bytes: AVec<'a, u8> = Vec::new_in(alloc);
        let lower_map = lower_to_ir(input, &mut ir_bytes, alloc).map_err(map_lower_err)?;

        let features = core::str::from_utf8(input.func.view().features)
            .map_err(|_| TierError::Refused { tier: Self::NAME, inst: None, what: "non-UTF-8 target features" })?;

        let mut offered_bc: AVec<'a, OfferedBc<'_>> = Vec::with_capacity_in(input.offer.len(), alloc);
        for item in input.offer {
            offered_bc.push(OfferedBc { symbol: item.symbol, bitcode: item.bitcode });
        }

        let req = CompileRequest {
            job_id: 0,
            opt_level: self.config.opt_level,
            emit_bitcode: self.config.emit_bitcode,
            triple: target_triple(input.machine),
            cpu: self.config.cpu,
            features,
            pipeline: self.config.pipeline,
            root_sym: lower_map.root_symbol,
            ir_bytes: ir_bytes.as_slice(),
            offered_bc: offered_bc.as_slice(),
        };

        let resp = self
            .worker
            .compile(&req, self.config.deadline_ns, alloc)
            .map_err(map_driver_err)?;

        match resp.status {
            DoneStatus::Ok => Ok(resp),
            DoneStatus::VerifyErr => Err(TierError::Refused {
                tier: Self::NAME,
                inst: None,
                what: "blaze-opt rejected GPU LLVM IR verification",
            }),
            DoneStatus::PipelineErr => Err(TierError::Refused {
                tier: Self::NAME,
                inst: None,
                what: "blaze-opt GPU optimization pipeline failed",
            }),
            DoneStatus::CodegenErr => Err(TierError::Refused {
                tier: Self::NAME,
                inst: None,
                what: "blaze-opt GPU codegen failed",
            }),
        }
    }
}

impl<W: Worker> Tier for LlvmTier<'_, '_, W> {
    // Discriminant 2 (`TierName::Optimized` today; renamed to `TierName::Llvm` in M3).
    const NAME: TierName = TierName::Optimized;

    fn emit<'a>(
        &self,
        func: Verified<'_>,
        names: &dyn Names,
        machine: Machine,
        alloc: Alloc<'a>,
    ) -> Result<Emitted<'a>, TierError> {
        let input = CompileInput {
            func,
            names,
            machine,
            cpu: self.config.cpu,
            callee_facts: &[],
            offer: &[],
            trap_sources: &[],
        };
        let output = self.compile_input(&input, alloc)?;
        Ok(output.emitted)
    }
}

fn map_lower_err(err: LowerError) -> TierError {
    const TIER: TierName = TierName::Optimized;
    match err {
        LowerError::UnsplitCoroutine { inst } => {
            TierError::Refused { tier: TIER, inst: Some(inst), what: "unsplit coroutine op" }
        }
        LowerError::UnsupportedConv { inst, .. } => {
            TierError::Refused { tier: TIER, inst, what: "calling convention unsupported on this LLVM target" }
        }
        LowerError::TrapCodeOutOfRange { inst, .. } => {
            TierError::Refused { tier: TIER, inst: Some(inst), what: "trap code exceeds imm16" }
        }
        LowerError::NonUtf8Features => {
            TierError::Refused { tier: TIER, inst: None, what: "non-UTF-8 target features" }
        }
        LowerError::NonUtf8Text { inst } => {
            TierError::Refused { tier: TIER, inst: Some(inst), what: "non-UTF-8 intrinsic or asm text" }
        }
        LowerError::PointerWidthMismatch { .. } => {
            TierError::Refused { tier: TIER, inst: None, what: "pointer width mismatch (64-bit required)" }
        }
        LowerError::UnsupportedForm { inst, what } => {
            TierError::Refused { tier: TIER, inst: Some(inst), what }
        }
        LowerError::MissingName { of } => TierError::NoName { tier: TIER, of },
    }
}

fn map_driver_err(err: DriverError) -> TierError {
    const TIER: TierName = TierName::Optimized;
    let what = match err {
        DriverError::Run(_) => "blaze-opt child process I/O or spawn failed",
        DriverError::Session(_) => "blaze-opt helper session failed or violated limits/confinement",
        DriverError::Step(_) => "blaze-opt driver state machine step error",
        DriverError::NoChild => "blaze-opt child handle missing",
        DriverError::NoResponse => "blaze-opt finished without returning a response",
        DriverError::Busy => "blaze-opt worker session is already busy",
    };
    TierError::Refused { tier: TIER, inst: None, what }
}

fn map_ingest_err(err: IngestError, machine: Machine) -> TierError {
    const TIER: TierName = TierName::Optimized;
    match err {
        IngestError::UnsupportedMachine(_) => TierError::Machine { tier: TIER, machine },
        IngestError::MissingName(of) => TierError::NoName { tier: TIER, of },
        IngestError::Seal(error) => TierError::Record { tier: TIER, error },
        IngestError::PartTooLarge { part } => TierError::TooLarge { tier: TIER, what: part },
        IngestError::Object(_) => TierError::Refused { tier: TIER, inst: None, what: "malformed object from blaze-opt" },
        IngestError::Remarks(_) => TierError::Refused { tier: TIER, inst: None, what: "malformed or unknown YAML optimization remarks" },
        IngestError::MissingRootSymbol => TierError::Refused { tier: TIER, inst: None, what: "root symbol missing from object" },
        IngestError::RootNotInCode => TierError::Refused { tier: TIER, inst: None, what: "root symbol not in code section" },
        IngestError::RootNotAtZero { .. } => TierError::Refused { tier: TIER, inst: None, what: "root symbol not at code offset 0" },
        IngestError::ForbiddenSection { .. } => TierError::Refused { tier: TIER, inst: None, what: "forbidden writable or TLS section in object" },
        IngestError::AlignmentTooLarge { .. } => TierError::TooLarge { tier: TIER, what: "section alignment" },
        IngestError::UnsupportedReloc { .. } => TierError::Refused { tier: TIER, inst: None, what: "unsupported code relocation kind" },
        IngestError::UnsupportedRelroReloc { .. } => TierError::Refused { tier: TIER, inst: None, what: "unsupported relro relocation kind" },
        IngestError::MisalignedRelroWord { .. } => TierError::Refused { tier: TIER, inst: None, what: "misaligned relro word" },
        IngestError::UnsupportedSymbolDef => TierError::Refused { tier: TIER, inst: None, what: "unsupported symbol definition kind" },
        IngestError::UnknownSymbol => TierError::Refused { tier: TIER, inst: None, what: "unknown external symbol in object" },
        IngestError::InvalidCNameTarget(_) => TierError::Refused { tier: TIER, inst: None, what: "C name given for unsupported reference kind" },
        IngestError::UnsupportedUnwind { .. } => TierError::Refused { tier: TIER, inst: None, what: "unsupported unwind encoding (DWARF)" },
        IngestError::MissingDataPositionSymbol { .. } => TierError::Refused { tier: TIER, inst: None, what: "own data symbol for source position missing" },
        IngestError::BadPositionSlot { .. } => TierError::Refused { tier: TIER, inst: None, what: "invalid source-position slot in own data" },
    }
}

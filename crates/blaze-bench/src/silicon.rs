//! Zero-noise deterministic silicon cost & code-size model (`SiliconCost`).
//!
//! Models Apple Silicon (M-series AArch64), ARM Neoverse (N2/V2 AArch64), and x86_64
//! (Zen 4 / Golden Cove class) uop counts, critical-path latency cycles, per-port throughput
//! pressure (in milli-cycles), and exact emitted machine-code bytes.
//!
//! 0.00% measurement noise across every machine and OS: used as Gate 3 of verified-optimizer
//! acceptance alongside interleaved runtime benchmarking.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

/// Target microarchitecture modeled by [`SiliconCost`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MicroArch {
    /// Apple Silicon M-series (M1–M4 AArch64): 8-wide decode, 6 ALU, 2 Mul/Div, 3 Ld/St, 4 NEON/FP.
    AppleMSeries,
    /// ARM Neoverse N2/V2 server AArch64: 5-wide decode, 4 ALU, 2 Mul/Div, 3 Ld/St, 2–4 ASIMD/SVE.
    ArmNeoverse,
    /// Modern out-of-order x86_64 (Zen 4 / Golden Cove class): 4–6 wide decode, 4 ALU, 1–2 Mul/Div,
    /// 2–3 Ld/St, 2–3 SIMD, variable instruction byte lengths.
    X86_64Generic,
}

impl MicroArch {
    /// Canonical stable identifier for reports and `blaze-tab` output.
    #[inline]
    pub const fn name(self) -> &'static str {
        match self {
            MicroArch::AppleMSeries => "apple-m-aarch64",
            MicroArch::ArmNeoverse => "arm-neoverse-aarch64",
            MicroArch::X86_64Generic => "x86_64-generic",
        }
    }

    /// Decode / rename front-end width in uops per cycle (milli-cycles per uop = `1000 / width`).
    #[inline]
    pub const fn decode_milli_cycles_per_uop(self) -> u32 {
        match self {
            MicroArch::AppleMSeries => 125,  // 8 uops/cycle
            MicroArch::ArmNeoverse => 200,   // 5 uops/cycle
            MicroArch::X86_64Generic => 200, // 5 uops/cycle
        }
    }
}

/// Exhaustive machine/IR operation class modeled by [`SiliconCost`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OpKind {
    /// Integer add/sub/neg/cmp.
    IntAlu,
    /// Bitwise and/or/xor/not/bit-test.
    IntBitwise,
    /// Shift / rotate / bitfield extract.
    IntShift,
    /// Conditional select (`csel` / `cmov`).
    Select,
    /// Integer multiply (32/64-bit).
    IntMul,
    /// Integer divide / remainder.
    IntDiv,
    /// Load from L1D cache.
    Load,
    /// Store to L1D cache.
    Store,
    /// Direct / conditional branch.
    Branch,
    /// Floating-point add/sub/mul.
    FpAlu,
    /// Floating-point fused multiply-add.
    FpFma,
    /// Floating-point divide / sqrt.
    FpDiv,
    /// 128-bit SIMD integer/FP ALU (`NEON` / `SSE` / `AVX`).
    SimdAlu,
    /// 128-bit SIMD FMA.
    SimdFma,
    /// Direct function call / return boundary.
    Call,
    /// Memory / compiler barrier or atomic fence.
    Barrier,
}

/// Per-execution-port throughput pressure in milli-cycles (1000 = 1 full cycle on a port class).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct PortPressure {
    pub alu_milli: u32,
    pub mul_div_milli: u32,
    pub mem_milli: u32,
    pub fp_simd_milli: u32,
    pub branch_milli: u32,
}

impl PortPressure {
    /// Adds another [`PortPressure`] saturating at `u32::MAX`.
    #[inline]
    pub const fn saturating_add(self, rhs: Self) -> Self {
        Self {
            alu_milli: self.alu_milli.saturating_add(rhs.alu_milli),
            mul_div_milli: self.mul_div_milli.saturating_add(rhs.mul_div_milli),
            mem_milli: self.mem_milli.saturating_add(rhs.mem_milli),
            fp_simd_milli: self.fp_simd_milli.saturating_add(rhs.fp_simd_milli),
            branch_milli: self.branch_milli.saturating_add(rhs.branch_milli),
        }
    }

    /// Bottleneck port throughput floor in milli-cycles.
    #[inline]
    pub const fn max_port_milli(self) -> u32 {
        let mut m = self.alu_milli;
        if self.mul_div_milli > m {
            m = self.mul_div_milli;
        }
        if self.mem_milli > m {
            m = self.mem_milli;
        }
        if self.fp_simd_milli > m {
            m = self.fp_simd_milli;
        }
        if self.branch_milli > m {
            m = self.branch_milli;
        }
        m
    }
}

/// Deterministic single-operation silicon cost entry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OpCost {
    /// Micro-op count entering rename/ROB.
    pub uops: u32,
    /// Data-dependency latency in cycles.
    pub latency_cycles: u32,
    /// Execution-port throughput pressure in milli-cycles.
    pub ports: PortPressure,
    /// Typical emitted machine-code size in bytes (`4` fixed on AArch64; variable on x86_64).
    pub code_bytes: u32,
}

/// Looks up the deterministic [`OpCost`] of `op` on `arch` (exhaustive match, zero wildcards).
pub const fn op_cost(arch: MicroArch, op: OpKind) -> OpCost {
    match arch {
        MicroArch::AppleMSeries => match op {
            OpKind::IntAlu => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 167, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::IntBitwise => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 167, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::IntShift => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 167, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::Select => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 167, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::IntMul => OpCost {
                uops: 1,
                latency_cycles: 3,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 500, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::IntDiv => OpCost {
                uops: 2,
                latency_cycles: 10,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 4_000, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::Load => OpCost {
                uops: 1,
                latency_cycles: 4,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 334, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::Store => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 500, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::Branch => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 500 },
                code_bytes: 4,
            },
            OpKind::FpAlu => OpCost {
                uops: 1,
                latency_cycles: 3,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 250, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::FpFma => OpCost {
                uops: 1,
                latency_cycles: 4,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 250, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::FpDiv => OpCost {
                uops: 1,
                latency_cycles: 10,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 2_500, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::SimdAlu => OpCost {
                uops: 1,
                latency_cycles: 2,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 250, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::SimdFma => OpCost {
                uops: 1,
                latency_cycles: 4,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 250, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::Call => OpCost {
                uops: 2,
                latency_cycles: 3,
                ports: PortPressure { alu_milli: 167, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 500 },
                code_bytes: 4,
            },
            OpKind::Barrier => OpCost {
                uops: 2,
                latency_cycles: 12,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 2_000, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
        },
        MicroArch::ArmNeoverse => match op {
            OpKind::IntAlu => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 250, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::IntBitwise => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 250, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::IntShift => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 250, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::Select => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 250, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::IntMul => OpCost {
                uops: 1,
                latency_cycles: 3,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 500, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::IntDiv => OpCost {
                uops: 2,
                latency_cycles: 12,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 5_000, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::Load => OpCost {
                uops: 1,
                latency_cycles: 4,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 334, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::Store => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 500, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::Branch => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 500 },
                code_bytes: 4,
            },
            OpKind::FpAlu => OpCost {
                uops: 1,
                latency_cycles: 3,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 500, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::FpFma => OpCost {
                uops: 1,
                latency_cycles: 4,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 500, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::FpDiv => OpCost {
                uops: 1,
                latency_cycles: 12,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 4_000, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::SimdAlu => OpCost {
                uops: 1,
                latency_cycles: 2,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 500, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::SimdFma => OpCost {
                uops: 1,
                latency_cycles: 4,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 500, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::Call => OpCost {
                uops: 2,
                latency_cycles: 3,
                ports: PortPressure { alu_milli: 250, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 500 },
                code_bytes: 4,
            },
            OpKind::Barrier => OpCost {
                uops: 2,
                latency_cycles: 16,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 3_000, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
        },
        MicroArch::X86_64Generic => match op {
            OpKind::IntAlu => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 250, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 3,
            },
            OpKind::IntBitwise => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 250, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 3,
            },
            OpKind::IntShift => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 500, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::Select => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 500, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::IntMul => OpCost {
                uops: 1,
                latency_cycles: 3,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 1_000, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::IntDiv => OpCost {
                uops: 4,
                latency_cycles: 16,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 8_000, mem_milli: 0, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 3,
            },
            OpKind::Load => OpCost {
                uops: 1,
                latency_cycles: 4,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 334, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::Store => OpCost {
                uops: 2,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 500, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::Branch => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 0, branch_milli: 500 },
                code_bytes: 2,
            },
            OpKind::FpAlu => OpCost {
                uops: 1,
                latency_cycles: 3,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 500, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::FpFma => OpCost {
                uops: 1,
                latency_cycles: 4,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 500, branch_milli: 0 },
                code_bytes: 5,
            },
            OpKind::FpDiv => OpCost {
                uops: 1,
                latency_cycles: 13,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 4_000, branch_milli: 0 },
                code_bytes: 4,
            },
            OpKind::SimdAlu => OpCost {
                uops: 1,
                latency_cycles: 1,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 334, branch_milli: 0 },
                code_bytes: 5,
            },
            OpKind::SimdFma => OpCost {
                uops: 1,
                latency_cycles: 4,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 0, fp_simd_milli: 500, branch_milli: 0 },
                code_bytes: 5,
            },
            OpKind::Call => OpCost {
                uops: 2,
                latency_cycles: 3,
                ports: PortPressure { alu_milli: 250, mul_div_milli: 0, mem_milli: 500, fp_simd_milli: 0, branch_milli: 500 },
                code_bytes: 5,
            },
            OpKind::Barrier => OpCost {
                uops: 2,
                latency_cycles: 20,
                ports: PortPressure { alu_milli: 0, mul_div_milli: 0, mem_milli: 4_000, fp_simd_milli: 0, branch_milli: 0 },
                code_bytes: 3,
            },
        },
    }
}

/// Deterministic static silicon cost summary for a kernel, basic block, or rewrite pattern.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SiliconCost {
    pub arch: MicroArch,
    pub inst_count: u32,
    pub uops: u32,
    pub critical_path_cycles: u32,
    pub throughput_milli_cycles: u32,
    pub code_bytes: u32,
    pub ports: PortPressure,
}

impl SiliconCost {
    /// Zero-instruction cost (e.g. a rewrite folding an expression to an existing register).
    pub const fn empty(arch: MicroArch) -> Self {
        Self {
            arch,
            inst_count: 0,
            uops: 0,
            critical_path_cycles: 0,
            throughput_milli_cycles: 0,
            code_bytes: 0,
            ports: PortPressure {
                alu_milli: 0,
                mul_div_milli: 0,
                mem_milli: 0,
                fp_simd_milli: 0,
                branch_milli: 0,
            },
        }
    }

    /// Computes exact static silicon cost for `ops` alongside an explicit `critical_path_ops`
    /// dependency chain.
    pub fn from_ops(arch: MicroArch, ops: &[OpKind], critical_path_ops: &[OpKind]) -> Self {
        let mut uops = 0u32;
        let mut code_bytes = 0u32;
        let mut ports = PortPressure::default();
        for &op in ops {
            let c = op_cost(arch, op);
            uops = uops.saturating_add(c.uops);
            code_bytes = code_bytes.saturating_add(c.code_bytes);
            ports = ports.saturating_add(c.ports);
        }
        let mut critical_path_cycles = 0u32;
        for &op in critical_path_ops {
            let c = op_cost(arch, op);
            critical_path_cycles = critical_path_cycles.saturating_add(c.latency_cycles);
        }
        let decode_floor = uops.saturating_mul(arch.decode_milli_cycles_per_uop());
        let port_floor = ports.max_port_milli();
        let throughput_milli_cycles = if decode_floor > port_floor { decode_floor } else { port_floor };
        let inst_count = match u32::try_from(ops.len()) {
            Ok(n) => n,
            Err(_) => u32::MAX,
        };
        Self {
            arch,
            inst_count,
            uops,
            critical_path_cycles,
            throughput_milli_cycles,
            code_bytes,
            ports,
        }
    }

    /// Computes static silicon cost assuming every operation in `ops` lies on a serial dependency
    /// chain (worst-case critical path).
    pub fn from_linear_ops(arch: MicroArch, ops: &[OpKind]) -> Self {
        Self::from_ops(arch, ops, ops)
    }

    /// Replaces the modeled instruction byte estimate with exact emitted machine-code bytes from
    /// the backend encoder.
    #[inline]
    pub const fn with_exact_code_bytes(mut self, code_bytes: u32) -> Self {
        self.code_bytes = code_bytes;
        self
    }

    /// Deterministic integer composite cost score (lower is better, 0.00% noise):
    /// `max(critical_path_cycles * 1000, throughput_milli_cycles) + uops * 250 + code_bytes * 25`.
    #[inline]
    pub fn composite_score(&self) -> u64 {
        let lat_milli = u64::from(self.critical_path_cycles).saturating_mul(1_000);
        let tput_milli = u64::from(self.throughput_milli_cycles);
        let exec_floor = if lat_milli > tput_milli { lat_milli } else { tput_milli };
        let uop_term = u64::from(self.uops).saturating_mul(250);
        let size_term = u64::from(self.code_bytes).saturating_mul(25);
        exec_floor.saturating_add(uop_term).saturating_add(size_term)
    }

    /// Computes `candidate - baseline` signed silicon cost deltas (negative = improvement).
    ///
    /// Refuses mixed-architecture comparisons with [`SiliconError::ArchMismatch`].
    pub fn diff(baseline: &SiliconCost, candidate: &SiliconCost) -> Result<SiliconDelta, SiliconError> {
        if baseline.arch != candidate.arch {
            return Err(SiliconError::ArchMismatch {
                baseline: baseline.arch,
                candidate: candidate.arch,
            });
        }
        Ok(SiliconDelta {
            arch: candidate.arch,
            inst_delta: i64::from(candidate.inst_count) - i64::from(baseline.inst_count),
            uops_delta: i64::from(candidate.uops) - i64::from(baseline.uops),
            critical_path_delta: i64::from(candidate.critical_path_cycles)
                - i64::from(baseline.critical_path_cycles),
            throughput_milli_delta: i64::from(candidate.throughput_milli_cycles)
                - i64::from(baseline.throughput_milli_cycles),
            code_bytes_delta: i64::from(candidate.code_bytes) - i64::from(baseline.code_bytes),
            composite_score_delta: signed_diff_u64(
                candidate.composite_score(),
                baseline.composite_score(),
            ),
        })
    }
}

/// Typed silicon-cost comparison failure.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SiliconError {
    /// Baseline and candidate costs were modeled for different microarchitectures.
    ArchMismatch { baseline: MicroArch, candidate: MicroArch },
}

/// Exact saturating signed difference `a - b` for `u64` values without `as` casts.
#[inline]
fn signed_diff_u64(a: u64, b: u64) -> i64 {
    if a >= b {
        match i64::try_from(a - b) {
            Ok(v) => v,
            Err(_) => i64::MAX,
        }
    } else {
        match i64::try_from(b - a) {
            Ok(v) => -v,
            Err(_) => i64::MIN,
        }
    }
}

/// Signed delta (`candidate - baseline`) between two deterministic [`SiliconCost`] measurements.
/// Negative deltas represent reductions (improvements).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SiliconDelta {
    pub arch: MicroArch,
    pub inst_delta: i64,
    pub uops_delta: i64,
    pub critical_path_delta: i64,
    pub throughput_milli_delta: i64,
    pub code_bytes_delta: i64,
    pub composite_score_delta: i64,
}

impl SiliconDelta {
    /// True when candidate does not regress composite silicon cost, critical path, or code bytes
    /// beyond `max_code_bytes_regression`.
    #[inline]
    pub const fn is_non_worse(&self, max_code_bytes_regression: i64) -> bool {
        self.composite_score_delta <= 0
            && self.critical_path_delta <= 0
            && self.code_bytes_delta <= max_code_bytes_regression
    }

    /// True when candidate strictly reduces composite silicon cost without regressing code size
    /// or critical path.
    #[inline]
    pub const fn is_strictly_better(&self) -> bool {
        self.composite_score_delta < 0
            && self.critical_path_delta <= 0
            && self.code_bytes_delta <= 0
    }
}

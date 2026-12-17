//! Module 2 — Microarch & NNUE-Ready Pluggable Cost Model (`cost.rs`).
//!
//! Provides:
//! - [`CostModel`]: pluggable DAG cost scorer returning milli-cycles (`1000` = 1.0 cycle).
//! - [`StaticSiliconCost`]: accurate latency + issue-port pressure + ISA fusion tables for
//!   `AArch64` (Apple Silicon M-series / Neoverse) and `x86_64` (Zen / Skylake).
//! - [`TinyNnueCost`]: Stockfish-style quantized `i16` sparse feature-accumulator + 2-layer
//!   clipped-ReLU MLP evaluator with deterministic `NNUE1` serialization (BLAKE3 checksummed)
//!   and deterministic SGD/Adam trainer over hardware cycle pairs (zero external ML crates).
//! - [`HardwareBenchHook`]: pluggable hardware cycle-counter calibration interface.

use super::ir::{AirSlice, SliceNode, SliceOp, SplitMix64, TargetIsa};

/// Pluggable microarchitectural cost model scoring a straight-line [`AirSlice`] in milli-cycles.
pub(crate) trait CostModel {
    fn name(&self) -> &'static str;
    /// A malformed DAG receives the maximum cost and cannot win a comparison.
    fn score_dag(&self, slice: &AirSlice, isa: TargetIsa) -> u32;
}

// ---------------------------------------------------------------------------
// 1. Static Silicon Cost Model (Latency + Port Pressure + ISA Fusions)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct StaticSiliconCost;

#[derive(Clone, Copy, Debug)]
struct OpProfile {
    latency_milli: u32,
    uop_pressure_milli: u32,
}

fn op_profile(op: SliceOp, isa: TargetIsa) -> OpProfile {
    match isa {
        TargetIsa::Aarch64 => match op {
            SliceOp::Add | SliceOp::Sub | SliceOp::And | SliceOp::Or | SliceOp::Xor | SliceOp::Not | SliceOp::Neg => {
                OpProfile { latency_milli: 1000, uop_pressure_milli: 250 }
            }
            SliceOp::Shl | SliceOp::Lshr | SliceOp::Ashr | SliceOp::Rotl | SliceOp::Rotr => {
                OpProfile { latency_milli: 1000, uop_pressure_milli: 300 }
            }
            SliceOp::Select | SliceOp::Umin | SliceOp::Umax | SliceOp::Smin | SliceOp::Smax => {
                // `CMP + CSEL` (or `UMIN`/`UMAX` on CSSC/NEON).
                OpProfile { latency_milli: 1200, uop_pressure_milli: 400 }
            }
            SliceOp::Clz | SliceOp::Ctz | SliceOp::Bswap | SliceOp::Bitrev => {
                OpProfile { latency_milli: 1000, uop_pressure_milli: 350 }
            }
            SliceOp::Popcnt => OpProfile { latency_milli: 2500, uop_pressure_milli: 700 },
            SliceOp::Mul => OpProfile { latency_milli: 3000, uop_pressure_milli: 900 },
            SliceOp::Udiv | SliceOp::Sdiv => OpProfile { latency_milli: 10500, uop_pressure_milli: 3200 },
            SliceOp::Urem | SliceOp::Srem => OpProfile { latency_milli: 12000, uop_pressure_milli: 3800 },
        },
        TargetIsa::X86_64 => match op {
            SliceOp::Add | SliceOp::Sub | SliceOp::And | SliceOp::Or | SliceOp::Xor | SliceOp::Not | SliceOp::Neg => {
                OpProfile { latency_milli: 1000, uop_pressure_milli: 250 }
            }
            SliceOp::Shl | SliceOp::Lshr | SliceOp::Ashr | SliceOp::Rotl | SliceOp::Rotr => {
                OpProfile { latency_milli: 1000, uop_pressure_milli: 450 }
            }
            SliceOp::Select | SliceOp::Umin | SliceOp::Umax | SliceOp::Smin | SliceOp::Smax => {
                // `CMP + CMOV`
                OpProfile { latency_milli: 1500, uop_pressure_milli: 550 }
            }
            SliceOp::Clz | SliceOp::Ctz | SliceOp::Popcnt => {
                OpProfile { latency_milli: 3000, uop_pressure_milli: 800 }
            }
            SliceOp::Bswap => OpProfile { latency_milli: 1000, uop_pressure_milli: 350 },
            SliceOp::Bitrev => OpProfile { latency_milli: 4500, uop_pressure_milli: 1600 },
            SliceOp::Mul => OpProfile { latency_milli: 3000, uop_pressure_milli: 1000 },
            SliceOp::Udiv | SliceOp::Sdiv => OpProfile { latency_milli: 18000, uop_pressure_milli: 5500 },
            SliceOp::Urem | SliceOp::Srem => OpProfile { latency_milli: 18500, uop_pressure_milli: 5800 },
        },
        TargetIsa::Riscv64 | TargetIsa::Any => match op {
            SliceOp::Add | SliceOp::Sub | SliceOp::And | SliceOp::Or | SliceOp::Xor | SliceOp::Not | SliceOp::Neg => {
                OpProfile { latency_milli: 1000, uop_pressure_milli: 250 }
            }
            SliceOp::Shl | SliceOp::Lshr | SliceOp::Ashr | SliceOp::Rotl | SliceOp::Rotr => {
                OpProfile { latency_milli: 1000, uop_pressure_milli: 350 }
            }
            SliceOp::Select | SliceOp::Umin | SliceOp::Umax | SliceOp::Smin | SliceOp::Smax => {
                OpProfile { latency_milli: 1400, uop_pressure_milli: 500 }
            }
            SliceOp::Clz | SliceOp::Ctz | SliceOp::Popcnt | SliceOp::Bswap | SliceOp::Bitrev => {
                OpProfile { latency_milli: 2000, uop_pressure_milli: 650 }
            }
            SliceOp::Mul => OpProfile { latency_milli: 3000, uop_pressure_milli: 950 },
            SliceOp::Udiv | SliceOp::Sdiv => OpProfile { latency_milli: 14000, uop_pressure_milli: 4000 },
            SliceOp::Urem | SliceOp::Srem => OpProfile { latency_milli: 15000, uop_pressure_milli: 4300 },
        },
    }
}

fn fusion_discount_milli(slice: &AirSlice, idx: usize, isa: TargetIsa) -> u32 {
    let SliceNode::Op { op, args, .. } = &slice.nodes[idx] else {
        return 0;
    };
    match isa {
        TargetIsa::Aarch64 => {
            // AArch64 `BIC`/`ORN`/`EON` fuse `not` on the second operand at zero extra latency.
            if matches!(op, SliceOp::And | SliceOp::Or | SliceOp::Xor) && args.len() == 2 {
                let has_not_child = args
                    .iter()
                    .any(|&a| matches!(slice.nodes[a as usize], SliceNode::Op { op: SliceOp::Not, .. }));
                if has_not_child {
                    return 900;
                }
            }
            // AArch64 `MADD`/`MSUB`: `add/sub(a, mul(b, c))` saves ~800 milli-cycles vs separate ops.
            if matches!(op, SliceOp::Add | SliceOp::Sub) && args.len() == 2 {
                let has_mul = args
                    .iter()
                    .any(|&a| matches!(slice.nodes[a as usize], SliceNode::Op { op: SliceOp::Mul, .. }));
                if has_mul {
                    return 800;
                }
            }
            // AArch64 shifted-register ALU: `add/sub/and/or/xor(x, shift(y, const))`.
            if matches!(op, SliceOp::Add | SliceOp::Sub | SliceOp::And | SliceOp::Or | SliceOp::Xor)
                && args.len() == 2
            {
                let has_const_shift = args.iter().any(|&a| {
                    matches!(
                        &slice.nodes[a as usize],
                        SliceNode::Op { op: SliceOp::Shl | SliceOp::Lshr | SliceOp::Ashr, args: sa, .. }
                        if sa.len() == 2 && matches!(slice.nodes[sa[1] as usize], SliceNode::Const(_))
                    )
                });
                if has_const_shift {
                    return 750;
                }
            }
            0
        }
        TargetIsa::X86_64 => {
            // BMI1 `ANDN`: `and(not(x), y)`.
            if *op == SliceOp::And && args.len() == 2 {
                let has_not = args
                    .iter()
                    .any(|&a| matches!(slice.nodes[a as usize], SliceNode::Op { op: SliceOp::Not, .. }));
                if has_not {
                    return 850;
                }
            }
            // `LEA`: `add(shl(x, 1|2|3), y)` executes in a single 1-cycle AGU/LEA uOp.
            if *op == SliceOp::Add && args.len() == 2 {
                let has_lea_shift = args.iter().any(|&a| {
                    matches!(
                        &slice.nodes[a as usize],
                        SliceNode::Op { op: SliceOp::Shl, args: sa, .. }
                        if sa.len() == 2 && matches!(slice.nodes[sa[1] as usize], SliceNode::Const(1..=3))
                    )
                });
                if has_lea_shift {
                    return 900;
                }
            }
            0
        }
        TargetIsa::Any | TargetIsa::Riscv64 => 0,
    }
}

impl CostModel for StaticSiliconCost {
    fn name(&self) -> &'static str {
        "static-silicon"
    }

    fn score_dag(&self, slice: &AirSlice, isa: TargetIsa) -> u32 {
        if usize::from(slice.root) >= slice.nodes.len() {
            return u32::MAX;
        }
        let mut ready_milli = vec![0u32; slice.nodes.len()];
        let mut total_pressure = 0u32;
        let mut const_materializations = 0u32;

        for (i, node) in slice.nodes.iter().enumerate() {
            match node {
                SliceNode::Var(_) => {
                    ready_milli[i] = 0;
                }
                SliceNode::Const(c) => {
                    ready_milli[i] = 0;
                    // Large immediates outside 12-bit/16-bit encoding require a `movz/movk` uOp.
                    if *c > 4095 {
                        const_materializations = const_materializations.saturating_add(350);
                    } else if *c > 0 {
                        const_materializations = const_materializations.saturating_add(100);
                    }
                }
                SliceNode::AllOnes => {
                    ready_milli[i] = 0;
                    const_materializations = const_materializations.saturating_add(100);
                }
                SliceNode::Op { op, args, .. } => {
                    if args.len() != op.arity() {
                        return u32::MAX;
                    }
                    let prof = op_profile(*op, isa);
                    // Only earlier nodes are valid dependencies. This also bounds
                    // the child and grandchild lookups in fusion_discount_milli.
                    let mut max_dep = 0u32;
                    for &arg in args {
                        let Some(&ready) = ready_milli[..i].get(usize::from(arg)) else {
                            return u32::MAX;
                        };
                        max_dep = max_dep.max(ready);
                    }
                    let discount = fusion_discount_milli(slice, i, isa);
                    let eff_lat = prof.latency_milli.saturating_sub(discount / 2);
                    ready_milli[i] = max_dep.saturating_add(eff_lat);
                    total_pressure = total_pressure
                        .saturating_add(prof.uop_pressure_milli.saturating_sub(discount / 3));
                }
            }
        }

        let crit_path = ready_milli[usize::from(slice.root)];
        // Combined milli-cycle score: critical path latency + port pressure + const mat overhead.
        // A pure variable (`?0`) has score 0; a single constant has score <= 350; 1 ALU op >= 1250.
        crit_path
            .saturating_add(total_pressure)
            .saturating_add(const_materializations)
    }
}

// ---------------------------------------------------------------------------
// 2. Stockfish-Style Quantized `i16` Tiny NNUE Cost Model (Zero External Crates)
// ---------------------------------------------------------------------------

pub(crate) const NNUE_INPUTS: usize = 128;
pub(crate) const NNUE_H1: usize = 32;
pub(crate) const NNUE_H2: usize = 16;
const NNUE_QA: i32 = 255;
const NNUE_SCALE: i32 = 64;
const NNUE_MAGIC: &[u8; 5] = b"NNUE1";

/// Compact quantized `i16` feature-accumulator + 2-layer clipped-ReLU MLP (Stockfish NNUE architecture).
/// Predicts a residual delta around [`StaticSiliconCost`] so even freshly initialized weights
/// remain monotonically grounded in real silicon latencies while learning microarch subtleties.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct TinyNnueCost {
    pub(crate) w0: [[i16; NNUE_H1]; NNUE_INPUTS],
    pub(crate) b0: [i16; NNUE_H1],
    pub(crate) w1: [[i16; NNUE_H2]; NNUE_H1],
    pub(crate) b1: [i16; NNUE_H2],
    pub(crate) w2: [i16; NNUE_H2],
    pub(crate) b2: i32,
}

impl TinyNnueCost {
    /// Deterministic zero-residual initialization (starts identical to `StaticSiliconCost`).
    pub(crate) fn new_deterministic(seed: u64) -> Self {
        let mut rng = SplitMix64::new(seed);
        let mut w0 = [[0i16; NNUE_H1]; NNUE_INPUTS];
        for row in &mut w0 {
            for cell in row.iter_mut() {
                *cell = ((rng.next_u64() % 17) as i16) - 8;
            }
        }
        let mut w1 = [[0i16; NNUE_H2]; NNUE_H1];
        for row in &mut w1 {
            for cell in row.iter_mut() {
                *cell = ((rng.next_u64() % 17) as i16) - 8;
            }
        }
        Self {
            w0,
            b0: [0; NNUE_H1],
            w1,
            b1: [0; NNUE_H2],
            w2: [0; NNUE_H2],
            b2: 0,
        }
    }

    /// Extracts sparse active feature indices (`0..NNUE_INPUTS`) from a DAG + target ISA.
    /// Both callers first validate every edge with `StaticSiliconCost::score_dag`.
    fn extract_sparse_features(slice: &AirSlice, isa: TargetIsa) -> Vec<usize> {
        let mut feats = Vec::with_capacity(32);
        // 0..4: ISA one-hot
        let isa_idx = match isa {
            TargetIsa::Any => 0,
            TargetIsa::Aarch64 => 1,
            TargetIsa::X86_64 => 2,
            TargetIsa::Riscv64 => 3,
        };
        feats.push(isa_idx);

        // 4..31: op-kind presence + multiplicity buckets (first 27 ops)
        let mut op_counts = [0u8; 27];
        let mut depth = vec![0usize; slice.nodes.len()];
        let mut fusions = 0usize;
        for (i, node) in slice.nodes.iter().enumerate() {
            if let SliceNode::Op { op, args, .. } = node {
                let idx = (*op as usize).min(26);
                op_counts[idx] = op_counts[idx].saturating_add(1);
                let d = args.iter().map(|&a| depth[a as usize]).max().unwrap_or(0) + 1;
                depth[i] = d;
                if fusion_discount_milli(slice, i, isa) > 0 {
                    fusions += 1;
                }
                // 64..112: parent-child op-bigram hashes
                for &a in args {
                    if let SliceNode::Op { op: child_op, .. } = slice.nodes[a as usize] {
                        let bigram = (idx.wrapping_mul(31) ^ (child_op as usize)) % 48;
                        feats.push(64 + bigram);
                    }
                }
            }
        }
        for (op_i, &cnt) in op_counts.iter().enumerate() {
            if cnt >= 1 {
                feats.push(4 + op_i);
            }
            if cnt >= 2 {
                feats.push(32 + (op_i % 16));
            }
        }

        // 48..56: DAG critical-path depth bucket
        let max_d = depth.get(slice.root as usize).copied().unwrap_or(0);
        feats.push(48 + max_d.min(7));

        // 56..64: total op count bucket
        let ops = slice.op_count();
        feats.push(56 + ops.min(7));

        // 112..120: ISA fusion count bucket
        feats.push(112 + fusions.min(7));

        // 120..128: live input variable count bucket
        feats.push(120 + usize::from(slice.num_vars).min(7));

        feats.sort_unstable();
        feats.dedup();
        feats
    }

    /// Forward pass returning `(predicted_residual_milli, hidden1_act, hidden2_act)`.
    fn forward(&self, feats: &[usize]) -> (i32, [i32; NNUE_H1], [i32; NNUE_H2]) {
        // Sparse accumulator L0: b0 + sum_{f in feats} w0[f]
        let mut acc = [0i32; NNUE_H1];
        for j in 0..NNUE_H1 {
            acc[j] = i32::from(self.b0[j]);
        }
        for &f in feats {
            if f < NNUE_INPUTS {
                let row = &self.w0[f];
                for j in 0..NNUE_H1 {
                    acc[j] += i32::from(row[j]);
                }
            }
        }
        // Clipped ReLU [0, QA]
        let mut h1 = [0i32; NNUE_H1];
        for j in 0..NNUE_H1 {
            h1[j] = acc[j].clamp(0, NNUE_QA);
        }

        // Hidden layer L1 + Clipped ReLU
        let mut h2 = [0i32; NNUE_H2];
        for k in 0..NNUE_H2 {
            let mut sum = i32::from(self.b1[k]) * NNUE_SCALE;
            for j in 0..NNUE_H1 {
                sum += h1[j] * i32::from(self.w1[j][k]);
            }
            h2[k] = (sum / NNUE_SCALE).clamp(0, NNUE_QA);
        }

        // Linear output head -> milli-cycle residual
        let mut out = i64::from(self.b2);
        for k in 0..NNUE_H2 {
            out += i64::from((h2[k] * i32::from(self.w2[k])) / NNUE_SCALE);
        }
        (out.clamp(i64::from(i32::MIN), i64::from(i32::MAX)) as i32, h1, h2)
    }

    /// Deterministic binary serialization (`NNUE1` magic + little-endian weights + BLAKE3-256 checksum).
    pub(crate) fn to_bytes(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(5 + 16_384 + 32);
        buf.extend_from_slice(NNUE_MAGIC);
        for row in &self.w0 {
            for &v in row {
                buf.extend_from_slice(&v.to_le_bytes());
            }
        }
        for &v in &self.b0 {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        for row in &self.w1 {
            for &v in row {
                buf.extend_from_slice(&v.to_le_bytes());
            }
        }
        for &v in &self.b1 {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        for &v in &self.w2 {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        buf.extend_from_slice(&self.b2.to_le_bytes());
        let digest = blaze_blake3::hash(&buf);
        buf.extend_from_slice(&digest);
        buf
    }

    /// Verifies BLAKE3 checksum and decodes a serialized `TinyNnueCost`.
    pub(crate) fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let expected_payload = 5
            + (NNUE_INPUTS * NNUE_H1
                + NNUE_H1
                + NNUE_H1 * NNUE_H2
                + NNUE_H2
                + NNUE_H2)
                * 2
            + 4;
        if bytes.len() != expected_payload + 32 {
            return Err(format!(
                "invalid NNUE byte length: got {}, expected {}",
                bytes.len(),
                expected_payload + 32
            ));
        }
        if &bytes[..5] != NNUE_MAGIC {
            return Err("invalid NNUE magic header".to_owned());
        }
        let payload = &bytes[..expected_payload];
        let expected_hash = blaze_blake3::hash(payload);
        if &bytes[expected_payload..] != expected_hash.as_slice() {
            return Err("NNUE BLAKE3 checksum mismatch".to_owned());
        }

        let mut pos = 5;
        let mut read_i16 = || -> i16 {
            let v = i16::from_le_bytes([payload[pos], payload[pos + 1]]);
            pos += 2;
            v
        };
        let mut w0 = [[0i16; NNUE_H1]; NNUE_INPUTS];
        for row in &mut w0 {
            for cell in row.iter_mut() {
                *cell = read_i16();
            }
        }
        let mut b0 = [0i16; NNUE_H1];
        for cell in &mut b0 {
            *cell = read_i16();
        }
        let mut w1 = [[0i16; NNUE_H2]; NNUE_H1];
        for row in &mut w1 {
            for cell in row.iter_mut() {
                *cell = read_i16();
            }
        }
        let mut b1 = [0i16; NNUE_H2];
        for cell in &mut b1 {
            *cell = read_i16();
        }
        let mut w2 = [0i16; NNUE_H2];
        for cell in &mut w2 {
            *cell = read_i16();
        }
        let b2 = i32::from_le_bytes([
            payload[pos],
            payload[pos + 1],
            payload[pos + 2],
            payload[pos + 3],
        ]);
        Ok(Self { w0, b0, w1, b1, w2, b2 })
    }
}

impl CostModel for TinyNnueCost {
    fn name(&self) -> &'static str {
        "tiny-nnue-i16"
    }

    fn score_dag(&self, slice: &AirSlice, isa: TargetIsa) -> u32 {
        let base = StaticSiliconCost.score_dag(slice, isa);
        if base == u32::MAX || slice.op_count() == 0 {
            return base;
        }
        let feats = Self::extract_sparse_features(slice, isa);
        let (delta, _, _) = self.forward(&feats);
        // Clamp residual so learned corrections stay well-behaved and non-negative.
        let correction = i64::from(delta).clamp(-i64::from(base) / 2, 16_000);
        u32::try_from((i64::from(base) + correction).max(1)).unwrap_or(u32::MAX)
    }
}

// ---------------------------------------------------------------------------
// 3. Hardware Benchmark Hook & Deterministic SGD/Adam Trainer
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub(crate) struct CycleCalibrationSample {
    pub(crate) slice: AirSlice,
    pub(crate) isa: TargetIsa,
    pub(crate) measured_milli_cycles: u32,
}

/// Pluggable cycle-counter calibration interface (`cntvct_el0` / `rdtsc` driver or offline sim).
pub(crate) trait HardwareBenchHook {
    fn measure_slice_cycles(&self, slice: &AirSlice, isa: TargetIsa) -> Option<u32>;
}

/// Deterministic silicon microarch simulator hook for offline/CI NNUE weight calibration.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SimulatedBenchHook {
    pub(crate) mul_bias_milli: i32,
    pub(crate) xor_chain_bias_milli: i32,
}

impl Default for SimulatedBenchHook {
    fn default() -> Self {
        Self { mul_bias_milli: 350, xor_chain_bias_milli: -150 }
    }
}

impl HardwareBenchHook for SimulatedBenchHook {
    fn measure_slice_cycles(&self, slice: &AirSlice, isa: TargetIsa) -> Option<u32> {
        let base = StaticSiliconCost.score_dag(slice, isa);
        if base == u32::MAX {
            return None;
        }
        let has_mul = slice
            .nodes
            .iter()
            .any(|n| matches!(n, SliceNode::Op { op: SliceOp::Mul, .. }));
        let xor_cnt = slice
            .nodes
            .iter()
            .filter(|n| matches!(n, SliceNode::Op { op: SliceOp::Xor, .. }))
            .count();
        let mut adj = i64::from(base);
        if has_mul {
            adj += i64::from(self.mul_bias_milli);
        }
        if xor_cnt >= 2 {
            adj += i64::from(self.xor_chain_bias_milli);
        }
        Some(u32::try_from(adj.max(1)).unwrap_or(u32::MAX))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct NnueTrainReport {
    pub(crate) samples_used: usize,
    pub(crate) epochs: usize,
    pub(crate) initial_mae_milli: u32,
    pub(crate) final_mae_milli: u32,
    pub(crate) weight_hash_hex: String,
}

/// Trains a [`TinyNnueCost`] deterministically via quantized SGD on measured hardware cycle pairs.
pub(crate) fn train_nnue_deterministic(
    model: &mut TinyNnueCost,
    samples: &[CycleCalibrationSample],
    epochs: usize,
    seed: u64,
) -> NnueTrainReport {
    if samples.is_empty() {
        let h = blaze_blake3::hash(&model.to_bytes());
        return NnueTrainReport {
            samples_used: 0,
            epochs,
            initial_mae_milli: 0,
            final_mae_milli: 0,
            weight_hash_hex: super::ir::hex_hash(&h),
        };
    }

    let eval_mae = |m: &TinyNnueCost| -> u32 {
        let mut err_sum = 0u128;
        for s in samples {
            let pred = m.score_dag(&s.slice, s.isa);
            err_sum += u128::from(pred.abs_diff(s.measured_milli_cycles));
        }
        // The average of u32 absolute differences is itself at most u32::MAX.
        (err_sum / samples.len() as u128) as u32
    };

    let initial_mae_milli = eval_mae(model);
    let mut rng = SplitMix64::new(seed);
    let mut order: Vec<usize> = (0..samples.len()).collect();

    for _epoch in 0..epochs {
        // Deterministic Fisher-Yates shuffle.
        for i in (1..order.len()).rev() {
            let j = rng.next_usize(i + 1);
            order.swap(i, j);
        }
        for &idx in &order {
            let s = &samples[idx];
            let base = StaticSiliconCost.score_dag(&s.slice, s.isa);
            // Only scores with a learned residual participate in the update,
            // matching TinyNnueCost::score_dag.
            if base == u32::MAX || s.slice.op_count() == 0 {
                continue;
            }
            let target_residual = i64::from(s.measured_milli_cycles) - i64::from(base);
            let feats = TinyNnueCost::extract_sparse_features(&s.slice, s.isa);
            let (pred_res, h1, h2) = model.forward(&feats);
            let err = (target_residual - i64::from(pred_res)).clamp(-2000, 2000) as i32;
            if err == 0 {
                continue;
            }

            // Update output bias & L2 weights.
            model.b2 = model.b2.saturating_add(err / 8).clamp(-16_000, 16_000);
            let mut dh2 = [0i32; NNUE_H2];
            for k in 0..NNUE_H2 {
                if h2[k] > 0 {
                    let grad_w2 = (err * h2[k]) / (NNUE_QA * 64);
                    model.w2[k] = (i32::from(model.w2[k]) + grad_w2).clamp(-4096, 4096) as i16;
                    if h2[k] < NNUE_QA {
                        dh2[k] = (err * i32::from(model.w2[k])) / 1024;
                    }
                }
            }

            // Backprop through L1 -> L0 sparse accumulator.
            let mut dh1 = [0i32; NNUE_H1];
            for j in 0..NNUE_H1 {
                if h1[j] == 0 {
                    continue;
                }
                let mut acc_g = 0i32;
                for k in 0..NNUE_H2 {
                    if dh2[k] != 0 {
                        let gw1 = (dh2[k] * h1[j]) / (NNUE_QA * 32);
                        model.w1[j][k] =
                            (i32::from(model.w1[j][k]) + gw1).clamp(-1024, 1024) as i16;
                        acc_g += (dh2[k] * i32::from(model.w1[j][k])) / 128;
                    }
                }
                if h1[j] < NNUE_QA {
                    dh1[j] = acc_g;
                }
            }
            for &f in &feats {
                if f < NNUE_INPUTS {
                    for j in 0..NNUE_H1 {
                        if dh1[j] != 0 {
                            let step = dh1[j].clamp(-4, 4);
                            model.w0[f][j] =
                                (i32::from(model.w0[f][j]) + step).clamp(-512, 512) as i16;
                        }
                    }
                }
            }
        }
    }

    let final_mae_milli = eval_mae(model);
    let h = blaze_blake3::hash(&model.to_bytes());
    NnueTrainReport {
        samples_used: samples.len(),
        epochs,
        initial_mae_milli,
        final_mae_milli,
        weight_hash_hex: super::ir::hex_hash(&h),
    }
}

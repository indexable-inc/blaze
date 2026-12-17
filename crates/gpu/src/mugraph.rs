//! Tensor graph rewrites and finite-field equivalence checks.
#![forbid(unsafe_code)]

use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard, replace_linear};

use crate::layout::{CuteLayout, Swizzle};
use crate::schedule::{Schedule, TargetModel};

pub const MERSENNE_P: u64 = (1u64 << 61) - 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub u32);

impl NodeId {
    fn from_index(index: usize) -> Result<Self, MuGraphError> {
        let Ok(raw) = u32::try_from(index) else { return Err(MuGraphError::TooManyNodes) };
        Ok(Self(raw))
    }

    fn index(self) -> usize {
        crate::usize_from_u32(self.0)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TensorShape {
    pub rows: u32,
    pub cols: u32,
}

impl TensorShape {
    pub const fn elems(self) -> u64 {
        crate::u64_from_u32(self.rows) * crate::u64_from_u32(self.cols)
    }

    pub const fn is_valid(self) -> bool {
        self.rows != 0 && self.cols != 0 && self.rows.checked_mul(self.cols).is_some()
    }

    pub const fn transposed(self) -> Self {
        Self { rows: self.cols, cols: self.rows }
    }

    fn extent(self, axis: u8) -> Result<u32, MuGraphError> {
        match axis {
            0 => Ok(self.rows),
            1 => Ok(self.cols),
            _ => Err(MuGraphError::InvalidAxis),
        }
    }

    fn layout(self) -> CuteLayout {
        CuteLayout::row_major(self.rows, self.cols)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemLevel {
    Global,
    Shared,
    Register,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ElemOp {
    Add,
    Mul,
    Scale { numer: i32, denom: u32 },
    Bias,
    Silu,
    Exp,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReduceKind {
    Sum,
    Max,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MuOp {
    Input { slot: u16, shape: TensorShape },
    MatMul { lhs: NodeId, rhs: NodeId },
    ElemWise { op: ElemOp, lhs: NodeId, rhs: Option<NodeId> },
    Reduce { kind: ReduceKind, src: NodeId, axis: u8 },
    SoftMax { src: NodeId },
    OnlineSoftMaxMatMul { qk: NodeId, v: NodeId, tile_k: u32 },
    Transpose { src: NodeId },
    TileSplit { src: NodeId, axis: u8, tile_size: u32 },
    TileMerge { src: NodeId, axis: u8 },
}

impl MuOp {
    fn map(self, mut f: impl FnMut(NodeId) -> NodeId) -> Self {
        match self {
            Self::Input { .. } => self,
            Self::MatMul { lhs, rhs } => Self::MatMul { lhs: f(lhs), rhs: f(rhs) },
            Self::ElemWise { op, lhs, rhs } => Self::ElemWise { op, lhs: f(lhs), rhs: rhs.map(f) },
            Self::Reduce { kind, src, axis } => Self::Reduce { kind, src: f(src), axis },
            Self::SoftMax { src } => Self::SoftMax { src: f(src) },
            Self::OnlineSoftMaxMatMul { qk, v, tile_k } => {
                Self::OnlineSoftMaxMatMul { qk: f(qk), v: f(v), tile_k }
            }
            Self::Transpose { src } => Self::Transpose { src: f(src) },
            Self::TileSplit { src, axis, tile_size } => Self::TileSplit { src: f(src), axis, tile_size },
            Self::TileMerge { src, axis } => Self::TileMerge { src: f(src), axis },
        }
    }

    fn operands(self) -> impl Iterator<Item = NodeId> {
        let ids = match self {
            Self::Input { .. } => [None, None],
            Self::MatMul { lhs, rhs } | Self::OnlineSoftMaxMatMul { qk: lhs, v: rhs, .. } => {
                [Some(lhs), Some(rhs)]
            }
            Self::ElemWise { lhs, rhs, .. } => [Some(lhs), rhs],
            Self::Reduce { src, .. } | Self::SoftMax { src } | Self::Transpose { src }
            | Self::TileSplit { src, .. } | Self::TileMerge { src, .. } => [Some(src), None],
        };
        ids.into_iter().flatten()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MuGraphError {
    InvalidOperand(NodeId),
    InvalidAxis,
    InvalidArity,
    InvalidScale,
    InvalidTile,
    InvalidLayout,
    DuplicateInput(u16),
    ShapeMismatch,
    TooManyNodes,
    Allocation,
    SingularNormalization { trial: u8 },
    Inequivalent { trial: u8, elem_index: usize },
}

impl core::fmt::Display for MuGraphError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::InvalidOperand(id) => write!(f, "invalid operand node {}", id.0),
            Self::InvalidAxis => f.write_str("invalid tensor axis"),
            Self::InvalidArity => f.write_str("invalid elementwise operand count"),
            Self::InvalidScale => f.write_str("scale denominator must be nonzero"),
            Self::InvalidTile => f.write_str("invalid tensor tile size"),
            Self::InvalidLayout => f.write_str("invalid tensor layout"),
            Self::DuplicateInput(slot) => write!(f, "duplicate tensor input slot {slot}"),
            Self::ShapeMismatch => f.write_str("incompatible tensor shapes or domains"),
            Self::TooManyNodes => f.write_str("tensor graph exceeds the node limit"),
            Self::Allocation => f.write_str("could not allocate tensor graph storage"),
            Self::SingularNormalization { trial } => {
                write!(f, "singular softmax normalization in trial {trial}")
            }
            Self::Inequivalent { trial, elem_index } => {
                write!(f, "tensor outputs differ at element {elem_index} in trial {trial}")
            }
        }
    }
}

impl core::error::Error for MuGraphError {}

/// Logical shapes and physical tile layouts are separate. A layout can cover a tile
/// of a larger tensor, and evaluators always index the logical tensor. The private columns
/// grow together only after infer validates every operand against the existing prefix.
/// Consequently every stored edge indexes an earlier row in all five columns.
pub struct MuGraph {
    ops: Vec<MuOp>,
    shapes: Vec<TensorShape>,
    levels: Vec<MemLevel>,
    layouts: Vec<CuteLayout>,
    degrees: Vec<u32>,
    output: Option<NodeId>,
}

impl Default for MuGraph {
    fn default() -> Self {
        Self::new()
    }
}

impl core::fmt::Debug for MuGraph {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("MuGraph")
            .field("ops", &self.ops.as_slice())
            .field("shapes", &self.shapes.as_slice())
            .field("levels", &self.levels.as_slice())
            .field("layouts", &self.layouts.as_slice())
            .field("output", &self.output)
            .finish()
    }
}

impl MuGraph {
    pub const fn new() -> Self {
        Self {
            ops: Vec::new(),
            shapes: Vec::new(),
            levels: Vec::new(),
            layouts: Vec::new(),
            degrees: Vec::new(),
            output: None,
        }
    }

    pub fn ops(&self) -> &[MuOp] {
        self.ops.as_slice()
    }

    fn op(&self, id: NodeId) -> Result<MuOp, MuGraphError> {
        self.ops.get(id.index()).copied().ok_or(MuGraphError::InvalidOperand(id))
    }

    pub fn shape(&self, id: NodeId) -> Option<TensorShape> {
        self.shapes.get(id.index()).copied()
    }

    pub fn level(&self, id: NodeId) -> Option<MemLevel> {
        self.levels.get(id.index()).copied()
    }

    pub fn layout(&self, id: NodeId) -> Option<CuteLayout> {
        self.layouts.get(id.index()).copied()
    }

    pub const fn output(&self) -> Option<NodeId> {
        self.output
    }

    fn reserve(&mut self, additional: usize) -> Result<(), MuGraphError> using alloc: Alloc<'_> {
        let Ok(()) = self.ops.try_reserve(additional)
            .and_then(|()| self.shapes.try_reserve(additional))
            .and_then(|()| self.levels.try_reserve(additional))
            .and_then(|()| self.layouts.try_reserve(additional))
            .and_then(|()| self.degrees.try_reserve(additional))
        else {
            return Err(MuGraphError::Allocation);
        };
        Ok(())
    }

    fn infer(&self, op: MuOp) -> Result<TensorShape, MuGraphError> {
        let shape = |id| self.shape(id).ok_or(MuGraphError::InvalidOperand(id));
        let result = match op {
            MuOp::Input { slot, shape } => {
                if self.inputs().any(|(other, _)| slot == other) {
                    return Err(MuGraphError::DuplicateInput(slot));
                }
                shape
            }
            MuOp::MatMul { lhs, rhs } | MuOp::OnlineSoftMaxMatMul { qk: lhs, v: rhs, .. } => {
                if matches!(op, MuOp::OnlineSoftMaxMatMul { tile_k: 0, .. }) {
                    return Err(MuGraphError::InvalidTile);
                }
                let (left, right) = (shape(lhs)?, shape(rhs)?);
                if left.cols != right.rows {
                    return Err(MuGraphError::ShapeMismatch);
                }
                TensorShape { rows: left.rows, cols: right.cols }
            }
            MuOp::ElemWise { op, lhs, rhs } => {
                let left = shape(lhs)?;
                match (op, rhs) {
                    (ElemOp::Scale { denom: 0, .. }, None) => return Err(MuGraphError::InvalidScale),
                    (ElemOp::Scale { .. } | ElemOp::Silu | ElemOp::Exp, None) => {}
                    (ElemOp::Add | ElemOp::Bias | ElemOp::Mul, Some(rhs)) => {
                        let right = shape(rhs)?;
                        let row_bias = right.rows == 1 && right.cols == left.cols;
                        let valid = match op {
                            ElemOp::Add => left == right || row_bias,
                            ElemOp::Bias => row_bias,
                            ElemOp::Mul | ElemOp::Scale { .. } | ElemOp::Silu | ElemOp::Exp => {
                                left == right
                            }
                        };
                        if !valid {
                            return Err(MuGraphError::ShapeMismatch);
                        }
                    }
                    (ElemOp::Add | ElemOp::Bias | ElemOp::Mul, None)
                    | (ElemOp::Scale { .. } | ElemOp::Silu | ElemOp::Exp, Some(_)) => {
                        return Err(MuGraphError::InvalidArity);
                    }
                }
                left
            }
            MuOp::Reduce { src, axis, .. } => {
                let mut out = shape(src)?;
                match axis {
                    0 => out.rows = 1,
                    1 => out.cols = 1,
                    _ => return Err(MuGraphError::InvalidAxis),
                }
                out
            }
            MuOp::SoftMax { src } => shape(src)?,
            MuOp::Transpose { src } => shape(src)?.transposed(),
            MuOp::TileSplit { src, axis, tile_size } => {
                let out = shape(src)?;
                if tile_size == 0 || tile_size > out.extent(axis)? {
                    return Err(MuGraphError::InvalidTile);
                }
                out
            }
            MuOp::TileMerge { src, axis } => {
                let out = shape(src)?;
                out.extent(axis)?;
                out
            }
        };
        if !result.is_valid() {
            return Err(MuGraphError::ShapeMismatch);
        }
        Ok(result)
    }

    pub fn push_node(
        &mut self,
        op: MuOp,
        level: MemLevel,
        layout: CuteLayout,
    ) -> Result<NodeId, MuGraphError> using alloc: Alloc<'_> {
        let id = NodeId::from_index(self.ops.len())?;
        let shape = self.infer(op)?;
        if layout.size() == 0 || layout.span_elems() == 0 {
            return Err(MuGraphError::InvalidLayout);
        }
        let degree = self.node_degree(op);
        self.reserve(1)?;
        self.ops.push(op);
        self.shapes.push(shape);
        self.levels.push(level);
        self.layouts.push(layout);
        self.degrees.push(degree);
        Ok(id)
    }

    pub fn set_output(&mut self, id: NodeId) -> Result<(), MuGraphError> {
        self.shape(id).ok_or(MuGraphError::InvalidOperand(id))?;
        self.output = Some(id);
        Ok(())
    }

    pub fn clone_in(&self) -> Result<Self, MuGraphError> using alloc: Alloc<'_> {
        let mut copy = LinearGuard::new(Self::new(), |graph: Self| graph.drop_with(alloc));
        let Ok(()) = copy.ops.try_extend_from_slice(self.ops.as_slice())
            .and_then(|()| copy.shapes.try_extend_from_slice(self.shapes.as_slice()))
            .and_then(|()| copy.levels.try_extend_from_slice(self.levels.as_slice()))
            .and_then(|()| copy.layouts.try_extend_from_slice(self.layouts.as_slice()))
            .and_then(|()| copy.degrees.try_extend_from_slice(self.degrees.as_slice()))
        else {
            return Err(MuGraphError::Allocation);
        };
        copy.output = self.output;
        Ok(LinearGuard::dismiss(copy))
    }

    fn inputs(&self) -> impl Iterator<Item = (u16, TensorShape)> + '_ {
        self.ops().iter().filter_map(|&op| match op {
            MuOp::Input { slot, shape } => Some((slot, shape)),
            MuOp::MatMul { .. }
            | MuOp::ElemWise { .. }
            | MuOp::Reduce { .. }
            | MuOp::SoftMax { .. }
            | MuOp::OnlineSoftMaxMatMul { .. }
            | MuOp::Transpose { .. }
            | MuOp::TileSplit { .. }
            | MuOp::TileMerge { .. } => None,
        })
    }

    fn global_write(&self, i: usize) -> bool {
        self.levels.get(i) == Some(&MemLevel::Global)
            && (self.output.map(NodeId::index) == Some(i)
                || !matches!(self.ops.get(i), Some(MuOp::Input { .. })))
    }

    pub fn global_mem_roundtrips(&self) -> u32 {
        u32::try_from((0..self.ops.len()).filter(|&i| self.global_write(i)).count()).unwrap_or(u32::MAX)
    }

    pub fn estimated_cost(&self, target: &TargetModel) -> u64 {
        self.estimated_cost_for(target, 4)
    }

    fn estimated_cost_for(&self, target: &TargetModel, elem_bytes: u32) -> u64 {
        let mut cost = 0u64;
        let mut shared_bytes = 0u64;
        for (i, &op) in self.ops().iter().enumerate() {
            let (Some(&shape), Some(&level), Some(layout)) =
                (self.shapes.get(i), self.levels.get(i), self.layouts.get(i))
            else {
                return u64::MAX;
            };
            let placement = match level {
                MemLevel::Global if self.global_write(i) => shape.elems().saturating_mul(128),
                MemLevel::Shared => {
                    let bytes = u64::try_from(layout.span_elems()).unwrap_or(u64::MAX)
                        .saturating_mul(u64::from(elem_bytes));
                    shared_bytes = shared_bytes.saturating_add(bytes);
                    shape.elems().saturating_mul(2)
                }
                MemLevel::Global | MemLevel::Register => 0,
            };
            let work = match op {
                MuOp::MatMul { lhs, .. } | MuOp::OnlineSoftMaxMatMul { qk: lhs, .. } => {
                    let Some(left) = self.shape(lhs) else { return u64::MAX };
                    let k = left.cols;
                    let padded = |n: u32, tile: u32| {
                        let tile = tile.max(1);
                        u64::from(crate::ceil_div(n, tile)) * u64::from(tile)
                    };
                    padded(shape.rows, target.matrix_tile_m)
                        .saturating_mul(padded(shape.cols, target.matrix_tile_n))
                        .saturating_mul(padded(k, target.matrix_tile_k))
                }
                MuOp::Input { .. } | MuOp::TileSplit { .. } | MuOp::TileMerge { .. } => 0,
                MuOp::ElemWise { .. }
                | MuOp::Reduce { .. }
                | MuOp::SoftMax { .. }
                | MuOp::Transpose { .. } => shape.elems(),
            };
            cost = cost.saturating_add(placement).saturating_add(work);
        }
        let overflow = shared_bytes.saturating_sub(u64::from(target.shared_mem_bytes));
        cost.saturating_add(overflow.saturating_mul(256))
    }

    fn node_degree(&self, op: MuOp) -> u32 {
        let degree = |id: NodeId| self.degrees.get(id.index()).copied().unwrap_or(u32::MAX);
        match op {
            MuOp::Input { .. } => 1,
            MuOp::MatMul { lhs, rhs } | MuOp::ElemWise { op: ElemOp::Mul, lhs, rhs: Some(rhs) } => {
                degree(lhs).saturating_add(degree(rhs))
            }
            MuOp::ElemWise { op: ElemOp::Silu, lhs, .. } => {
                degree(lhs).saturating_mul(3).saturating_add(1)
            }
            MuOp::ElemWise { op: ElemOp::Exp, .. }
            | MuOp::Reduce { kind: ReduceKind::Max, .. }
            | MuOp::SoftMax { .. }
            | MuOp::OnlineSoftMaxMatMul { .. } => u32::MAX,
            MuOp::ElemWise { op: ElemOp::Add | ElemOp::Bias | ElemOp::Scale { .. }, .. }
            | MuOp::ElemWise { op: ElemOp::Mul, rhs: None, .. }
            | MuOp::Reduce { kind: ReduceKind::Sum, .. }
            | MuOp::Transpose { .. }
            | MuOp::TileSplit { .. }
            | MuOp::TileMerge { .. } => op.operands().map(degree).max().unwrap_or(0),
        }
    }

    /// Degree in the surrogate field semantics, with saturation for non-polynomial expressions.
    pub fn algebraic_degree(&self) -> u32 {
        self.output.map_or(0, |id| self.degrees.get(id.index()).copied().unwrap_or(u32::MAX))
    }
}

impl<'a> DropWith<Alloc<'a>> for MuGraph {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.ops.drop_with(alloc);
        self.shapes.drop_with(alloc);
        self.levels.drop_with(alloc);
        self.layouts.drop_with(alloc);
        self.degrees.drop_with(alloc);
    }
}

fn add_mod(a: u64, b: u64) -> u64 {
    let sum = a + b;
    sum - (MERSENNE_P & 0u64.wrapping_sub(u64::from(sum >= MERSENNE_P)))
}

fn sub_mod(a: u64, b: u64) -> u64 {
    a + (MERSENNE_P & 0u64.wrapping_sub(u64::from(a < b))) - b
}

fn mul_mod(a: u64, b: u64) -> u64 {
    let product = u128::from(a) * u128::from(b);
    // Canonical residues are below 2^61, so each part fits in 61 bits.
    let low = u64::try_from(product & u128::from(MERSENNE_P)).unwrap_or(MERSENNE_P);
    let high = u64::try_from(product >> 61).unwrap_or(MERSENNE_P);
    add_mod(low, high)
}

fn pow_mod(mut base: u64, mut exponent: u64) -> u64 {
    let mut result = 1;
    while exponent != 0 {
        if exponent & 1 != 0 {
            result = mul_mod(result, base);
        }
        base = mul_mod(base, base);
        exponent >>= 1;
    }
    result
}

fn inv_mod(a: u64) -> u64 {
    pow_mod(a, MERSENNE_P - 2)
}

struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: u64) -> u64 {
        let threshold = bound.wrapping_neg() % bound;
        loop {
            let sample = self.next();
            if sample >= threshold {
                return sample % bound;
            }
        }
    }
}

trait TensorArithmetic {
    type Value: Copy + PartialOrd;
    const ZERO: Self::Value;

    fn input(&self, slot: u16, values: &mut [Self::Value]);
    fn add(a: Self::Value, b: Self::Value) -> Self::Value;
    fn mul(a: Self::Value, b: Self::Value) -> Self::Value;
    fn inverse(a: Self::Value) -> Option<Self::Value>;
    fn scale(numer: i32, denom: u32) -> Self::Value;
    fn silu(&self, a: Self::Value) -> Self::Value;
    fn exp(&self, a: Self::Value) -> Self::Value;
    fn weight(&self, a: Self::Value, max: Self::Value) -> Self::Value;
}

struct FieldTrial {
    input_seed: u64,
    g: u64,
    g_inv: u64,
    silu: [u64; 3],
}

impl FieldTrial {
    fn new(rng: &mut SplitMix64) -> Self {
        let g = 3 + rng.below(MERSENNE_P - 4);
        Self {
            input_seed: rng.next(),
            g,
            g_inv: inv_mod(g),
            silu: core::array::from_fn(|_| 1 + rng.below(MERSENNE_P - 1)),
        }
    }
}

impl TensorArithmetic for FieldTrial {
    type Value = u64;
    const ZERO: u64 = 0;

    fn input(&self, slot: u16, values: &mut [u64]) {
        let mut rng = SplitMix64(self.input_seed ^ (u64::from(slot) << 48));
        for value in values {
            *value = rng.below(MERSENNE_P);
        }
    }

    fn add(a: u64, b: u64) -> u64 {
        add_mod(a, b)
    }

    fn mul(a: u64, b: u64) -> u64 {
        mul_mod(a, b)
    }

    fn inverse(a: u64) -> Option<u64> {
        (a != 0).then(|| inv_mod(a))
    }

    fn scale(numer: i32, denom: u32) -> u64 {
        let signed = u64::from(numer.unsigned_abs());
        let signed = if numer < 0 { sub_mod(0, signed) } else { signed };
        mul_mod(signed, inv_mod(u64::from(denom)))
    }

    fn silu(&self, a: u64) -> u64 {
        let [c0, c1, c2] = self.silu;
        mul_mod(a, add_mod(c0, mul_mod(a, add_mod(c1, mul_mod(a, c2)))))
    }

    fn exp(&self, a: u64) -> u64 {
        pow_mod(self.g, a)
    }

    fn weight(&self, a: u64, max: u64) -> u64 {
        // Canonical residues are ordered as integers. Rescaling adds non-wrapping deltas.
        pow_mod(self.g_inv, max - a)
    }
}

fn filled<T: Copy>(count: usize, value: T) -> Result<Vec<T>, MuGraphError> using alloc: Alloc<'_> {
    let mut values = Vec::new();
    if values.try_reserve_exact(count).is_err() {
        values.drop_with(alloc);
        return Err(MuGraphError::Allocation);
    }
    for _ in 0..count {
        values.push(value);
    }
    Ok(values)
}

fn live_nodes(graph: &MuGraph, output: NodeId) -> Result<Vec<bool>, MuGraphError>
using alloc: Alloc<'_> {
    let mut live = LinearGuard::new(filled(graph.ops.len(), false)?, |v: Vec<bool>| v.drop_with(alloc));
    *live.as_mut_slice().get_mut(output.index()).ok_or(MuGraphError::InvalidOperand(output))? = true;
    for i in (0..=output.index()).rev() {
        if *live.get(i).ok_or(MuGraphError::ShapeMismatch)? {
            let op = graph.ops.get(i).ok_or(MuGraphError::ShapeMismatch)?;
            for id in op.operands() {
                *live.as_mut_slice().get_mut(id.index()).ok_or(MuGraphError::InvalidOperand(id))? = true;
            }
        }
    }
    Ok(LinearGuard::dismiss(live))
}

fn maximum<T: Copy + PartialOrd>(values: impl Iterator<Item = T>) -> Option<T> {
    values.reduce(|a, b| if b > a { b } else { a })
}

fn online_attention<A: TensorArithmetic>(
    arith: &A,
    scores: &[A::Value],
    values: &[A::Value],
    cols: usize,
    tile_k: u32,
    out: &mut [A::Value],
) -> Option<()> {
    let mut maximum_so_far = *scores.first()?;
    let Ok(tile_k) = usize::try_from(tile_k) else { return None };
    if cols == 0 || tile_k == 0 {
        return None;
    }
    let mut rows = values.chunks_exact(cols);
    let mut sum = A::ZERO;
    for tile in scores.chunks(tile_k) {
        let tile_max = maximum(tile.iter().copied())?;
        let next_max = if tile_max > maximum_so_far { tile_max } else { maximum_so_far };
        let rescale = arith.weight(maximum_so_far, next_max);
        sum = A::mul(sum, rescale);
        for acc in &mut *out {
            *acc = A::mul(*acc, rescale);
        }
        for &score in tile {
            let weight = arith.weight(score, next_max);
            sum = A::add(sum, weight);
            for (acc, &value) in out.iter_mut().zip(rows.next()?) {
                *acc = A::add(*acc, A::mul(weight, value));
            }
        }
        maximum_so_far = next_max;
    }
    let inverse = A::inverse(sum)?;
    for acc in out {
        *acc = A::mul(*acc, inverse);
    }
    Some(())
}

fn evaluate<A: TensorArithmetic>(
    graph: &MuGraph,
    output: NodeId,
    live: &[bool],
    arith: &A,
    trial: u8,
) -> Result<Vec<A::Value>, MuGraphError> using alloc: Alloc<'_> {
    let mut offsets = LinearGuard::new(filled(graph.ops.len(), 0usize)?, |v: Vec<usize>| v.drop_with(alloc));
    let mut total = 0usize;
    for (i, &needed) in live.iter().enumerate() {
        if needed {
            *offsets.as_mut_slice().get_mut(i).ok_or(MuGraphError::ShapeMismatch)? = total;
            let shape = graph.shapes.get(i).ok_or(MuGraphError::ShapeMismatch)?;
            let Ok(count) = usize::try_from(shape.elems()) else { return Err(MuGraphError::Allocation) };
            total = total.checked_add(count).ok_or(MuGraphError::Allocation)?;
        }
    }
    let mut values = LinearGuard::new(filled(total, A::ZERO)?, |v: Vec<A::Value>| v.drop_with(alloc));
    for (i, &needed) in live.iter().enumerate() {
        if !needed {
            continue;
        }
        let mismatch = MuGraphError::ShapeMismatch;
        let shape = graph.shapes.get(i).ok_or(mismatch)?;
        let offset = *offsets.get(i).ok_or(mismatch)?;
        if offset > values.len() {
            return Err(mismatch);
        }
        let (previous, out) = values.as_mut_slice().split_at_mut(offset);
        let previous: &[A::Value] = previous;
        let Ok(count) = usize::try_from(shape.elems()) else { return Err(MuGraphError::Allocation) };
        let out = out.get_mut(..count).ok_or(mismatch)?;
        let tensor = |id: NodeId| {
            let start = *offsets.get(id.index())?;
            let shape = graph.shape(id)?;
            let Ok(count) = usize::try_from(shape.elems()) else { return None };
            Some((previous.get(start..)?.get(..count)?, shape))
        };
        let singular = MuGraphError::SingularNormalization { trial };
        match *graph.ops.get(i).ok_or(mismatch)? {
            MuOp::Input { slot, .. } => arith.input(slot, out),
            MuOp::MatMul { lhs, rhs } => {
                let (left, a) = tensor(lhs).ok_or(mismatch)?;
                let (right, b) = tensor(rhs).ok_or(mismatch)?;
                let width = crate::usize_from_u32(b.cols);
                for (row, dst) in left.chunks_exact(crate::usize_from_u32(a.cols)).zip(out.chunks_exact_mut(width)) {
                    for (c, value) in dst.iter_mut().enumerate() {
                        let col = right.iter().skip(c).step_by(width);
                        *value = row.iter().zip(col).fold(A::ZERO, |acc, (&x, &y)| A::add(acc, A::mul(x, y)));
                    }
                }
            }
            MuOp::ElemWise { op, lhs, rhs } => {
                let (left, _) = tensor(lhs).ok_or(mismatch)?;
                let mut right = match rhs {
                    Some(id) => Some(tensor(id).ok_or(mismatch)?.0.iter().copied().cycle()),
                    None => None,
                };
                let scale = match op {
                    ElemOp::Scale { numer, denom } => A::scale(numer, denom),
                    ElemOp::Add | ElemOp::Mul | ElemOp::Bias | ElemOp::Silu | ElemOp::Exp => A::ZERO,
                };
                for (out, &a) in out.iter_mut().zip(left) {
                    *out = match &mut right {
                        Some(right) => {
                            let b = right.next().ok_or(mismatch)?;
                            if op == ElemOp::Mul { A::mul(a, b) } else { A::add(a, b) }
                        }
                        None => match op {
                            ElemOp::Scale { .. } => A::mul(a, scale),
                            ElemOp::Silu => arith.silu(a),
                            ElemOp::Exp => arith.exp(a),
                            ElemOp::Add | ElemOp::Mul | ElemOp::Bias => {
                                return Err(MuGraphError::InvalidArity);
                            }
                        },
                    };
                }
            }
            MuOp::Reduce { kind, src, axis } => {
                let (input, a) = tensor(src).ok_or(mismatch)?;
                let cols = crate::usize_from_u32(a.cols);
                let (len, stride) = if axis == 0 { (crate::usize_from_u32(a.rows), cols) } else { (cols, 1) };
                for (i, out) in out.iter_mut().enumerate() {
                    let start = if axis == 0 { i } else { i.checked_mul(cols).ok_or(mismatch)? };
                    let vals = input.iter().skip(start).step_by(stride).take(len).copied();
                    *out = match kind {
                        ReduceKind::Sum => vals.fold(A::ZERO, A::add),
                        ReduceKind::Max => maximum(vals).ok_or(mismatch)?,
                    };
                }
            }
            MuOp::SoftMax { src } => {
                let (input, a) = tensor(src).ok_or(mismatch)?;
                let width = crate::usize_from_u32(a.cols);
                for (row, out) in input.chunks(width).zip(out.chunks_mut(width)) {
                    let max = maximum(row.iter().copied()).ok_or(mismatch)?;
                    let mut sum = A::ZERO;
                    for (&value, weight) in row.iter().zip(&mut *out) {
                        *weight = arith.weight(value, max);
                        sum = A::add(sum, *weight);
                    }
                    let inverse = A::inverse(sum).ok_or(singular)?;
                    for weight in out {
                        *weight = A::mul(*weight, inverse);
                    }
                }
            }
            MuOp::OnlineSoftMaxMatMul { qk, v, tile_k } => {
                let (scores, a) = tensor(qk).ok_or(mismatch)?;
                let (v, b) = tensor(v).ok_or(mismatch)?;
                let width = crate::usize_from_u32(b.cols);
                for (row, out) in scores.chunks(crate::usize_from_u32(a.cols)).zip(out.chunks_mut(width)) {
                    online_attention(arith, row, v, width, tile_k, out).ok_or(singular)?;
                }
            }
            MuOp::Transpose { src } => {
                let (input, a) = tensor(src).ok_or(mismatch)?;
                let stride = crate::usize_from_u32(a.cols);
                for (c, row) in out.chunks_exact_mut(crate::usize_from_u32(shape.cols)).enumerate() {
                    let col = input.iter().skip(c).step_by(stride);
                    for (dst, &value) in row.iter_mut().zip(col) {
                        *dst = value;
                    }
                }
            }
            MuOp::TileSplit { src, .. } | MuOp::TileMerge { src, .. } => {
                let (input, _) = tensor(src).ok_or(mismatch)?;
                if input.len() != out.len() {
                    return Err(mismatch);
                }
                out.copy_from_slice(input);
            }
        }
    }
    // The output follows all its producers, so its tensor is the last live range.
    let start = *offsets.get(output.index()).ok_or(MuGraphError::InvalidOperand(output))?;
    let count = total.checked_sub(start).ok_or(MuGraphError::ShapeMismatch)?;
    values.as_mut_slice().copy_within(start..total, 0);
    values.truncate(count);
    Ok(LinearGuard::dismiss(values))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SchwartzZippelCert {
    pub trials: u8,
    pub max_degree: u32,
    pub sound_bits: u16,
    pub seed: u64,
}

impl SchwartzZippelCert {
    /// Zero indicates empirical agreement. The maximum value denotes an exact rewrite identity.
    pub const fn sound_bits(&self) -> u16 {
        self.sound_bits
    }

    pub const fn error_bound_log2_neg(&self) -> u16 {
        self.sound_bits
    }
}

fn attention(graph: &MuGraph, op: MuOp) -> Option<(NodeId, NodeId)> {
    match op {
        MuOp::OnlineSoftMaxMatMul { qk, v, .. } => Some((qk, v)),
        MuOp::MatMul { lhs, rhs } => match *graph.ops.get(lhs.index())? {
            MuOp::SoftMax { src } => Some((src, rhs)),
            MuOp::Input { .. }
            | MuOp::MatMul { .. }
            | MuOp::ElemWise { .. }
            | MuOp::Reduce { .. }
            | MuOp::OnlineSoftMaxMatMul { .. }
            | MuOp::Transpose { .. }
            | MuOp::TileSplit { .. }
            | MuOp::TileMerge { .. } => None,
        },
        MuOp::Input { .. }
        | MuOp::ElemWise { .. }
        | MuOp::Reduce { .. }
        | MuOp::SoftMax { .. }
        | MuOp::Transpose { .. }
        | MuOp::TileSplit { .. }
        | MuOp::TileMerge { .. } => None,
    }
}

fn transparent(graph: &MuGraph, mut id: NodeId) -> Option<MuOp> {
    loop {
        let op = *graph.ops.get(id.index())?;
        match op {
            MuOp::TileSplit { src, .. } | MuOp::TileMerge { src, .. } => id = src,
            MuOp::Transpose { src } => {
                if let MuOp::Transpose { src } = *graph.ops.get(src.index())? {
                    id = src;
                } else {
                    return Some(op);
                }
            }
            MuOp::Input { .. }
            | MuOp::MatMul { .. }
            | MuOp::ElemWise { .. }
            | MuOp::Reduce { .. }
            | MuOp::SoftMax { .. }
            | MuOp::OnlineSoftMaxMatMul { .. } => return Some(op),
        }
    }
}

fn same_expression(
    lhs: &MuGraph,
    a: NodeId,
    rhs: &MuGraph,
    b: NodeId,
    depth: u8,
    fuel: &mut u32,
) -> bool {
    if depth == 0 || *fuel == 0 {
        return false;
    }
    *fuel -= 1;
    let (Some(a), Some(b)) = (transparent(lhs, a), transparent(rhs, b)) else {
        return false;
    };
    if let (Some((scores_a, v_a)), Some((scores_b, v_b))) = (attention(lhs, a), attention(rhs, b)) {
        // Both normalizations have the same denominator on their common domain. In the
        // online form each rescaling factor telescopes to g^-(global_max - score).
        return same_expression(lhs, scores_a, rhs, scores_b, depth - 1, fuel)
            && same_expression(lhs, v_a, rhs, v_b, depth - 1, fuel);
    }
    a.map(|_| NodeId(0)) == b.map(|_| NodeId(0))
        && a.operands().zip(b.operands())
            .all(|(a, b)| same_expression(lhs, a, rhs, b, depth - 1, fuel))
}

fn domains<'a>(
    graph: &'a MuGraph,
    live: &'a [bool],
) -> impl Iterator<Item = (bool, TensorShape, u32)> + 'a {
    graph.ops().iter().zip(live).filter_map(move |(&op, &needed)| {
        if !needed {
            return None;
        }
        match op {
            MuOp::Reduce { src, axis, .. } => {
                let shape = graph.shape(src)?;
                Some((false, shape, if axis == 0 { shape.rows } else { shape.cols }))
            }
            MuOp::SoftMax { src } | MuOp::OnlineSoftMaxMatMul { qk: src, .. } => {
                let shape = graph.shape(src)?;
                Some((true, shape, shape.cols))
            }
            MuOp::Input { .. }
            | MuOp::MatMul { .. }
            | MuOp::ElemWise { .. }
            | MuOp::Transpose { .. }
            | MuOp::TileSplit { .. }
            | MuOp::TileMerge { .. } => None,
        }
    })
}

/// Checks equivalence in the field model. Polynomial bounds use the independent uniform
/// sampling model for SplitMix64 draws. The seed makes the check reproducible.
///
/// Exp and Max have no polynomial bound here. SiLU is represented by a randomized cubic,
/// so its polynomial bound applies to that surrogate. Recognized exact identities also
/// cover online softmax, including the shared exclusion of singular field denominators.
pub fn verify_schwartz_zippel(
    lhs: &MuGraph,
    rhs: &MuGraph,
    trials: u8,
    seed: u64,
) -> Result<SchwartzZippelCert, MuGraphError> using alloc: Alloc<'_> {
    let mismatch = MuGraphError::ShapeMismatch;
    let a = lhs.output.ok_or(mismatch)?;
    let b = rhs.output.ok_or(mismatch)?;
    if lhs.shape(a) != rhs.shape(b)
        || lhs.inputs().count() != rhs.inputs().count()
        || !lhs.inputs().all(|input| rhs.inputs().any(|other| other == input))
    {
        return Err(mismatch);
    }
    let live_a = LinearGuard::new(live_nodes(lhs, a)?, |v: Vec<bool>| v.drop_with(alloc));
    let live_b = LinearGuard::new(live_nodes(rhs, b)?, |v: Vec<bool>| v.drop_with(alloc));
    for (graph, live, other, other_live) in [
        (lhs, live_a.as_slice(), rhs, live_b.as_slice()),
        (rhs, live_b.as_slice(), lhs, live_a.as_slice()),
    ] {
        if !domains(graph, live).all(|domain| domains(other, other_live).any(|d| d == domain)) {
            return Err(mismatch);
        }
    }
    let trials = if trials == 0 { 3 } else { trials.max(2) };
    let mut rng = SplitMix64(seed);
    for trial in 0..trials {
        let arith = FieldTrial::new(&mut rng);
        let left = LinearGuard::new(evaluate(lhs, a, &live_a, &arith, trial)?, |v: Vec<u64>| {
            v.drop_with(alloc);
        });
        let right = LinearGuard::new(evaluate(rhs, b, &live_b, &arith, trial)?, |v: Vec<u64>| {
            v.drop_with(alloc);
        });
        if let Some(elem_index) = left.iter().zip(right.iter()).position(|(a, b)| a != b) {
            return Err(MuGraphError::Inequivalent { trial, elem_index });
        }
    }
    let max_degree = lhs.algebraic_degree().max(rhs.algebraic_degree());
    let sound_bits = if same_expression(lhs, a, rhs, b, 96, &mut 4096) {
        u16::MAX
    } else if max_degree == u32::MAX {
        0
    } else {
        // All sampled variables have domains of at least p - 1 elements.
        let ratio = (MERSENNE_P - 1) / u64::from(max_degree.max(1));
        u16::try_from(ratio.ilog2()).unwrap_or(0).saturating_mul(u16::from(trials))
    };
    Ok(SchwartzZippelCert { trials, max_degree, sound_bits, seed })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SuperoptBudget {
    pub enabled: bool,
    pub max_candidates: u32,
    pub schwartz_zippel_trials: u8,
    pub seed: u64,
}

impl SuperoptBudget {
    pub const DISABLED: Self = Self {
        enabled: false,
        max_candidates: 0,
        schwartz_zippel_trials: 0,
        seed: 0,
    };

    pub const RELEASE_DEFAULT: Self = Self {
        enabled: true,
        max_candidates: 32,
        schwartz_zippel_trials: 3,
        seed: 0x517C_C1B7_2722_0A95,
    };
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MuGraphStats {
    pub candidates_explored: u32,
    pub verified_equivalences: u32,
    pub rejected_inequivalences: u32,
    pub global_mem_roundtrips_saved: u32,
}

#[derive(Debug)]
pub struct VerifiedMuGraph {
    graph: MuGraph,
    stats: MuGraphStats,
    cert: Option<SchwartzZippelCert>,
    target: TargetModel,
}

impl VerifiedMuGraph {
    pub const fn graph(&self) -> &MuGraph {
        &self.graph
    }

    pub const fn stats(&self) -> MuGraphStats {
        self.stats
    }

    pub const fn cert(&self) -> Option<SchwartzZippelCert> {
        self.cert
    }

    pub const fn target(&self) -> &TargetModel {
        &self.target
    }

    pub fn into_graph(self) -> MuGraph {
        self.graph
    }
}

impl<'a> DropWith<Alloc<'a>> for VerifiedMuGraph {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.graph.drop_with(alloc);
    }
}

#[derive(Clone, Copy)]
struct TilePolicy {
    m: u32,
    k: u32,
    elem_bytes: u32,
    swizzle: Option<Swizzle>,
}

impl TilePolicy {
    fn for_target(target: &TargetModel) -> Self {
        Self { m: target.matrix_tile_m.max(1), k: target.matrix_tile_k.max(1), elem_bytes: 4, swizzle: None }
    }

    fn register(self, shape: TensorShape) -> CuteLayout {
        CuteLayout::row_major(shape.rows.min(self.m), shape.cols.min(self.k))
            .with_swizzle(self.swizzle.unwrap_or(Swizzle::NONE))
    }

    fn shared(self, shape: TensorShape, target: &TargetModel) -> Option<CuteLayout> {
        let tile = self.register(shape);
        let banks = target.bank_config();
        let fits = |layout: CuteLayout| {
            u64::try_from(layout.span_elems()).unwrap_or(u64::MAX).saturating_mul(u64::from(self.elem_bytes))
                <= u64::from(target.shared_mem_bytes)
                && layout.check_bank_conflicts(self.elem_bytes, banks).is_ok()
        };
        if fits(tile) {
            return Some(tile);
        }
        if self.swizzle.is_some() {
            return None;
        }
        // A padded stride covers narrow tiles. An XOR permutation covers full bank rows.
        let Ok(bits) = u8::try_from(banks.banks.trailing_zeros().min(6)) else { return None };
        let candidates = [
            CuteLayout::strided_2d(tile.rows(), tile.cols(), tile.cols() | 1, 1),
            tile.with_swizzle(Swizzle::xor(bits, 0, bits)),
        ];
        candidates.into_iter().find(|&layout| fits(layout))
    }
}

#[derive(Clone, Copy)]
enum Rewrite {
    Attention { qk: NodeId, v: NodeId },
    Place { id: NodeId, level: MemLevel, layout: CuteLayout },
    StageOperand { src: NodeId, layout: CuteLayout },
    Alias(NodeId),
    TransposedProduct { lhs: NodeId, rhs: NodeId },
    ScaleInside { op: ElemOp, lhs: NodeId, rhs: NodeId },
    ScaleOutside { op: ElemOp, lhs: NodeId, rhs: NodeId },
    #[cfg(test)]
    SwapProduct { lhs: NodeId, rhs: NodeId },
    #[cfg(test)]
    FlipReduction { kind: ReduceKind, src: NodeId, axis: u8 },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SuperoptPlant {
    None,
    #[cfg(test)]
    InvalidNonCommutativeMatMulSwap,
    #[cfg(test)]
    WrongReductionAxis,
}

fn single_consumer(graph: &MuGraph, id: NodeId) -> bool {
    graph.output != Some(id)
        && graph.ops().iter().flat_map(|op| op.operands()).filter(|&src| src == id).take(2).count()
            == 1
}

fn rewrites(
    graph: &MuGraph,
    node: NodeId,
    policy: TilePolicy,
    target: &TargetModel,
    plant: SuperoptPlant,
) -> Result<[Option<Rewrite>; 5], MuGraphError> {
    let global_intermediate = |id: NodeId| {
        graph.level(id) == Some(MemLevel::Global)
            && !matches!(graph.ops.get(id.index()), Some(MuOp::Input { .. }))
            && single_consumer(graph, id)
    };
    let shared = |id: NodeId| {
        if !global_intermediate(id) {
            return None;
        }
        policy.shared(graph.shape(id)?, target)
    };
    let mut choices = [None; 5];
    let op = graph.op(node)?;
    match plant {
        SuperoptPlant::None => {}
        #[cfg(test)]
        SuperoptPlant::InvalidNonCommutativeMatMulSwap => {
            if let MuOp::MatMul { lhs, rhs } = op {
                let a = graph.shapes[lhs.index()];
                if lhs != rhs && a.rows == a.cols && a == graph.shapes[rhs.index()] {
                    choices[0] = Some(Rewrite::SwapProduct { lhs, rhs });
                }
            }
        }
        #[cfg(test)]
        SuperoptPlant::WrongReductionAxis => {
            if let MuOp::Reduce { kind, src, axis } = op {
                let shape = graph.shapes[src.index()];
                if shape.rows == shape.cols && shape.rows > 1 {
                    choices[0] = Some(Rewrite::FlipReduction { kind, src, axis: 1 - axis });
                }
            }
        }
    }
    let [_, primary, secondary, left, right] = &mut choices;
    match op {
        MuOp::MatMul { lhs, rhs } => {
            if let MuOp::SoftMax { src } = graph.op(lhs)? {
                *primary = Some(Rewrite::Attention { qk: src, v: rhs });
            }
            if let MuOp::ElemWise { op: op @ ElemOp::Scale { .. }, lhs, rhs: None } =
                graph.op(lhs)?
            {
                *secondary = Some(Rewrite::ScaleOutside { op, lhs, rhs });
            }
            *left = shared(lhs).map(|layout| Rewrite::StageOperand { src: lhs, layout });
            *right = shared(rhs).map(|layout| Rewrite::StageOperand { src: rhs, layout });
        }
        MuOp::ElemWise { op, lhs, rhs } => {
            if let (ElemOp::Scale { .. }, MuOp::MatMul { lhs, rhs }) = (op, graph.op(lhs)?) {
                *primary = Some(Rewrite::ScaleInside { op, lhs, rhs });
            }
            for (choice, id) in [secondary, left].into_iter().zip([Some(lhs), rhs].into_iter().flatten()) {
                if global_intermediate(id)
                    && matches!(graph.op(id)?, MuOp::MatMul { .. } | MuOp::ElemWise { .. })
                {
                    let layout = policy.register(graph.shape(id).ok_or(MuGraphError::InvalidOperand(id))?);
                    *choice = Some(Rewrite::Place { id, level: MemLevel::Register, layout });
                }
            }
        }
        MuOp::Transpose { src } => {
            *primary = match graph.op(src)? {
                MuOp::Transpose { src } => Some(Rewrite::Alias(src)),
                MuOp::MatMul { lhs, rhs } => Some(Rewrite::TransposedProduct { lhs, rhs }),
                MuOp::Input { .. }
                | MuOp::ElemWise { .. }
                | MuOp::Reduce { .. }
                | MuOp::SoftMax { .. }
                | MuOp::OnlineSoftMaxMatMul { .. }
                | MuOp::TileSplit { .. }
                | MuOp::TileMerge { .. } => None,
            };
        }
        MuOp::TileSplit { src, .. } => {
            *primary = shared(src).map(|layout| Rewrite::Place {
                id: src,
                level: MemLevel::Shared,
                layout,
            });
        }
        MuOp::Input { .. }
        | MuOp::Reduce { .. }
        | MuOp::SoftMax { .. }
        | MuOp::OnlineSoftMaxMatMul { .. }
        | MuOp::TileMerge { .. } => {}
    }
    Ok(choices)
}

// A missing mapping cannot be a valid predecessor. Even the last possible
// u32 node would have to refer to a strictly smaller id, checked by push_node.
fn remapped(ids: &[NodeId], id: NodeId) -> NodeId {
    ids.get(id.index()).copied().unwrap_or(NodeId(u32::MAX))
}

fn compact(graph: &MuGraph, output: NodeId) -> Result<MuGraph, MuGraphError> using alloc: Alloc<'_> {
    let live = LinearGuard::new(live_nodes(graph, output)?, |v: Vec<bool>| v.drop_with(alloc));
    let mut ids = LinearGuard::new(filled(graph.ops.len(), NodeId(u32::MAX))?, |v: Vec<NodeId>| {
        v.drop_with(alloc);
    });
    let mut result = LinearGuard::new(MuGraph::new(), |v: MuGraph| v.drop_with(alloc));
    for (i, &op) in graph.ops().iter().enumerate() {
        if *live.get(i).ok_or(MuGraphError::ShapeMismatch)? || matches!(op, MuOp::Input { .. }) {
            let op = op.map(|id| remapped(ids.as_slice(), id));
            let level = *graph.levels.get(i).ok_or(MuGraphError::ShapeMismatch)?;
            let layout = *graph.layouts.get(i).ok_or(MuGraphError::ShapeMismatch)?;
            *ids.as_mut_slice().get_mut(i).ok_or(MuGraphError::ShapeMismatch)? =
                result.push_node(op, level, layout)?;
        }
    }
    result.set_output(*ids.get(output.index()).ok_or(MuGraphError::InvalidOperand(output))?)?;
    Ok(LinearGuard::dismiss(result))
}

fn candidate(
    graph: &MuGraph,
    node: NodeId,
    rewrite: Rewrite,
    policy: TilePolicy,
    target: &TargetModel,
) -> Result<MuGraph, MuGraphError> using alloc: Alloc<'_> {
    let mut result = LinearGuard::new(MuGraph::new(), |v: MuGraph| v.drop_with(alloc));
    let mut ids = LinearGuard::new(filled(graph.ops.len(), NodeId(u32::MAX))?, |v: Vec<NodeId>| {
        v.drop_with(alloc);
    });
    let mut scores_id = None;
    let mut product_id = None;
    // Both the SoftMax and its scores must be private to this product for the
    // score producers to become tile-local.
    if let Rewrite::Attention { qk, .. } = rewrite {
        if matches!(graph.op(node)?, MuOp::MatMul { lhs, .. } if single_consumer(graph, lhs))
            && single_consumer(graph, qk)
        {
            if !matches!(graph.op(qk)?, MuOp::Input { .. }) {
                scores_id = Some(qk);
            }
            if let MuOp::ElemWise { op: ElemOp::Scale { .. }, lhs, .. } = graph.op(qk)? {
                if matches!(graph.op(lhs)?, MuOp::MatMul { .. }) && single_consumer(graph, lhs) {
                    product_id = Some(lhs);
                }
            }
        }
    }
    let old_output = graph.output.ok_or(MuGraphError::ShapeMismatch)?;
    let shape_of = |id| graph.shape(id).ok_or(MuGraphError::InvalidOperand(id));
    for (i, &original) in graph.ops().iter().enumerate() {
        let id = NodeId::from_index(i)?;
        let mut level = graph.level(id).ok_or(MuGraphError::InvalidOperand(id))?;
        let mut layout = graph.layout(id).ok_or(MuGraphError::InvalidOperand(id))?;
        let shape = shape_of(id)?;
        let mapped = |id: NodeId| remapped(ids.as_slice(), id);
        let mut op = original.map(mapped);
        if scores_id == Some(id) || product_id == Some(id) {
            (level, layout) = match policy.shared(shape, target) {
                Some(layout) => (MemLevel::Shared, layout),
                None => (MemLevel::Register, policy.register(shape)),
            };
        }
        if let Rewrite::Place { id: placed, level: next, layout: tile } = rewrite {
            if placed == id {
                (level, layout) = (next, tile);
            }
        }
        if matches!(rewrite, Rewrite::StageOperand { src, .. } if src == id) {
            (level, layout) = (MemLevel::Register, policy.register(shape));
        }
        if node == id {
            op = match rewrite {
                Rewrite::Attention { qk, v } => {
                    let scores = shape_of(qk)?;
                    if let Some(tile) = policy.shared(scores, target) {
                        layout = tile;
                        if id != old_output {
                            level = MemLevel::Shared;
                        }
                    } else {
                        layout = policy.register(scores);
                        if id != old_output {
                            level = MemLevel::Register;
                        }
                    }
                    MuOp::OnlineSoftMaxMatMul { qk: mapped(qk), v: mapped(v), tile_k: policy.k }
                }
                Rewrite::Place { .. } => op,
                Rewrite::StageOperand { src, layout } => {
                    let tile_size = shape_of(src)?.cols.min(policy.k);
                    let staged = result.push_node(
                        MuOp::TileSplit { src: mapped(src), axis: 1, tile_size },
                        MemLevel::Shared,
                        layout,
                    )?;
                    original.map(|input| if input == src { staged } else { mapped(input) })
                }
                Rewrite::Alias(src) if id != old_output || graph.level(src) == Some(level) => {
                    let src = *ids.get(src.index()).ok_or(MuGraphError::InvalidOperand(src))?;
                    *ids.as_mut_slice().get_mut(i).ok_or(MuGraphError::InvalidOperand(id))? = src;
                    continue;
                }
                Rewrite::Alias(src) => MuOp::TileMerge { src: mapped(src), axis: 0 },
                Rewrite::TransposedProduct { lhs, rhs } => {
                    let mut transpose = |src: NodeId| {
                        let shape = shape_of(src)?.transposed();
                        result.push_node(
                            MuOp::Transpose { src: mapped(src) },
                            MemLevel::Register,
                            policy.register(shape),
                        )
                    };
                    MuOp::MatMul { lhs: transpose(rhs)?, rhs: transpose(lhs)? }
                }
                Rewrite::ScaleInside { op, lhs, rhs } => {
                    let lhs = result.push_node(
                        MuOp::ElemWise { op, lhs: mapped(lhs), rhs: None },
                        MemLevel::Register,
                        policy.register(shape_of(lhs)?),
                    )?;
                    MuOp::MatMul { lhs, rhs: mapped(rhs) }
                }
                Rewrite::ScaleOutside { op, lhs, rhs } => {
                    let src = result.push_node(
                        MuOp::MatMul { lhs: mapped(lhs), rhs: mapped(rhs) },
                        MemLevel::Register,
                        policy.register(shape),
                    )?;
                    MuOp::ElemWise { op, lhs: src, rhs: None }
                }
                #[cfg(test)]
                Rewrite::SwapProduct { lhs, rhs } => MuOp::MatMul { lhs: mapped(rhs), rhs: mapped(lhs) },
                #[cfg(test)]
                Rewrite::FlipReduction { kind, src, axis } => {
                    let src = result.push_node(
                        MuOp::Reduce { kind, src: mapped(src), axis },
                        MemLevel::Register,
                        shape.transposed().layout(),
                    )?;
                    MuOp::Transpose { src }
                }
            };
        }
        *ids.as_mut_slice().get_mut(i).ok_or(MuGraphError::InvalidOperand(id))? =
            result.push_node(op, level, layout)?;
    }
    let output = *ids.get(old_output.index()).ok_or(MuGraphError::InvalidOperand(old_output))?;
    compact(&result, output)
}

pub fn superoptimize_mugraph(
    input: &MuGraph,
    target: &TargetModel,
    budget: SuperoptBudget,
) -> Result<VerifiedMuGraph, MuGraphError> using alloc: Alloc<'_> {
    search(input, target, TilePolicy::for_target(target), budget, SuperoptPlant::None)
}

pub(crate) fn superoptimize_mugraph_with_tile(
    input: &MuGraph,
    target: &TargetModel,
    schedule: Schedule,
    swizzle: Swizzle,
    budget: SuperoptBudget,
) -> Result<VerifiedMuGraph, MuGraphError> using alloc: Alloc<'_> {
    let policy = TilePolicy {
        m: schedule.tile_m.max(1),
        k: schedule.tile_k.max(1),
        elem_bytes: schedule.elem_bytes,
        swizzle: Some(swizzle),
    };
    search(input, target, policy, budget, SuperoptPlant::None)
}

fn search(
    input: &MuGraph,
    target: &TargetModel,
    policy: TilePolicy,
    budget: SuperoptBudget,
    plant: SuperoptPlant,
) -> Result<VerifiedMuGraph, MuGraphError> using alloc: Alloc<'_> {
    let mut stats = MuGraphStats::default();
    if !budget.enabled || budget.max_candidates == 0 {
        return Ok(VerifiedMuGraph { graph: input.clone_in()?, stats, cert: None, target: *target });
    }
    input.output.ok_or(MuGraphError::ShapeMismatch)?;
    let mut best = LinearGuard::new(input.clone_in()?, |v: MuGraph| v.drop_with(alloc));
    let mut best_cert = None;
    let mut best_cost = input.estimated_cost_for(target, policy.elem_bytes);
    while stats.candidates_explored < budget.max_candidates {
        let mut winner = LinearGuard::new(None, |v: Option<(MuGraph, SchwartzZippelCert)>| {
            if let Some((graph, _)) = v {
                graph.drop_with(alloc);
            }
        });
        'nodes: for i in 0..best.ops.len() {
            let node = NodeId::from_index(i)?;
            for rewrite in rewrites(&best, node, policy, target, plant)?.into_iter().flatten() {
                if stats.candidates_explored == budget.max_candidates {
                    break 'nodes;
                }
                stats.candidates_explored += 1;
                let proposed = LinearGuard::new(candidate(&best, node, rewrite, policy, target)?, |v: MuGraph| {
                    v.drop_with(alloc);
                });
                let cert = match verify_schwartz_zippel(
                    input, &proposed, budget.schwartz_zippel_trials, budget.seed,
                ) {
                    Ok(cert) => cert,
                    Err(MuGraphError::Inequivalent { .. }) => {
                        stats.rejected_inequivalences += 1;
                        continue;
                    }
                    Err(MuGraphError::SingularNormalization { .. }) => continue,
                    Err(error) => return Err(error),
                };
                if cert.sound_bits() == 0 {
                    continue;
                }
                stats.verified_equivalences += 1;
                let cost = proposed.estimated_cost_for(target, policy.elem_bytes);
                if cost < best_cost {
                    best_cost = cost;
                    let selected = Some((LinearGuard::dismiss(proposed), cert));
                    if let Some((old, _)) = replace_linear(&mut *winner, selected) {
                        old.drop_with(alloc);
                    }
                }
            }
        }
        let Some((graph, cert)) = LinearGuard::dismiss(winner) else {
            break;
        };
        let old = replace_linear(&mut *best, graph);
        old.drop_with(alloc);
        best_cert = Some(cert);
    }
    stats.global_mem_roundtrips_saved = input.global_mem_roundtrips()
        .saturating_sub(best.global_mem_roundtrips());
    let cert = match best_cert {
        Some(cert) => cert,
        None => verify_schwartz_zippel(input, &best, budget.schwartz_zippel_trials, budget.seed)?,
    };
    Ok(VerifiedMuGraph {
        graph: LinearGuard::dismiss(best),
        stats,
        cert: Some(cert),
        target: *target,
    })
}

#[cfg(test)]
mod tests {
    use super::{
        ElemOp, MemLevel, MuGraph, MuGraphError, MuGraphStats, MuOp, NodeId, ReduceKind, SplitMix64,
        SuperoptBudget, SuperoptPlant, TensorArithmetic, TensorShape, TilePolicy, VerifiedMuGraph,
        evaluate, live_nodes, search, superoptimize_mugraph,
    };
    use crate::schedule::TargetModel;
    use alloc::boxed::Box;
    use alloc::format;
    use blaze_own::cap::Vec;
    use blaze_own::{Alloc, DropWith, LinearGuard};
    use blaze_sim::{Broken, Config, Tape};
    use core::fmt;

    struct Reference(u64);

    impl TensorArithmetic for Reference {
        type Value = f64;
        const ZERO: f64 = 0.0;

        fn input(&self, slot: u16, values: &mut [f64]) {
            let mut rng = SplitMix64(self.0 ^ (u64::from(slot) << 48));
            for value in values {
                let draw = rng.below(2049);
                let Ok(draw) = u16::try_from(draw) else {
                    panic!("draw below 2049 exceeded u16: {draw}");
                };
                *value = f64::from(draw) / 1024.0 - 1.0;
            }
        }

        fn add(a: f64, b: f64) -> f64 {
            a + b
        }

        fn mul(a: f64, b: f64) -> f64 {
            a * b
        }

        fn inverse(a: f64) -> Option<f64> {
            (a != 0.0).then_some(a.recip())
        }

        fn scale(numer: i32, denom: u32) -> f64 {
            f64::from(numer) / f64::from(denom)
        }

        fn silu(&self, a: f64) -> f64 {
            a / (1.0 + (-a).exp())
        }

        fn exp(&self, a: f64) -> f64 {
            a.exp()
        }

        fn weight(&self, a: f64, max: f64) -> f64 {
            (a - max).exp()
        }
    }

    fn eval_f64(graph: &MuGraph, seed: u64) -> Result<Vec<f64>, MuGraphError> using alloc: Alloc<'_> {
        let output = graph.output().ok_or(MuGraphError::ShapeMismatch)?;
        let live = LinearGuard::new(live_nodes(graph, output)?, move |v: Vec<bool>| {
            v.drop_with(alloc);
        });
        evaluate(graph, output, &live, &Reference(seed), 0)
    }

    fn push(graph: &mut MuGraph, op: MuOp, shape: TensorShape) -> Result<NodeId, MuGraphError> using alloc: Alloc<'_> {
        graph.push_node(op, MemLevel::Global, shape.layout())
    }

    fn input(graph: &mut MuGraph, slot: u16, rows: u32, cols: u32) -> Result<NodeId, MuGraphError> using alloc: Alloc<'_> {
        let shape = TensorShape { rows, cols };
        push(graph, MuOp::Input { slot, shape }, shape)
    }

    fn attention_graph(width: u32) -> Result<MuGraph, MuGraphError> using alloc: Alloc<'_> {
        let mut graph = LinearGuard::new(MuGraph::new(), |v: MuGraph| v.drop_with(alloc));
        let q = input(&mut graph, 0, 3, 4)?;
        let k = input(&mut graph, 1, 4, width)?;
        let v = input(&mut graph, 2, width, 5)?;
        let scores = TensorShape { rows: 3, cols: width };
        let qk = push(&mut graph, MuOp::MatMul { lhs: q, rhs: k }, scores)?;
        let qk = push(
            &mut graph,
            MuOp::ElemWise { op: ElemOp::Scale { numer: 1, denom: 4 }, lhs: qk, rhs: None },
            scores,
        )?;
        let lhs = push(&mut graph, MuOp::SoftMax { src: qk }, scores)?;
        let output = push(
            &mut graph,
            MuOp::MatMul { lhs, rhs: v },
            TensorShape { rows: 3, cols: 5 },
        )?;
        graph.set_output(output)?;
        Ok(LinearGuard::dismiss(graph))
    }

    fn mlp_graph(width: u32) -> Result<MuGraph, MuGraphError> using alloc: Alloc<'_> {
        let mut graph = LinearGuard::new(MuGraph::new(), |v: MuGraph| v.drop_with(alloc));
        let x = input(&mut graph, 0, width, width)?;
        let w = input(&mut graph, 1, width, width)?;
        let b = input(&mut graph, 2, 1, width)?;
        let shape = TensorShape { rows: width, cols: width };
        let lhs = push(&mut graph, MuOp::MatMul { lhs: x, rhs: w }, shape)?;
        let lhs = push(&mut graph, MuOp::ElemWise { op: ElemOp::Bias, lhs, rhs: Some(b) }, shape)?;
        let output = push(&mut graph, MuOp::ElemWise { op: ElemOp::Silu, lhs, rhs: None }, shape)?;
        graph.set_output(output)?;
        Ok(LinearGuard::dismiss(graph))
    }

    fn reduce_graph(width: u32) -> Result<MuGraph, MuGraphError> using alloc: Alloc<'_> {
        let mut graph = LinearGuard::new(MuGraph::new(), |v: MuGraph| v.drop_with(alloc));
        let src = input(&mut graph, 0, width, width)?;
        let output = push(
            &mut graph,
            MuOp::Reduce { kind: ReduceKind::Sum, src, axis: 0 },
            TensorShape { rows: 1, cols: width },
        )?;
        graph.set_output(output)?;
        Ok(LinearGuard::dismiss(graph))
    }

    fn reference_agrees(lhs: &MuGraph, rhs: &MuGraph, seed: u64, tolerance: f64) -> Result<bool, MuGraphError>
    using alloc: Alloc<'_> {
        let left = LinearGuard::new(eval_f64(lhs, seed)?, move |v: Vec<f64>| v.drop_with(alloc));
        let right = LinearGuard::new(eval_f64(rhs, seed)?, move |v: Vec<f64>| v.drop_with(alloc));
        Ok(left.len() == right.len()
            && left.iter().zip(right.iter()).all(|(&a, &b)| (a - b).abs() <= tolerance))
    }

    #[test]
    fn attention_fusion_saves_roundtrips_on_all_three_targets() -> Result<(), Box<dyn core::error::Error>> {
        let erased = blaze_own::Erased::new(alloc::alloc::Global);
        let alloc = erased.handle();
        with alloc = alloc {
            for width in [3, 19] {
                let graph = LinearGuard::new(attention_graph(width)?, move |v: MuGraph| v.drop_with(alloc));
                for target in [TargetModel::NVIDIA_SM90, TargetModel::APPLE_M4, TargetModel::CPU_NEON_SME] {
                    let optimized = superoptimize_mugraph(&graph, &target, SuperoptBudget::RELEASE_DEFAULT)?;
                    let optimized = LinearGuard::new(optimized, move |v: VerifiedMuGraph| v.drop_with(alloc));
                    assert!(optimized.stats().verified_equivalences > 0);
                    assert_eq!(optimized.stats().rejected_inequivalences, 0);
                    assert!(optimized.stats().global_mem_roundtrips_saved > 0);
                    let cert = optimized.cert().ok_or("missing certificate")?;
                    assert_eq!(cert.trials, 3);
                    assert_eq!(cert.sound_bits(), u16::MAX);
                    let fused = optimized.graph();
                    let output = fused.output().ok_or("missing output")?;
                    assert!(matches!(
                        fused.ops()[output.index()],
                        MuOp::OnlineSoftMaxMatMul { tile_k, .. } if tile_k == target.matrix_tile_k
                    ));
                    let layout = fused.layout(output).ok_or("missing output layout")?;
                    assert!(layout.check_bank_conflicts(4, target.bank_config()).is_ok());
                    for seed in 0..8 {
                        assert!(reference_agrees(&graph, fused, seed, 1e-9)?);
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn mlp_fusion_saves_roundtrips_and_disabled_search_does_no_work() -> Result<(), MuGraphError> {
        let erased = blaze_own::Erased::new(alloc::alloc::Global);
        let alloc = erased.handle();
        with alloc = alloc {
            let graph = LinearGuard::new(mlp_graph(4)?, move |v: MuGraph| v.drop_with(alloc));
            let target = TargetModel::APPLE_M4;
            let optimized = superoptimize_mugraph(&graph, &target, SuperoptBudget::RELEASE_DEFAULT)?;
            let optimized = LinearGuard::new(optimized, move |v: VerifiedMuGraph| v.drop_with(alloc));
            assert!(optimized.stats().verified_equivalences > 0);
            assert_eq!(optimized.stats().global_mem_roundtrips_saved, 2);
            assert!(reference_agrees(&graph, optimized.graph(), 83, 0.0)?);

            let disabled = superoptimize_mugraph(&graph, &target, SuperoptBudget::DISABLED)?;
            let disabled = LinearGuard::new(disabled, move |v: VerifiedMuGraph| v.drop_with(alloc));
            assert_eq!(disabled.stats(), MuGraphStats::default());
            assert_eq!(disabled.cert(), None);
            assert_eq!(disabled.graph().ops(), graph.ops());
        }
        Ok(())
    }

    #[test]
    fn scale_association_carries_a_polynomial_bound() -> Result<(), Box<dyn core::error::Error>> {
        let erased = blaze_own::Erased::new(alloc::alloc::Global);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut graph = LinearGuard::new(MuGraph::new(), move |v: MuGraph| v.drop_with(alloc));
            let lhs = input(&mut graph, 0, 3, 2)?;
            let rhs = input(&mut graph, 1, 2, 5)?;
            let shape = TensorShape { rows: 3, cols: 5 };
            let src = push(&mut graph, MuOp::MatMul { lhs, rhs }, shape)?;
            let scale = ElemOp::Scale { numer: -3, denom: 4 };
            let output = push(&mut graph, MuOp::ElemWise { op: scale, lhs: src, rhs: None }, shape)?;
            graph.set_output(output)?;
            let optimized = superoptimize_mugraph(&graph, &TargetModel::APPLE_M4, SuperoptBudget {
                max_candidates: 1,
                schwartz_zippel_trials: 2,
                ..SuperoptBudget::RELEASE_DEFAULT
            })?;
            let optimized = LinearGuard::new(optimized, move |v: VerifiedMuGraph| v.drop_with(alloc));
            let cert = optimized.cert().ok_or("missing certificate")?;
            assert_eq!(cert.max_degree, 2);
            assert_eq!(cert.trials, 2);
            assert_eq!(cert.sound_bits(), 118);
            assert_eq!(optimized.stats().global_mem_roundtrips_saved, 1);
            assert!(reference_agrees(&graph, optimized.graph(), 91, 1e-12)?);
        }
        Ok(())
    }

    #[test]
    fn shared_staging_and_transpose_folding_remove_global_intermediates() -> Result<(), Box<dyn core::error::Error>> {
        let erased = blaze_own::Erased::new(alloc::alloc::Global);
        let alloc = erased.handle();
        with alloc = alloc {
            let target = TargetModel::APPLE_M4;
            let mut graph = LinearGuard::new(MuGraph::new(), move |v: MuGraph| v.drop_with(alloc));
            let src = input(&mut graph, 0, 4, 4)?;
            let rhs = input(&mut graph, 1, 4, 5)?;
            let row = TensorShape { rows: 1, cols: 4 };
            let lhs = push(&mut graph, MuOp::Reduce { kind: ReduceKind::Sum, src, axis: 0 }, row)?;
            let shape = TensorShape { rows: 1, cols: 5 };
            let product = push(&mut graph, MuOp::MatMul { lhs, rhs }, shape)?;
            let transposed = push(&mut graph, MuOp::Transpose { src: product }, shape.transposed())?;
            let output = push(&mut graph, MuOp::Transpose { src: transposed }, shape)?;
            graph.set_output(output)?;
            let optimized = superoptimize_mugraph(&graph, &target, SuperoptBudget::RELEASE_DEFAULT)?;
            let optimized = LinearGuard::new(optimized, move |v: VerifiedMuGraph| v.drop_with(alloc));
            assert_eq!(optimized.stats().global_mem_roundtrips_saved, 3);
            let fused = optimized.graph();
            let stage = fused.ops().iter()
                .position(|op| matches!(op, MuOp::TileSplit { .. }))
                .ok_or("missing tile split")?;
            let stage = NodeId::from_index(stage)?;
            assert_eq!(fused.level(stage), Some(MemLevel::Shared));
            let layout = fused.layout(stage).ok_or("missing stage layout")?;
            assert!(layout.check_bank_conflicts(4, target.bank_config()).is_ok());
            assert!(fused.ops().iter().all(|op| !matches!(op, MuOp::Transpose { .. })));
            assert!(reference_agrees(&graph, fused, 17, 0.0)?);
        }
        Ok(())
    }

    #[derive(Debug)]
    enum ControlFinding {
        ProductSwapRejected,
        ReductionAxisRejected,
        ReferenceMismatch,
        PlantAdmitted,
    }

    impl fmt::Display for ControlFinding {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "{self:?}")
        }
    }

    blaze_sim::plants! {
        impl SuperoptPlant breaks ControlFinding {
            None,
            InvalidNonCommutativeMatMulSwap => ControlFinding::ProductSwapRejected,
            WrongReductionAxis => ControlFinding::ReductionAxisRejected,
        }
    }

    fn simulation(tape: &Tape, plant: SuperoptPlant) -> Result<(), Broken<ControlFinding>> {
        let erased = blaze_own::Erased::new(alloc::alloc::Global);
        let alloc = erased.handle();
        let seed = tape.range(0..u64::MAX, "tensor and field seed");
        let width = u32::try_from(tape.range(2..7, "square tensor width"))
            .map_err(|e| Broken::Harness(format!("bounded draw: {e}")))?;
        let tokens = u32::try_from(tape.range(17..24, "attention tokens"))
            .map_err(|e| Broken::Harness(format!("bounded draw: {e}")))?;
        let harness = |error: MuGraphError| Broken::Harness(format!("MuGraph: {error}"));
        with alloc = alloc {
            let release = move |v: MuGraph| v.drop_with(alloc);
            let attention = LinearGuard::new(attention_graph(tokens).map_err(harness)?, release);
            let mlp = LinearGuard::new(mlp_graph(width).map_err(harness)?, release);
            let reduction = LinearGuard::new(reduce_graph(width).map_err(harness)?, release);
            let target = TargetModel::APPLE_M4;
            let policy = TilePolicy::for_target(&target);
            let budget = SuperoptBudget { seed, ..SuperoptBudget::RELEASE_DEFAULT };
            for (graph, injected, finding) in [
                (&*mlp, plant, ControlFinding::ProductSwapRejected),
                (&*reduction, plant, ControlFinding::ReductionAxisRejected),
                (&*attention, SuperoptPlant::None, ControlFinding::ReferenceMismatch),
            ] {
                let result = search(graph, &target, policy, budget, injected).map_err(harness)?;
                let result = LinearGuard::new(result, move |v: VerifiedMuGraph| v.drop_with(alloc));
                if result.stats().rejected_inequivalences > 0 {
                    if result.graph().ops() != graph.ops() {
                        return Err(Broken::Oracle(ControlFinding::PlantAdmitted));
                    }
                    return Err(Broken::Oracle(finding));
                }
                if !reference_agrees(graph, result.graph(), seed, 1e-9).map_err(harness)? {
                    return Err(Broken::Oracle(ControlFinding::ReferenceMismatch));
                }
            }
            Ok(())
        }
    }

    #[test]
    fn randomized_fusions_and_verifier_plants() {
        blaze_sim::controls(Config::cases(128), simulation);
    }
}
